"""Native Rust adapter for bounded prompt and text density observations.

Bridges the PromptDensityPort to omega_engine/crates_rs native implementations
(specifically omega_engines::quantum::prompt_density via omega_symbol_game woland_support).
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from ...domain.bridge.sbe_models import SBEDensityReport
from ...domain.exact.errors import ExactError
from ...domain.ports.prompt_density_port import PromptDensityPort


class RustPromptDensityAdapter(PromptDensityPort):
    """Outbound adapter delegating text density analysis to compiled Rust."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host
        self._absent_reason: str = ""
        if self._host is None:
            try:
                from omega_engine_operating_system.adapters.rust_host.ffi import (
                    locate_host_binary,
                    RustSymbolGameHost,
                )

                loc = locate_host_binary()
                if loc.is_ok:
                    self._host = RustSymbolGameHost(loc.unwrap().binary)
                else:
                    refusal = loc.unwrap_err()
                    self._absent_reason = getattr(refusal, "message", str(refusal))
            except Exception as exc:
                self._absent_reason = str(exc)

    @property
    def has_native_host(self) -> bool:
        return self._host is not None

    def _ensure_host(self) -> Any:
        if self._host is None:
            reason = f" ({self._absent_reason})" if self._absent_reason else ""
            raise ExactError(
                "HOST_UNAVAILABLE",
                f"Native Rust host required for density observations{reason}",
            )
        return self._host

    def observe(
        self,
        text: str,
        dim: int = 128,
        role_id: str = "proposer",
        field: str = "prompt",
        trust_level: str = "untrusted",
    ) -> SBEDensityReport:
        host = self._ensure_host()
        payload = {
            "operation": "prompt_density_observe",
            "text": text,
            "dim": dim,
            "role_id": role_id,
            "field": field,
            "trust_level": trust_level,
        }
        outcome = host.invoke_runtime("woland_support", payload)
        if hasattr(outcome, "is_ok") and outcome.is_ok:
            raw = outcome.unwrap()
            if raw.get("success") and raw.get("result"):
                res = raw["result"].get("outcome", {})
                status = res.get("status")
                if status not in ("OBSERVED", "EMPTY"):
                    raise ExactError("NATIVE_DENSITY_REFUSAL", f"Status: {status}, reason: {res.get('reason')}")

                purity = float(res["purity"]) if res.get("purity") is not None else 1.0
                entropy_bits = float(res["entropy_bits"]) if res.get("entropy_bits") is not None else 0.0
                nonzero_eigenvalues = int(res.get("numerical_rank") or 1)
                spectrum = [float(x) for x in res.get("spectrum", [])]
                top_eigenvalue = spectrum[0] if spectrum else 1.0
                spectral_gap = (spectrum[0] - spectrum[1]) if len(spectrum) >= 2 else 0.0
                dim_val = int(res.get("dim") or dim)

                return SBEDensityReport(
                    purity=purity,
                    entropy_bits=entropy_bits,
                    l1_coherence=0.0,
                    nonzero_eigenvalues=nonzero_eigenvalues,
                    top_eigenvalue=top_eigenvalue,
                    spectral_gap=spectral_gap,
                    dim=dim_val,
                    authority_effect="None",
                )
            raise ExactError("NATIVE_DENSITY_REFUSAL", str(raw.get("error") or raw.get("refusal")))
        raise ExactError("FFI_CROSSING_FAILED", str(outcome))

    def compare(
        self,
        left: Mapping[str, Any],
        right: Mapping[str, Any],
    ) -> Mapping[str, Any]:
        host = self._ensure_host()
        payload = {
            "operation": "prompt_density_compare",
            "left": dict(left),
            "right": dict(right),
        }
        outcome = host.invoke_runtime("woland_support", payload)
        if hasattr(outcome, "is_ok") and outcome.is_ok:
            raw = outcome.unwrap()
            if raw.get("success") and raw.get("result"):
                return raw["result"].get("outcome", {})
            raise ExactError("NATIVE_DENSITY_REFUSAL", str(raw.get("error") or raw.get("refusal")))
        raise ExactError("FFI_CROSSING_FAILED", str(outcome))

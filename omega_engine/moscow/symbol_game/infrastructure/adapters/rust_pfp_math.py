"""Native adapter behind ``PfpMathPort``.

AuthorityEffect: None.

Sends requests to the host actions ``ast_dependency_complex_build``,
``cohomology_certificate_check`` and ``cohomology_scope_violations`` and
decodes the answers. It decides nothing itself: a missing host, a transport
failure or an unreadable answer is the typed refusal
``PFP_MATH_NATIVE_UNAVAILABLE``, never a Python fallback. Importing this
module registers the adapter with the domain port.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_pfp.domain.ports.pfp_math_port import (
    NATIVE_UNAVAILABLE,
    PfpMathRefusal,
    register_pfp_math_port,
)


def _unavailable(detail: str) -> PfpMathRefusal:
    return PfpMathRefusal(NATIVE_UNAVAILABLE, detail)


class RustPfpMathAdapter:
    """Call the native PFP mathematics actions through the one host seam."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _resolved_host(self) -> Any:
        if self._host is None:
            from omega_engine_pfp.ffi import get_default_host

            self._host = get_default_host()
        return self._host

    def _invoke(self, action: str, payload: Mapping[str, Any]) -> Any:
        try:
            response = self._resolved_host().invoke_runtime(action, dict(payload))
        except Exception as error:  # the host could not be started at all
            raise _unavailable(f"{action}: {type(error).__name__}: {error}") from error
        if getattr(response, "is_err", False):
            refusal = response.unwrap_err()
            raise _unavailable(f"{action}: {getattr(refusal, 'code', refusal)}: {getattr(refusal, 'message', '')}")
        value = response.unwrap() if hasattr(response, "unwrap") else response
        if not isinstance(value, Mapping):
            raise _unavailable(f"{action}: the host answered without an outcome")
        if not value.get("success"):
            raise _unavailable(f"{action}: {value.get('error')}")
        return value.get("result")

    def build_dependency_complex(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        result = self._invoke("ast_dependency_complex_build", request)
        if not isinstance(result, Mapping):
            raise _unavailable("ast_dependency_complex_build: no complex in the answer")
        return result

    def check_cohomology_certificate(self, case: Any, result: Any) -> Mapping[str, Any]:
        verdict = self._invoke("cohomology_certificate_check", {"case": case, "result": result})
        if not isinstance(verdict, Mapping):
            raise _unavailable("cohomology_certificate_check: no verdict in the answer")
        return verdict

    def cohomology_scope_violations(self, case: Any) -> list[dict[str, str]]:
        answer = self._invoke("cohomology_scope_violations", {"case": case})
        if isinstance(answer, Mapping) and isinstance(answer.get("error"), str):
            raise ValueError(answer["error"])
        if not isinstance(answer, Mapping) or not isinstance(answer.get("ok"), list):
            raise _unavailable("cohomology_scope_violations: no defect list in the answer")
        return [dict(defect) for defect in answer["ok"]]


register_pfp_math_port(RustPfpMathAdapter())

__all__ = ["RustPfpMathAdapter"]

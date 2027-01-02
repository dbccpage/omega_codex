"""Prompt Workbench Controller over the native Rust runtime.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Mapping

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Err


class PromptWorkbenchController:
    """Thin controller for Prompt Workbench delegating to RustSymbolGameHost."""

    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self.host = host or RustSymbolGameHost()

    def _invoke(self, operation: str, **kwargs: Any) -> Any:
        payload = {"operation": operation, **kwargs}
        result = self.host.invoke_runtime("prompt_workbench", payload)
        if isinstance(result, Err):
            raise RuntimeError(f"{result.error.code}: {result.error.message}")
        if not result.value["success"]:
            raise RuntimeError(str(result.value["error"]))
        wire = result.value["result"]
        if isinstance(wire, Mapping):
            refusal = wire.get("refusal")
            if refusal is not None:
                if isinstance(refusal, Mapping):
                    code = refusal.get("code", "WORKBENCH_REFUSAL")
                    message = refusal.get("message", "operation refused")
                    raise ValueError(f"{code}: {message}")
                raise ValueError(str(refusal))
            outcome = wire.get("outcome")
            if outcome is not None:
                return outcome
        return wire

    def ops_catalogue(self) -> dict[str, Any]:
        """Fetch the registered workbench operations catalogue."""
        return self._invoke("ops_catalogue")

    def prepare(
        self,
        request: Mapping[str, Any] | None = None,
        *,
        seed: str | None = None,
        mode: str | None = None,
        family: str | Mapping[str, Any] | None = None,
        apply_ops: list[str] | None = None,
        parent_run: str | None = None,
        parent: Mapping[str, Any] | None = None,
        nonce: str | None = None,
        run_id: str | None = None,
        now: str | None = None,
        mode_granted: str | None = None,
        mode_reason: str | None = None,
        **extra: Any,
    ) -> dict[str, Any]:
        """Prepare a new workbench run artifact from seed or request mapping."""
        kwargs: dict[str, Any] = {}
        if request is not None:
            req_dict = dict(request)
            if mode is not None and "mode" not in req_dict:
                req_dict["mode"] = mode
            elif "mode" not in req_dict and "mode" in extra:
                req_dict["mode"] = extra.pop("mode")
            kwargs["request"] = req_dict
        elif seed is not None or "seed" in extra:
            req_dict = {}
            if seed is not None:
                req_dict["seed"] = seed
            else:
                req_dict["seed"] = extra.pop("seed")

            effective_mode = mode or extra.pop("mode", None) or mode_granted or "offline"
            req_dict["mode"] = effective_mode

            effective_family = family if family is not None else extra.pop("family", None)
            if effective_family is not None:
                if isinstance(effective_family, str):
                    req_dict["family"] = effective_family
                elif isinstance(effective_family, Mapping):
                    req_dict["family"] = (
                        effective_family.get("id")
                        or effective_family.get("choice")
                        or effective_family.get("family")
                        or "auto"
                    )
                else:
                    req_dict["family"] = str(effective_family)

            effective_ops = apply_ops if apply_ops is not None else extra.pop("apply_ops", None)
            if effective_ops is not None:
                req_dict["apply_ops"] = list(effective_ops)

            effective_parent_run = (
                parent_run if parent_run is not None else extra.pop("parent_run", None)
            )
            if effective_parent_run is not None:
                req_dict["parent_run"] = str(effective_parent_run)

            kwargs["request"] = req_dict
        else:
            kwargs["request"] = {}

        kwargs.update(extra)
        if parent is not None:
            kwargs["parent"] = dict(parent)
        if nonce is not None:
            kwargs["nonce"] = nonce
        if run_id is not None:
            kwargs["run_id"] = run_id
        if now is not None:
            kwargs["now"] = now
        if mode_granted is not None:
            kwargs["mode_granted"] = mode_granted
        if mode_reason is not None:
            kwargs["mode_reason"] = mode_reason
        return self._invoke("prepare", **kwargs)

    def check(
        self,
        run: Mapping[str, Any],
        *,
        raw_reply: str | None = None,
        fixture: str | None = None,
        reply: str | None = None,
        origin: Mapping[str, Any] | None = None,
        served_by: str | None = None,
        requested_model: str | None = None,
        check_request: Mapping[str, Any] | None = None,
        **extra: Any,
    ) -> dict[str, Any]:
        """Check a model reply or fixture against a prepared run."""
        kwargs: dict[str, Any] = {"run": dict(run), **extra}
        if check_request is not None:
            kwargs["check_request"] = dict(check_request)
        if raw_reply is not None:
            kwargs["raw_reply"] = raw_reply
        if reply is not None:
            kwargs["reply"] = reply
        if fixture is not None:
            kwargs["fixture"] = fixture
        if origin is not None:
            kwargs["origin"] = dict(origin)
        if served_by is not None:
            kwargs["served_by"] = served_by
        if requested_model is not None:
            kwargs["requested_model"] = requested_model
        return self._invoke("check", **kwargs)

    def package(self, run: Mapping[str, Any]) -> dict[str, Any]:
        """Package a checked workbench run into a deterministic zip bundle."""
        return self._invoke("package", run=dict(run))

    def receipt(self, run: Mapping[str, Any]) -> dict[str, Any]:
        """Generate a cryptographic receipt for a workbench run."""
        return self._invoke("receipt", run=dict(run))

    def choose_family(
        self,
        text: str,
        choice: str | Mapping[str, Any] | None = None,
        read_from: str = "seed",
    ) -> dict[str, Any]:
        """Classify and choose prompt family for given candidate text."""
        kwargs: dict[str, Any] = {"text": text, "read_from": read_from}
        if choice is not None:
            if isinstance(choice, str):
                kwargs["choice"] = choice
            elif isinstance(choice, Mapping):
                kwargs["choice"] = (
                    choice.get("id")
                    or choice.get("choice")
                    or choice.get("family")
                    or "auto"
                )
            else:
                kwargs["choice"] = str(choice)
        return self._invoke("choose_family", **kwargs)

    def apply_healthy(
        self,
        seed: str,
        op_ids: list[str] | None = None,
        *,
        known: list[Mapping[str, Any]] | None = None,
        operads: Mapping[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Apply healthy mutation operations to candidate seed text."""
        kwargs: dict[str, Any] = {"seed": seed}
        if op_ids is not None:
            kwargs["op_ids"] = op_ids
        if known is not None:
            kwargs["known"] = [dict(k) for k in known]
        if operads is not None:
            kwargs["operads"] = dict(operads)
        return self._invoke("apply_healthy", **kwargs)


__all__ = [
    "PromptWorkbenchController",
]

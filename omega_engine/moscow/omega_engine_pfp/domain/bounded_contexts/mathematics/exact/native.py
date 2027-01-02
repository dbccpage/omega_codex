"""One call to a native host action that answers `{"ok"}` or `{"error"}`.

AuthorityEffect: None.

The host decides; this module only carries the request and the answer. A
missing host, a failed crossing or an unreadable answer raises
`NativeUnavailable`; a refusal decided by the host raises `NativeRefusal` with
the host's code and message. Neither case falls back to Python.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from .errors import ExactRefusal

_HOST: Any | None = None


class NativeRefusal(ExactRefusal):
    """The host checked the request and refused it."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(code, message)
        self.message = message


class NativeUnavailable(ExactRefusal):
    """The host could not be reached or did not answer in the declared form."""

    def __init__(self, action: str, detail: str) -> None:
        super().__init__("NATIVE_HOST_UNAVAILABLE", f"{action}: {detail}")


def _host() -> Any:
    global _HOST
    if _HOST is None:
        from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost

        _HOST = RustSymbolGameHost()
    return _HOST


def invoke(action: str, payload: Mapping[str, Any]) -> Any:
    """Run `action` and return the host's `ok` value."""
    try:
        response = _host().invoke_runtime(action, dict(payload))
    except Exception as error:  # the host could not be started at all
        raise NativeUnavailable(action, type(error).__name__) from error
    value = getattr(response, "value", None)
    if not isinstance(value, Mapping):
        raise NativeUnavailable(action, str(getattr(response, "error", response)))
    if not value.get("success"):
        raise NativeUnavailable(action, str(value.get("error")))
    result = value.get("result")
    if isinstance(result, Mapping) and "ok" in result:
        return result["ok"]
    if isinstance(result, Mapping) and isinstance(result.get("error"), Mapping):
        error = result["error"]
        raise NativeRefusal(str(error.get("code")), str(error.get("message", "")))
    raise NativeUnavailable(action, "the host answered without ok or error")


__all__ = ["NativeRefusal", "NativeUnavailable", "invoke"]

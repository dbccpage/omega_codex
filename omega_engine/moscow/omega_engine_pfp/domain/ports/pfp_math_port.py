"""Domain port for PFP mathematics computed by the native host.

The dependency complex of a parsed source set and the cohomology certificate
verdicts are computed in Rust. Domain code reaches them only through this
port; an infrastructure adapter registers itself here. An unbound port is the
typed refusal ``PFP_MATH_PORT_UNAVAILABLE``, never a Python fallback.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any, Protocol, runtime_checkable

PORT_UNAVAILABLE = "PFP_MATH_PORT_UNAVAILABLE"
NATIVE_UNAVAILABLE = "PFP_MATH_NATIVE_UNAVAILABLE"


class PfpMathRefusal(RuntimeError):
    """The native PFP mathematics could not answer; ``code`` says why."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


@runtime_checkable
class PfpMathPort(Protocol):
    """The native actions behind the AST cochain and cohomology modules."""

    def build_dependency_complex(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        """Answer `ast_dependency_complex_build`, or raise PfpMathRefusal."""
        ...

    def check_cohomology_certificate(
        self, case: Any, result: Any
    ) -> Mapping[str, Any]:
        """Answer `cohomology_certificate_check`, or raise PfpMathRefusal."""
        ...

    def cohomology_scope_violations(self, case: Any) -> list[dict[str, str]]:
        """Answer `cohomology_scope_violations`; a malformed case raises ValueError."""
        ...


_DEFAULT_PORT: PfpMathPort | None = None


def register_pfp_math_port(port: PfpMathPort | None) -> None:
    """Register (or, with None, clear) the active adapter."""
    global _DEFAULT_PORT
    _DEFAULT_PORT = port


def get_pfp_math_port() -> PfpMathPort:
    """Return the registered adapter, or refuse when none is bound."""
    if _DEFAULT_PORT is None:
        raise PfpMathRefusal(PORT_UNAVAILABLE, "no native PFP mathematics adapter is registered")
    return _DEFAULT_PORT


__all__ = [
    "NATIVE_UNAVAILABLE",
    "PORT_UNAVAILABLE",
    "PfpMathPort",
    "PfpMathRefusal",
    "get_pfp_math_port",
    "register_pfp_math_port",
]

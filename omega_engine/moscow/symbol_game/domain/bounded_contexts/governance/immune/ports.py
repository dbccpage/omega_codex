"""Port to the native legacy immune turn-loop kernel. AuthorityEffect: None.

The rules of this package (danger gate, Hill quorum, proofreading delay,
complement cascade, MHC window and the turn pipeline) are decided in Rust by
``omega_epistemic_immune_system::pfp_turn_loop`` behind the runtime action
``pfp_immune_turn_loop``. The adapter is
``omega_engine_pfp/infrastructure/adapters/rust_immune_turn_loop.py``, which
registers itself on import. With no kernel bound, every decision refuses with
``IMMUNE_KERNEL_UNAVAILABLE``; there is no Python fallback.
"""

from __future__ import annotations

from typing import Any, Mapping, Protocol, runtime_checkable


class ImmuneKernelRefusal(ValueError):
    """A typed refusal from the kernel, or the kernel being unavailable."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code


@runtime_checkable
class ImmuneKernelPort(Protocol):
    def decide(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        """Return the decided value, or raise ImmuneKernelRefusal."""
        ...


_KERNEL: ImmuneKernelPort | None = None


def register_immune_kernel(kernel: ImmuneKernelPort | None) -> None:
    """Bind (or, with None, clear) the kernel the immune rules run on."""
    global _KERNEL
    _KERNEL = kernel


def decide(request: Mapping[str, Any]) -> Mapping[str, Any]:
    """Send one request to the bound kernel."""
    if _KERNEL is None:
        raise ImmuneKernelRefusal(
            "IMMUNE_KERNEL_UNAVAILABLE",
            "IMMUNE_KERNEL_UNAVAILABLE: no immune kernel is bound; import "
            "omega_engine_pfp.infrastructure.adapters.rust_immune_turn_loop",
        )
    return _KERNEL.decide(request)


__all__ = ["ImmuneKernelPort", "ImmuneKernelRefusal", "decide", "register_immune_kernel"]

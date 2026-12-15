"""Operad infrastructure adapters."""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .higher_operad_adapter import HigherOperadAdapter
    from .native_derivation_map_adapter import NativeDerivationMapAdapter
    from .native_host_workflow_adapter import NativeWorkflowHostAdapter

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "HigherOperadAdapter": (".higher_operad_adapter", "HigherOperadAdapter"),
    "NativeDerivationMapAdapter": (".native_derivation_map_adapter", "NativeDerivationMapAdapter"),
    "NativeWorkflowHostAdapter": (".native_host_workflow_adapter", "NativeWorkflowHostAdapter"),
}

__all__ = [
    "HigherOperadAdapter",
    "NativeDerivationMapAdapter",
    "NativeWorkflowHostAdapter",
]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))

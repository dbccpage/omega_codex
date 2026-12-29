"""Domain events for OEWAS V3."""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .catalog_compiled_v3 import CatalogCompiledV3
    from .composition_bound_v3 import CompositionBoundV3
    from .document_imported_v3 import DocumentImportedV3
    from .domain_event_v3 import DomainEventV3, _event_value
    from .estate_captured_v3 import EstateCapturedV3
    from .operation_declared_v3 import OperationDeclaredV3
    from .skill_consolidation_recorded_v3 import SkillConsolidationRecordedV3

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "CatalogCompiledV3": (".catalog_compiled_v3", "CatalogCompiledV3"),
    "CompositionBoundV3": (".composition_bound_v3", "CompositionBoundV3"),
    "DocumentImportedV3": (".document_imported_v3", "DocumentImportedV3"),
    "DomainEventV3": (".domain_event_v3", "DomainEventV3"),
    "EstateCapturedV3": (".estate_captured_v3", "EstateCapturedV3"),
    "OperationDeclaredV3": (".operation_declared_v3", "OperationDeclaredV3"),
    "SkillConsolidationRecordedV3": (".skill_consolidation_recorded_v3", "SkillConsolidationRecordedV3"),
    "_event_value": (".domain_event_v3", "_event_value"),
}

__all__ = [
    "CatalogCompiledV3",
    "CompositionBoundV3",
    "DocumentImportedV3",
    "DomainEventV3",
    "EstateCapturedV3",
    "OperationDeclaredV3",
    "SkillConsolidationRecordedV3",
    "_event_value",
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

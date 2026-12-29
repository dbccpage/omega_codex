"""Queries and Query Handlers for OEWAS V3."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .get_catalog import GetCatalogHandler
    from .get_catalog_query import GetCatalogQuery
    from .validate_workflows import ValidateWorkflowsHandler
    from .validate_workflows_query import ValidateWorkflowsQuery

__all__ = [
    "GetCatalogHandler",
    "GetCatalogQuery",
    "ValidateWorkflowsHandler",
    "ValidateWorkflowsQuery",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "GetCatalogHandler": (".get_catalog", "GetCatalogHandler"),
    "GetCatalogQuery": (".get_catalog_query", "GetCatalogQuery"),
    "ValidateWorkflowsHandler": (".validate_workflows", "ValidateWorkflowsHandler"),
    "ValidateWorkflowsQuery": (".validate_workflows_query", "ValidateWorkflowsQuery"),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))

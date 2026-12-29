"""DTOs for OEWAS V3 Application Layer."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .api_error_dto import ApiErrorDTO
    from .catalog_view_dto import CatalogViewDTO
    from .compile_catalog_result_dto import CompileCatalogResultDTO
    from .licensed_term_result_dto import LicensedTermResultDTO
    from .projection_result_dto import ProjectionResultDTO
    from .signed_manifest_envelope_dto import SignedManifestEnvelopeDTO
    from .verify_catalog_result_dto import VerifyCatalogResultDTO
    from .workflow_edge_dto import WorkflowEdgeDTO
    from .workflow_node_dto import WorkflowNodeDTO
    from .workflow_validation_result_dto import WorkflowValidationResultDTO

__all__ = [
    "ApiErrorDTO",
    "CatalogViewDTO",
    "CompileCatalogResultDTO",
    "LicensedTermResultDTO",
    "ProjectionResultDTO",
    "SignedManifestEnvelopeDTO",
    "VerifyCatalogResultDTO",
    "WorkflowEdgeDTO",
    "WorkflowNodeDTO",
    "WorkflowValidationResultDTO",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "ApiErrorDTO": (".api_error_dto", "ApiErrorDTO"),
    "CatalogViewDTO": (".catalog_view_dto", "CatalogViewDTO"),
    "CompileCatalogResultDTO": (".compile_catalog_result_dto", "CompileCatalogResultDTO"),
    "LicensedTermResultDTO": (".licensed_term_result_dto", "LicensedTermResultDTO"),
    "ProjectionResultDTO": (".projection_result_dto", "ProjectionResultDTO"),
    "SignedManifestEnvelopeDTO": (".signed_manifest_envelope_dto", "SignedManifestEnvelopeDTO"),
    "VerifyCatalogResultDTO": (".verify_catalog_result_dto", "VerifyCatalogResultDTO"),
    "WorkflowEdgeDTO": (".workflow_edge_dto", "WorkflowEdgeDTO"),
    "WorkflowNodeDTO": (".workflow_node_dto", "WorkflowNodeDTO"),
    "WorkflowValidationResultDTO": (".workflow_validation_result_dto", "WorkflowValidationResultDTO"),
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

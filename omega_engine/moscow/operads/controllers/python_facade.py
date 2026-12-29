"""Python Facade: OeopApiV3 returning railway-oriented Result[SuccessDTO, ApiErrorDTO]."""

from __future__ import annotations

from typing import List, Optional

from omega_engine_operations.domain.rop.result import Err, Result
from ..application.commands.compile_catalog import CompileCatalogHandler
from ..application.commands.compile_catalog_command import CompileCatalogCommand
from ..application.commands.compile_licensed_term import CompileLicensedTermHandler
from ..application.commands.compile_licensed_term_command import CompileLicensedTermCommand
from ..application.commands.compile_projection import CompileProjectionHandler
from ..application.commands.compile_projection_command import CompileProjectionCommand
from ..application.commands.verify_catalog import VerifyCatalogHandler
from ..application.commands.verify_catalog_command import VerifyCatalogCommand
from ..application.dtos.api_error_dto import ApiErrorDTO
from ..application.dtos.catalog_view_dto import CatalogViewDTO
from ..application.dtos.compile_catalog_result_dto import CompileCatalogResultDTO
from ..application.dtos.licensed_term_result_dto import LicensedTermResultDTO
from ..application.dtos.projection_result_dto import ProjectionResultDTO
from ..application.dtos.verify_catalog_result_dto import VerifyCatalogResultDTO
from ..application.dtos.workflow_edge_dto import WorkflowEdgeDTO
from ..application.dtos.workflow_node_dto import WorkflowNodeDTO
from ..application.dtos.workflow_validation_result_dto import WorkflowValidationResultDTO
from ..application.queries.get_catalog import GetCatalogHandler
from ..application.queries.get_catalog_query import GetCatalogQuery
from ..application.queries.validate_workflows import ValidateWorkflowsHandler
from ..application.queries.validate_workflows_query import ValidateWorkflowsQuery
from ..domain.value_objects.identifier import (
    CausationId,
    CorrelationId,
    EstateRef,
    IdempotencyKey,
)


class OeopApiV3:
    def __init__(
        self,
        compile_catalog_handler: CompileCatalogHandler,
        verify_catalog_handler: VerifyCatalogHandler,
        compile_projection_handler: CompileProjectionHandler,
        compile_licensed_term_handler: CompileLicensedTermHandler,
        validate_workflows_handler: ValidateWorkflowsHandler,
        get_catalog_handler: GetCatalogHandler,
    ) -> None:
        self._compile_catalog = compile_catalog_handler
        self._verify_catalog = verify_catalog_handler
        self._compile_projection = compile_projection_handler
        self._compile_licensed_term = compile_licensed_term_handler
        self._validate_workflows = validate_workflows_handler
        self._get_catalog = get_catalog_handler

    def compile_catalog(
        self,
        estate_ref: str = "canonical",
        correlation_id: str = "req-001",
        causation_id: str = "init",
        idempotency_key: Optional[str] = None,
        expected_version: Optional[int] = None,
    ) -> Result[CompileCatalogResultDTO, ApiErrorDTO]:
        try:
            if idempotency_key is not None and type(idempotency_key) is not str:
                raise TypeError("idempotency_key must be a string")
            if expected_version is not None and (type(expected_version) is not int or expected_version < 0):
                raise ValueError("expected_version must be a nonnegative integer")
            cmd = CompileCatalogCommand(
                estate_ref=EstateRef(estate_ref),
                correlation_id=CorrelationId(correlation_id),
                causation_id=CausationId(causation_id),
                idempotency_key=IdempotencyKey(idempotency_key) if idempotency_key is not None else None,
                expected_version=expected_version,
            )
        except (TypeError, ValueError) as error:
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message=str(error), status_code=400))
        return self._compile_catalog.handle(cmd)

    def verify_catalog(
        self,
        catalog_id: str,
        correlation_id: str = "req-001",
        causation_id: str = "init",
    ) -> Result[VerifyCatalogResultDTO, ApiErrorDTO]:
        try:
            if type(catalog_id) is not str or not catalog_id.strip():
                raise ValueError("catalog_id must be nonempty text")
            cmd = VerifyCatalogCommand(catalog_id=catalog_id,
                correlation_id=CorrelationId(correlation_id), causation_id=CausationId(causation_id))
        except (TypeError, ValueError) as error:
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message=str(error), status_code=400))
        return self._verify_catalog.handle(cmd)

    def compile_projection(
        self,
        catalog_id: str,
        target_format: str = "operad_v1",
        correlation_id: str = "req-001",
        causation_id: str = "init",
    ) -> Result[ProjectionResultDTO, ApiErrorDTO]:
        try:
            if any(type(value) is not str or not value.strip() for value in (catalog_id, target_format)):
                raise ValueError("catalog_id and target_format must be nonempty text")
            cmd = CompileProjectionCommand(catalog_id=catalog_id, target_format=target_format,
                correlation_id=CorrelationId(correlation_id), causation_id=CausationId(causation_id))
        except (TypeError, ValueError) as error:
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message=str(error), status_code=400))
        return self._compile_projection.handle(cmd)

    def compile_licensed_term(
        self,
        agent_id: str,
        term_expr: str,
        correlation_id: str = "req-001",
        causation_id: str = "init",
    ) -> Result[LicensedTermResultDTO, ApiErrorDTO]:
        try:
            if any(type(value) is not str or not value.strip() for value in (agent_id, term_expr)):
                raise ValueError("agent_id and term_expr must be nonempty text")
            cmd = CompileLicensedTermCommand(agent_id=agent_id, term_expr=term_expr,
                correlation_id=CorrelationId(correlation_id), causation_id=CausationId(causation_id))
        except (TypeError, ValueError) as error:
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message=str(error), status_code=400))
        return self._compile_licensed_term.handle(cmd)

    def validate_workflows(
        self,
        nodes: List[dict],
        edges: List[dict],
    ) -> Result[WorkflowValidationResultDTO, ApiErrorDTO]:
        if (not isinstance(nodes, (list, tuple)) or not isinstance(edges, (list, tuple))
                or any(type(item) is not dict for item in (*nodes, *edges))):
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message="nodes and edges must be arrays of objects", status_code=400))
        for node in nodes:
            if (any(type(node.get(key, "")) is not str for key in ("node_id", "operation_id"))
                    or any(type(node.get(key, [])) not in (list, tuple) or any(type(v) is not str for v in node.get(key, [])) for key in ("inputs", "outputs"))
                    or any(type(node.get(key, {})) is not dict or any(type(k) is not str or type(v) is not str for k, v in node.get(key, {}).items()) for key in ("input_colours", "output_colours"))):
                return Err(ApiErrorDTO(code="REQUEST_INVALID", message="invalid workflow node", status_code=400))
        for edge in edges:
            if any(type(edge.get(key, "")) is not str for key in ("source_node_id", "source_output", "target_node_id", "target_input")):
                return Err(ApiErrorDTO(code="REQUEST_INVALID", message="invalid workflow edge", status_code=400))
        node_dtos = tuple(
            WorkflowNodeDTO(
                node_id=n.get("node_id", ""),
                operation_id=n.get("operation_id", ""),
                inputs=tuple(n.get("inputs", [])),
                outputs=tuple(n.get("outputs", [])),
                input_colours=tuple(sorted(
                    (str(name), str(colour))
                    for name, colour in n.get("input_colours", {}).items()
                )) if isinstance(n.get("input_colours", {}), dict) else (),
                output_colours=tuple(sorted(
                    (str(name), str(colour))
                    for name, colour in n.get("output_colours", {}).items()
                )) if isinstance(n.get("output_colours", {}), dict) else (),
            )
            for n in nodes
        )
        edge_dtos = tuple(
            WorkflowEdgeDTO(
                source_node_id=e.get("source_node_id", ""),
                source_output=e.get("source_output", ""),
                target_node_id=e.get("target_node_id", ""),
                target_input=e.get("target_input", ""),
            )
            for e in edges
        )
        query = ValidateWorkflowsQuery(nodes=node_dtos, edges=edge_dtos)
        return self._validate_workflows.handle(query)

    def get_catalog(self, catalog_id: str) -> Result[CatalogViewDTO, ApiErrorDTO]:
        if type(catalog_id) is not str or not catalog_id.strip():
            return Err(ApiErrorDTO(code="REQUEST_INVALID", message="catalog_id must be nonempty text", status_code=400))
        query = GetCatalogQuery(catalog_id=catalog_id)
        return self._get_catalog.handle(query)

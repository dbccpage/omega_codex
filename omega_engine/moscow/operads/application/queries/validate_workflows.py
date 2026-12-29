"""Thin workflow graph DTO adapter to the native runtime."""

from __future__ import annotations

from dataclasses import asdict

from ...domain.workflow_runtime_port import WorkflowRuntimePort
from omega_engine_operations.domain.rop.result import Err, Ok, Result

from ..dtos.api_error_dto import ApiErrorDTO
from .validate_workflows_query import ValidateWorkflowsQuery
from ..dtos.workflow_validation_result_dto import WorkflowValidationResultDTO


class ValidateWorkflowsHandler:
    def __init__(self, runtime: WorkflowRuntimePort) -> None:
        self._runtime = runtime

    def handle(
        self, query: ValidateWorkflowsQuery
    ) -> Result[WorkflowValidationResultDTO, ApiErrorDTO]:
        response = self._runtime.validate_graph(asdict(query))
        if isinstance(response, Err):
            return Err(
                ApiErrorDTO(
                    code=response.error.code, message=response.error.message, status_code=503
                )
            )
        envelope = response.value
        if type(envelope) is not dict or type(envelope.get("success")) is not bool:
            return Err(
                ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native envelope")
            )
        if not envelope["success"]:
            return Err(
                ApiErrorDTO(
                    code="WORKFLOW_GRAPH_DISPATCH_FAILED",
                    message=str(envelope.get("error")),
                    status_code=500,
                )
            )
        reply = envelope.get("result")
        if type(reply) is not dict or "refusal" not in reply:
            return Err(ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native reply"))
        if reply["refusal"] is not None:
            if (
                type(reply["refusal"]) is not dict
                or type(reply["refusal"].get("code")) is not str
                or type(reply["refusal"].get("message")) is not str
            ):
                return Err(
                    ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native refusal")
                )
            return Err(
                ApiErrorDTO(code=reply["refusal"]["code"], message=reply["refusal"]["message"])
            )
        outcome = reply.get("outcome")
        if type(outcome) is not dict:
            return Err(ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native outcome"))
        wire = dict(outcome)
        allowed = {
            "is_valid",
            "node_count",
            "edge_count",
            "cycles",
            "execution_stages",
            "colour_mismatches",
            "orphaned_edges",
            "topological_order",
            "duplicate_node_ids",
            "typed_interface",
        }
        if set(wire) - allowed:
            return Err(
                ApiErrorDTO(
                    code="GRAPH_RESULT_MALFORMED", message="Unexpected native report fields"
                )
            )
        if (
            type(wire.get("is_valid")) is not bool
            or type(wire.get("node_count")) is not int
            or type(wire.get("edge_count")) is not int
            or any(
                type(wire.get(key)) is not list
                for key in (
                    "cycles",
                    "execution_stages",
                    "colour_mismatches",
                    "orphaned_edges",
                    "topological_order",
                    "duplicate_node_ids",
                )
            )
        ):
            return Err(
                ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native report fields")
            )
        if any(
            type(row) is not list for key in ("cycles", "execution_stages") for row in wire[key]
        ):
            return Err(
                ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native report rows")
            )
        if (
            wire["node_count"] != len(query.nodes)
            or wire["edge_count"] != len(query.edges)
            or any(
                type(value) is not str
                for key in (
                    "colour_mismatches",
                    "orphaned_edges",
                    "topological_order",
                    "duplicate_node_ids",
                )
                for value in wire[key]
            )
            or any(
                type(value) is not str
                for key in ("cycles", "execution_stages")
                for row in wire[key]
                for value in row
            )
        ):
            return Err(
                ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="Invalid native report contents")
            )
        if (
            query.typed is not None
            and wire.get("is_valid") is True
            and type(wire.get("typed_interface")) is not dict
        ):
            return Err(
                ApiErrorDTO(code="GRAPH_RESULT_MALFORMED", message="typed native interface absent")
            )
        for key in ("cycles", "execution_stages"):
            wire[key] = tuple(tuple(row) for row in wire[key])
        for key in (
            "colour_mismatches",
            "orphaned_edges",
            "topological_order",
            "duplicate_node_ids",
        ):
            wire[key] = tuple(wire[key])
        return Ok(WorkflowValidationResultDTO(**wire))

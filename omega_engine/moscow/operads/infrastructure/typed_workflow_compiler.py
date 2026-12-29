"""Compile explicit workflows through the existing native graph and typed plan ports."""

from __future__ import annotations
from omega_engine.moscow.operads.infrastructure.native_workflow_runtime import build_workflow_validator

import argparse
import sys
from dataclasses import asdict
from pathlib import Path

from ..application.commands.compile_catalog import operation_content_digest
from ..application.queries.validate_workflows import ValidateWorkflowsHandler
from ..contracts.typed_capabilities_v1 import canonical_bytes
from ..contracts.typed_workflow_v1 import (
    TypedWorkflowWireV1,
    canonical_workflow_bytes,
    parse_typed_workflow,
)
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from .typed_contract_compiler import compile_typed_contracts


def example_workflow(repo_root: Path) -> TypedWorkflowV1:
    """Create an explicit new declaration; never repin an existing workflow."""
    bundle = compile_typed_contracts(repo_root)
    by_id = {str(doc.operations[0].operation_id): doc for doc in bundle.documents}
    nodes = []
    for node_id, operation_id in (
        ("audit", "woland-claim-audit"),
        ("falsifier", "woland-scope-falsifier"),
    ):
        doc = by_id[operation_id]
        nodes.append(
            WorkflowNodeV1(
                node_id,
                operation_id,
                str(doc.raw_digest),
                str(operation_content_digest(doc.operations[0])),
            )
        )
    return TypedWorkflowV1(
        "woland-claim-audit-workflow",
        "audit",
        tuple(nodes),
        (WorkflowBindingV1("falsifier", "audit", 0),),
        (WorkflowInputV1("falsifier", 0), WorkflowInputV1("audit", 1)),
    )


def _compile_receipt(
    root: Path,
    workflow_path: Path,
    allowed_effects: frozenset[str],
    allowed_tool_refs: frozenset[str],
) -> dict:
    workflow = parse_typed_workflow(workflow_path.read_bytes()).to_domain()
    from ..application.typed_workflow_compiler import compile_typed_workflow
    from ..application.woland_candidate_plan import port_contract

    bundle = compile_typed_contracts(root)
    selected_ids = {node.operation_id for node in workflow.nodes}
    compilation = compile_typed_workflow(
        tuple(
            doc
            for doc in bundle.all_documents
            if str(doc.operations[0].operation_id) in selected_ids
        ),
        workflow,
        validate_graph=build_workflow_validator().handle,
        allowed_effects=allowed_effects,
        allowed_tool_refs=allowed_tool_refs,
    )
    if compilation.is_err:
        raise compilation.error
    compiled = compilation.value
    return {
        "schema_version": "oewas.typed-workflow-check.v1",
        "authority_effect": "None",
        "admission": compiled.plan.admission,
        "runtime_activation": "HOLD",
        "workflow_digest": compiled.workflow_digest,
        "plan_digest": compiled.plan.plan_digest,
        "contracts_digest": bundle.contracts_digest,
        "occurrence_order": compiled.occurrence_order,
        "inputs": [port_contract(port) for port in compiled.plan.inputs],
        "output": port_contract(compiled.plan.output),
        "native_graph_report": asdict(compiled.native_report),
        "native_source_binding": "not_attested_by_this_command",
        "evidence_grade": "FINITE_TYPED_INSTRUCTION_GRAPH",
    }


def main(argv: list[str] | None = None) -> int:
    """Inbound CLI driving adapter; canonically defined in frontend.cli.typed_workflow_cli."""
    from ..frontend.cli.typed_workflow_cli import main as _cli_main

    return _cli_main(argv)


if __name__ == "__main__":
    raise SystemExit(main())

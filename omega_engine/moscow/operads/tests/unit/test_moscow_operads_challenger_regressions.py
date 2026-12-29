"""Challenger regression tests for Moscow operads Terms/strict-input/alias boundaries.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine.moscow.operads.application.commands.compile_catalog import (
    operation_content_digest,
)
from omega_engine.moscow.operads.application.dtos.workflow_validation_result_dto import (
    WorkflowValidationResultDTO,
)
from omega_engine.moscow.operads.application.token_diet_compiler import TokenDietCompiler
from omega_engine.moscow.operads.application.typed_workflow_compiler import (
    compile_typed_workflow,
)
from omega_engine.moscow.operads.application.woland_candidate_plan import port_contract
from omega_engine.moscow.operads.domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from omega_engine.moscow.operads.domain.operad_operation import OperadOperation
from omega_engine.moscow.operads.domain.substitution_error import SubstitutionError
from omega_engine.moscow.operads.infrastructure.typed_contract_compiler import (
    compile_typed_contracts,
)
from omega_engine_pfp.domain.bounded_contexts.verification.contracts.staged_operad import (
    StageFrame,
    json_digest,
)
from omega_engine_pfp.domain.ports.operad_ports import OperadPortReceipt

REPO_ROOT = Path(__file__).resolve().parents[5]


def _sample_stage_frame() -> StageFrame:
    seed = {"task": "challenger-probe"}
    return StageFrame(
        stages=(1,),
        completed_count=0,
        demo_id="demo-challenger",
        original_seed=seed,
        original_seed_sha256=json_digest(seed),
    )


def test_stage_frame_to_terms_receipt_rejects_str_sequence_splitting() -> None:
    frame = _sample_stage_frame()
    with pytest.raises((TypeError, ValueError)):
        frame.to_terms_receipt(holds_on="term.as.str")  # type: ignore[arg-type]
    with pytest.raises((TypeError, ValueError)):
        frame.to_terms_receipt(holds_on=("term.ok",), supplies_terms="sup.as.str")  # type: ignore[arg-type]
    valid = frame.to_terms_receipt(holds_on=("term.ok",), supplies_terms=("sup.ok",))
    assert valid["holds_on"] == ["term.ok"]
    assert valid["authority_effect"] == "None"


def test_operad_port_receipt_rejects_str_holds_on_and_non_tuple() -> None:
    with pytest.raises((TypeError, ValueError)):
        OperadPortReceipt(receipt_id="r1", holds_on="term.as.str")  # type: ignore[arg-type]
    with pytest.raises((TypeError, ValueError)):
        OperadPortReceipt(receipt_id="r1", holds_on=("term.ok",), supplies_terms="sup.as.str")  # type: ignore[arg-type]
    valid = OperadPortReceipt(receipt_id="r1", holds_on=("term.ok",), supplies_terms=("sup.ok",))
    assert valid.authority_effect == "None"


def test_operad_operation_rejects_whitespace_only_terms() -> None:
    with pytest.raises(SubstitutionError):
        OperadOperation("op_ws", ("Code",), "Audit", holds_on=("   ",))
    with pytest.raises(SubstitutionError):
        OperadOperation("op_ws2", ("Code",), "Audit", supplies_terms=("   ",))
    valid = OperadOperation("op_ok", ("Code",), "Audit", holds_on=("term.ok",), supplies_terms=("sup.ok",))
    assert valid.to_receipt("rcpt-1")["authority_effect"] == "None"


def test_token_diet_compiler_rejects_str_and_empty_terms() -> None:
    compiler = TokenDietCompiler()
    stages = [{"id": "a", "idempotent": True}]
    with pytest.raises((TypeError, ValueError)):
        compiler.compile_with_witness(stages, holds_on="term.as.str")  # type: ignore[arg-type]
    with pytest.raises((TypeError, ValueError)):
        compiler.compile_with_witness(stages, holds_on=("", "  "))
    ok = compiler.compile_with_witness(stages, holds_on=("term.ok",), supplies_terms=("sup.ok",))
    assert ok.holds_on == ("term.ok",)
    assert ok.to_receipt("rcpt-diet")["authority_effect"] == "None"


def test_compile_typed_workflow_rejects_str_and_empty_terms() -> None:
    docs = compile_typed_contracts(REPO_ROOT).documents
    wf = TypedWorkflowV1(
        "woland-review",
        "audit",
        tuple(
            WorkflowNodeV1(
                n,
                str(doc.operations[0].operation_id),
                str(doc.raw_digest),
                str(operation_content_digest(doc.operations[0])),
            )
            for n, doc in zip(("audit", "guard"), docs, strict=True)
        ),
        (WorkflowBindingV1("guard", "audit", 0),),
        (WorkflowInputV1("guard", 0), WorkflowInputV1("audit", 1)),
    )

    def _validate(query):
        by_id = {n.node_id: n for n in query.nodes}
        docs_by_op = {str(d.operations[0].operation_id): d.operations[0] for d in docs}
        op_guard = docs_by_op[by_id["guard"].operation_id]
        op_audit = docs_by_op[by_id["audit"].operation_id]
        return Ok(
            WorkflowValidationResultDTO(
                is_valid=True,
                node_count=2,
                edge_count=1,
                colour_mismatches=(),
                orphaned_edges=(),
                duplicate_node_ids=(),
                cycles=(),
                topological_order=("guard", "audit"),
                execution_stages=(("guard",), ("audit",)),
                typed_interface={
                    "inputs": [
                        list(port_contract(op_guard.inputs[0])),
                        list(port_contract(op_audit.inputs[1])),
                    ],
                    "output": list(port_contract(op_audit.output)),
                    "occurrence_order": ["guard", "audit"],
                },
            )
        )

    res_str = compile_typed_workflow(
        docs,
        wf,
        validate_graph=_validate,
        allowed_effects=frozenset({"read_subject", "emit_finding"}),
        holds_on="term.as.str",  # type: ignore[arg-type]
    )
    assert res_str.is_err

    res_empty = compile_typed_workflow(
        docs,
        wf,
        validate_graph=_validate,
        allowed_effects=frozenset({"read_subject", "emit_finding"}),
        holds_on=("", "  "),
    )
    assert res_empty.is_err


def test_live_openrouter_transport_imports_without_domain_alias_finder() -> None:
    script = (
        "import sys; "
        f"sys.path.insert(0, {str(REPO_ROOT)!r}); "
        "import omega_engine_pfp.domain; "
        "sys.meta_path = [f for f in sys.meta_path if type(f).__name__ != '_DomainAliasFinder']; "
        "import omega_engine_woland.infrastructure.live_openrouter_transport as lot; "
        "assert hasattr(lot, 'LiveOpenRouterSymbolGameTransport')"
    )
    proc = subprocess.run(
        [sys.executable, "-c", script],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert proc.returncode == 0, proc.stderr


def test_architecture_class_inventory_includes_port_colour_and_terms_facet() -> None:
    inv_path = REPO_ROOT / "omega_engine_operads/documentation/architecture_class_inventory.json"
    inventory = json.loads(inv_path.read_text(encoding="utf-8"))
    modules = {row["module"] for row in inventory["classes"]}
    assert "omega_engine/moscow/operads/domain/port_colour.py" in modules
    assert "omega_engine/moscow/operads/domain/value_objects/terms_facet.py" in modules

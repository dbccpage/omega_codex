"""Unit tests for TokenDietCompiler (Feature 22).

AuthorityEffect: None
"""

from __future__ import annotations

import pytest

from omega_engine.moscow.operads.application.token_diet_compiler import TokenDietCompiler
from omega_engine.moscow.operads.domain.skill_garden.typed_op import TypedOp


def test_adjacent_idempotent_stages_collapse():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "norm", "idempotent": True, "cost_tokens": 10},
        {"id": "norm", "idempotent": True, "cost_tokens": 10},
        {"id": "norm", "idempotent": True, "cost_tokens": 10},
        {"id": "check", "idempotent": False, "cost_tokens": 20},
    ]
    reduced = compiler.quotient_pipeline(stages)
    assert len(reduced) == 2
    assert reduced[0]["id"] == "norm"
    assert reduced[1]["id"] == "check"


def test_non_idempotent_duplicates_preserved():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "mutate", "idempotent": False},
        {"id": "mutate", "idempotent": False},
    ]
    reduced = compiler.quotient_pipeline(stages)
    assert len(reduced) == 2


def test_non_adjacent_duplicates_preserved():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "a", "idempotent": True},
        {"id": "b", "idempotent": True},
        {"id": "a", "idempotent": True},
        {"id": "b", "idempotent": True},
    ]
    reduced = compiler.quotient_pipeline(stages)
    assert len(reduced) == 4


def test_non_commuting_order_strictly_preserved():
    compiler = TokenDietCompiler()
    p1 = [{"id": "a", "idempotent": False}, {"id": "b", "idempotent": False}]
    p2 = [{"id": "b", "idempotent": False}, {"id": "a", "idempotent": False}]
    assert compiler.quotient_pipeline(p1) != compiler.quotient_pipeline(p2)
    assert compiler.compute_trace_digest(p1) != compiler.compute_trace_digest(p2)


def test_port_colour_mismatch_raises_refusal():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "s1", "input_colour": "RawDraft", "output_colour": "NormalizedWire", "idempotent": True},
        {"id": "s2", "input_colour": "CheckedArtifact", "output_colour": "Answer", "idempotent": True},
    ]
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline(stages)


def test_typed_op_instances_quotiented():
    compiler = TokenDietCompiler()
    op1 = TypedOp(op_id="norm", input_colour="Contract", output_colour="Contract", is_idempotent=True)
    op2 = TypedOp(op_id="norm", input_colour="Contract", output_colour="Contract", is_idempotent=True)
    op3 = TypedOp(op_id="audit", input_colour="Contract", output_colour="Contract", is_idempotent=False)
    reduced = compiler.quotient_pipeline([op1, op2, op3])
    assert len(reduced) == 2
    assert reduced[0] == op1
    assert reduced[1] == op3


def test_compile_with_witness_emits_valid_result():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "a", "idempotent": True, "cost_tokens": 15},
        {"id": "a", "idempotent": True, "cost_tokens": 15},
        {"id": "b", "idempotent": False, "cost_tokens": 25},
        {"id": "c", "idempotent": False, "cost_tokens": 10},
    ]
    res = compiler.compile_with_witness(stages)
    assert res.witness.raw_length == 4
    assert res.witness.reduced_length == 3
    assert res.witness.tree_witness is not None
    assert res.witness.is_associative is True
    assert len(res.stages) == 3
    assert res.token_cost == 50
    assert res.trace_digest.startswith("sha256:")


def test_compile_with_witness_unverified_associativity_when_under_3_stages():
    compiler = TokenDietCompiler()
    stages = [
        {"id": "a", "idempotent": True, "cost_tokens": 15},
        {"id": "b", "idempotent": False, "cost_tokens": 25},
    ]
    res = compiler.compile_with_witness(stages)
    assert res.witness.raw_length == 2
    assert res.witness.reduced_length == 2
    assert res.witness.tree_witness is None
    assert res.witness.is_associative is False


def test_verify_associativity_sequential_triad():
    compiler = TokenDietCompiler()
    assert compiler.verify_associativity("h", "g", "f") is True


def test_quotient_workflows_partitions_into_equivalence_classes():
    compiler = TokenDietCompiler()
    workflows = {
        "wf1": [{"id": "n", "idempotent": True}, {"id": "n", "idempotent": True}, {"id": "c", "idempotent": False}],
        "wf2": [{"id": "n", "idempotent": True}, {"id": "c", "idempotent": False}],
        "wf3": [{"id": "c", "idempotent": False}, {"id": "n", "idempotent": True}],
    }
    classes = compiler.quotient_workflows(workflows)
    # wf1 and wf2 have identical reduced trace [n, c], wf3 has [c, n]
    assert len(classes) == 2
    found_wf1_wf2 = False
    found_wf3 = False
    for digest, ids in classes.items():
        if set(ids) == {"wf1", "wf2"}:
            found_wf1_wf2 = True
        elif set(ids) == {"wf3"}:
            found_wf3 = True
    assert found_wf1_wf2 and found_wf3

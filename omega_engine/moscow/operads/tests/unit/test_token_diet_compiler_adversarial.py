"""Adversarial stress-test suite for TokenDietCompiler (Feature 22).

Tests noncommuting order preservation, non-adjacent duplicate preservation,
non-idempotent duplicate preservation, and fail-closed port/boundary validation.

AuthorityEffect: None
"""

from __future__ import annotations

import itertools

import pytest

from omega_engine.moscow.operads.application.token_diet_compiler import TokenDietCompiler
from omega_engine.moscow.operads.domain.skill_garden.typed_op import TypedOp

# ==============================================================================
# 1. Adversarial Reordering Attacks
# ==============================================================================

def test_adversarial_reordering_permutations_distinct_digests():
    """All permutations of noncommuting stages must produce distinct trace digests."""
    compiler = TokenDietCompiler()
    ops = [
        {"id": "norm", "kind": "trans", "input_colour": "Code", "output_colour": "Code", "idempotent": True},
        {"id": "check", "kind": "gate", "input_colour": "Code", "output_colour": "Code", "idempotent": True},
        {"id": "audit", "kind": "review", "input_colour": "Code", "output_colour": "Code", "idempotent": True},
    ]

    perms = list(itertools.permutations(ops))
    assert len(perms) == 6

    digests = set()
    workflows = {}
    for i, p in enumerate(perms):
        q = compiler.quotient_pipeline(list(p))
        assert len(q) == 3
        d = compiler.compute_trace_digest(q)
        digests.add(d)
        workflows[f"wf_{i}"] = list(p)

    assert len(digests) == 6, f"Expected 6 unique digests, got {len(digests)}"

    classes = compiler.quotient_workflows(workflows)
    assert len(classes) == 6, f"Expected 6 equivalence classes, got {len(classes)}"


def test_adversarial_reordering_with_adjacent_duplicates():
    """Pipelines with adjacent duplicates in different relative orders must not commute."""
    compiler = TokenDietCompiler()
    a = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    b = {"id": "B", "input_colour": "Code", "output_colour": "Code", "idempotent": True}

    # [A, A, B] -> [A, B]
    # [A, B, A] -> [A, B, A]
    # [B, A, A] -> [B, A]
    p1 = compiler.quotient_pipeline([a, a, b])
    p2 = compiler.quotient_pipeline([a, b, a])
    p3 = compiler.quotient_pipeline([b, a, a])

    assert len(p1) == 2
    assert len(p2) == 3
    assert len(p3) == 2

    d1 = compiler.compute_trace_digest(p1)
    d2 = compiler.compute_trace_digest(p2)
    d3 = compiler.compute_trace_digest(p3)

    assert d1 != d2
    assert d2 != d3
    assert d1 != d3


def test_adversarial_reordering_four_stages():
    """All 24 permutations of 4 stages produce 24 unique digests."""
    compiler = TokenDietCompiler()
    ops = [
        {"id": f"op_{i}", "kind": "op", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
        for i in range(4)
    ]
    perms = list(itertools.permutations(ops))
    digests = {compiler.compute_trace_digest(compiler.quotient_pipeline(list(p))) for p in perms}
    assert len(digests) == 24


# ==============================================================================
# 2. Non-Adjacent Duplicate Collapse Attacks
# ==============================================================================

def test_adversarial_non_adjacent_duplicates_strictly_preserved():
    """Non-adjacent duplicates [A, B, A] must NEVER be collapsed."""
    compiler = TokenDietCompiler()
    a = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    b = {"id": "B", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    c = {"id": "C", "input_colour": "Code", "output_colour": "Code", "idempotent": True}

    # [A, B, A] remains 3
    q1 = compiler.quotient_pipeline([a, b, a])
    assert len(q1) == 3
    assert [s["id"] for s in q1] == ["A", "B", "A"]

    # [A, B, A, B] remains 4
    q2 = compiler.quotient_pipeline([a, b, a, b])
    assert len(q2) == 4

    # [A, B, A, B, A] remains 5
    q3 = compiler.quotient_pipeline([a, b, a, b, a])
    assert len(q3) == 5

    # [A, B, C, B, A] remains 5
    q4 = compiler.quotient_pipeline([a, b, c, b, a])
    assert len(q4) == 5


def test_adversarial_collapse_interleaved_duplicates():
    """Collapsing inner duplicates [A, B, B, A] leaves non-adjacent [A, B, A] intact."""
    compiler = TokenDietCompiler()
    a = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    b = {"id": "B", "input_colour": "Code", "output_colour": "Code", "idempotent": True}

    # B, B collapses to B, leaving [A, B, A]
    q = compiler.quotient_pipeline([a, b, b, a])
    assert len(q) == 3
    assert [s["id"] for s in q] == ["A", "B", "A"]

    # [A, A, B, A, A] -> [A, B, A]
    q2 = compiler.quotient_pipeline([a, a, b, a, a])
    assert len(q2) == 3
    assert [s["id"] for s in q2] == ["A", "B", "A"]


def test_adversarial_alternating_deep_chain():
    """A long alternating chain [A, B] * 100 must preserve all 200 stages."""
    compiler = TokenDietCompiler()
    a = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    b = {"id": "B", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    chain = [a, b] * 100
    q = compiler.quotient_pipeline(chain)
    assert len(q) == 200


# ==============================================================================
# 3. Non-Idempotent Duplicate Collapse Attacks
# ==============================================================================

def test_adversarial_non_idempotent_duplicates_preserved():
    """Adjacent identical operations with idempotent=False must NEVER collapse."""
    compiler = TokenDietCompiler()
    app = {"id": "apply", "input_colour": "Code", "output_colour": "Code", "idempotent": False}

    # [apply, apply] remains 2
    q1 = compiler.quotient_pipeline([app, app])
    assert len(q1) == 2

    # [apply * 6] remains 6
    q2 = compiler.quotient_pipeline([app] * 6)
    assert len(q2) == 6


def test_adversarial_mixed_idempotency_same_id():
    """Stages with same ID but mismatched idempotency must NOT collapse."""
    compiler = TokenDietCompiler()
    a_idem = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": True}
    a_non = {"id": "A", "input_colour": "Code", "output_colour": "Code", "idempotent": False}

    assert len(compiler.quotient_pipeline([a_idem, a_non])) == 2
    assert len(compiler.quotient_pipeline([a_non, a_idem])) == 2


def test_adversarial_falsy_idempotency_values():
    """Falsy idempotency indicators (0, None, missing) must be treated as non-idempotent."""
    compiler = TokenDietCompiler()
    s_zero = {"id": "op", "input_colour": "Code", "output_colour": "Code", "idempotent": 0}
    assert len(compiler.quotient_pipeline([s_zero, s_zero])) == 2

    s_none = {"id": "op", "input_colour": "Code", "output_colour": "Code", "idempotent": None}
    assert len(compiler.quotient_pipeline([s_none, s_none])) == 2

    s_missing = {"id": "op", "input_colour": "Code", "output_colour": "Code"}
    assert len(compiler.quotient_pipeline([s_missing, s_missing])) == 2


def test_adversarial_typed_op_non_idempotent():
    """TypedOp with is_idempotent=False must never collapse."""
    compiler = TokenDietCompiler()
    op = TypedOp(op_id="mutate", input_colour="Code", output_colour="Code", is_idempotent=False)
    q = compiler.quotient_pipeline([op, op, op])
    assert len(q) == 3


# ==============================================================================
# 4. Boundary and Port Mismatch Attacks
# ==============================================================================

def test_adversarial_direct_port_mismatch_fails_closed():
    """Port colour mismatch must raise ValueError containing PORT_MISMATCH."""
    compiler = TokenDietCompiler()
    s1 = {"id": "s1", "input_colour": "Code", "output_colour": "Receipt", "idempotent": True}
    s2 = {"id": "s2", "input_colour": "State", "output_colour": "Proof", "idempotent": True}
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline([s1, s2])


def test_adversarial_multi_stage_port_mismatch_terminal():
    """Port mismatch at late stage of multi-step pipeline fails closed."""
    compiler = TokenDietCompiler()
    stages = [
        {"id": "s1", "input_colour": "Code", "output_colour": "Code", "idempotent": True},
        {"id": "s2", "input_colour": "Code", "output_colour": "NormalizedWire", "idempotent": True},
        {"id": "s3", "input_colour": "NormalizedWire", "output_colour": "CheckedArtifact", "idempotent": True},
        {"id": "s4", "input_colour": "MismatchColour", "output_colour": "Answer", "idempotent": True},
    ]
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline(stages)


def test_adversarial_port_colour_case_sensitivity():
    """Port matching must be case sensitive ('Code' != 'code')."""
    compiler = TokenDietCompiler()
    s1 = {"id": "s1", "input_colour": "A", "output_colour": "Code", "idempotent": True}
    s2 = {"id": "s2", "input_colour": "code", "output_colour": "B", "idempotent": True}
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline([s1, s2])


def test_adversarial_typed_op_port_mismatch():
    """TypedOp port mismatch fails closed."""
    compiler = TokenDietCompiler()
    op1 = TypedOp(op_id="o1", input_colour="RawDraft", output_colour="NormalizedWire", is_idempotent=True)
    op2 = TypedOp(op_id="o2", input_colour="CheckedArtifact", output_colour="Answer", is_idempotent=True)
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline([op1, op2])


def test_adversarial_deep_pipeline_port_validation():
    """10,000 stages evaluate cleanly; terminal mismatch fails closed immediately."""
    compiler = TokenDietCompiler()
    deep = [{"id": f"s_{i}", "input_colour": "Code", "output_colour": "Code", "idempotent": False} for i in range(10000)]
    assert len(compiler.quotient_pipeline(deep)) == 10000

    deep_mismatch = list(deep)
    deep_mismatch[-1] = {"id": "bad", "input_colour": "NonCode", "output_colour": "Code", "idempotent": False}
    with pytest.raises(ValueError, match="PORT_MISMATCH"):
        compiler.quotient_pipeline(deep_mismatch)


def test_same_id_different_checker_identity_is_not_collapsed() -> None:
    from omega_engine.moscow.operads.application.token_diet_compiler import TokenDietCompiler
    from omega_engine.moscow.operads.domain.skill_garden.typed_op import TypedOp

    a = TypedOp("check", "X", "X", checker_id="checker_v1", is_idempotent=True)
    b = TypedOp("check", "X", "X", checker_id="checker_v2", is_idempotent=True)
    compiler = TokenDietCompiler()
    assert compiler.quotient_pipeline([a, b]) == [a, b]
    assert compiler.quotient_pipeline([a, a]) == [a]
    assert compiler.quotient_pipeline([{"id": "s", "idempotent": True, "checker_id": "1"},
                                       {"id": "s", "idempotent": True, "checker_id": "2"}]) == [
        {"id": "s", "idempotent": True, "checker_id": "1"},
        {"id": "s", "idempotent": True, "checker_id": "2"},
    ]

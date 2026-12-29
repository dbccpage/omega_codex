"""Search properties use a graph oracle; separate execution tests exercise Rust."""

from dataclasses import replace
from pathlib import Path
import pytest
from omega_engine.moscow.operads.tests.result_policy_harness import plan_workflow
from omega_engine.moscow.operads.application.woland_candidate_plan import PlanRefusal
from omega_engine.moscow.operads.contracts.claim_hygiene_v1 import EFFECTS
from omega_engine.moscow.operads.domain.value_objects.content_digest import ContentDigest
from omega_engine.moscow.operads.domain.value_objects.identifier import OperationId
from omega_engine.moscow.operads.domain.value_objects.lifecycle_facets import (
    AdmissionFacet,
    ExecutorBindingFacet,
)
from omega_engine.moscow.operads.domain.value_objects.planning import PlanSearchRequestV1
from omega_engine.moscow.operads.infrastructure.claim_hygiene_family import load_claim_hygiene_family
from omega_engine.moscow.operads.tests.unit.test_typed_workflow_compiler import _graph

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file())


@pytest.fixture
def family():
    return load_claim_hygiene_family(ROOT, executor_digest=ContentDigest.sha256("a" * 64))


def request(family, **changes):
    ops = [d.operations[0] for d in family.documents]
    return replace(
        PlanSearchRequestV1(
            (ops[0].inputs[0], ops[1].inputs[0]),
            ops[-1].output,
            frozenset(str(op.operation_id) for op in ops),
            EFFECTS,
            max_nodes=5,
        ),
        **changes,
    )


def plan(family, **changes):
    return plan_workflow(request(family, **changes), family.documents, validate_graph=_graph)


def test_discovers_five_nodes_and_compiles_only_used_sources(family):
    result = plan(family)
    assert result.status == "FOUND" and result.enumeration_complete
    (candidate,) = result.candidates
    assert candidate.compiled.plan.operation_count == 5
    assert len(candidate.compiled.plan.source_digests) == 5
    assert candidate.compiled.plan.admission == "Unadmitted"
    assert len(candidate.workflow.inputs) == 2


@pytest.mark.parametrize("changes", [{"max_nodes": 4}, {"max_depth": 3}])
def test_bounded_absence_is_complete(family, changes):
    result = plan(family, **changes)
    assert result.status == "NO_PLAN_WITHIN_BOUNDS" and result.enumeration_complete


def test_search_exhaustion_is_distinct_and_keeps_partial_candidate(family):
    result = plan(family, max_nodes=32)
    assert result.status == "SEARCH_BUDGET_EXHAUSTED" and not result.enumeration_complete
    assert result.expanded_states == 10000 and result.candidates
    tiny = plan(family, max_expanded_states=1)
    assert tiny.status == "SEARCH_BUDGET_EXHAUSTED" and not tiny.candidates


def test_no_permutation_dropping_or_implicit_copy(family):
    boundary = request(family).inputs
    doc = family.documents[-1]
    op = replace(doc.operations[0], inputs=boundary)
    doc = replace(doc, operations=(op,))
    req = PlanSearchRequestV1(
        boundary, op.output, frozenset({str(op.operation_id)}), EFFECTS, max_nodes=1
    )
    for inputs in (boundary[::-1], boundary[:1], boundary + boundary[:1]):
        assert not plan_workflow(
            replace(req, inputs=inputs), (doc,), validate_graph=_graph
        ).candidates


@pytest.mark.parametrize(
    "field,value",
    [
        ("schema_ref", None),
        ("schema_digest", ContentDigest.sha256("f" * 64)),
        ("validator_ref", "incompatible"),
        ("validator_digest", ContentDigest.sha256("f" * 64)),
    ],
)
def test_same_colour_different_contract_never_matches(family, field, value):
    from omega_engine.moscow.operads.domain.value_objects.identifier import SchemaRef

    boundary = request(family).inputs
    changed = replace(
        boundary[0], **{field: SchemaRef("schema:other:v1") if value is None else value}
    )
    assert not plan(family, inputs=(changed, boundary[1])).candidates


def test_repeated_types_keep_both_occurrences(family):
    doc = family.documents[2]
    op = doc.operations[0]
    req = PlanSearchRequestV1(
        op.inputs, op.output, frozenset({str(op.operation_id)}), EFFECTS, max_nodes=1
    )
    result = plan_workflow(req, (doc,), validate_graph=_graph)
    assert [p.slot for p in result.candidates[0].workflow.inputs] == [0, 1]
    assert not plan_workflow(
        replace(req, inputs=op.inputs[:1]), (doc,), validate_graph=_graph
    ).candidates


def test_nullary_and_recursive_generators_terminate_and_rank(family):
    base, loop = family.documents[:2]
    target = base.operations[0].output
    base = replace(base, operations=(replace(base.operations[0], inputs=()),))
    loop = replace(loop, operations=(replace(loop.operations[0], inputs=(target,), output=target),))
    req = PlanSearchRequestV1(
        (),
        target,
        frozenset(str(d.operations[0].operation_id) for d in (base, loop)),
        EFFECTS,
        max_nodes=4,
        max_depth=4,
    )
    result = plan_workflow(req, (base, loop), validate_graph=_graph)
    assert result.enumeration_complete
    assert [c.compiled.plan.operation_count for c in result.candidates] == [1, 2, 3]
    reverse = plan_workflow(req, (loop, base), validate_graph=_graph)
    assert [c.syntax_digest for c in reverse.candidates] == [
        c.syntax_digest for c in result.candidates
    ]


def test_instruction_bytes_then_digest_rank_ties(family):
    docs = []
    port = family.documents[0].operations[0].inputs[0]
    output = family.documents[0].operations[0].output
    for i, doc in enumerate(family.documents[:3]):
        body = "long body" if i == 0 else "short"
        docs.append(
            replace(
                doc,
                operands=(replace(doc.operands[0], instruction_body=body),),
                operations=(replace(doc.operations[0], inputs=(port,), output=output),),
            )
        )
    req = PlanSearchRequestV1(
        (port,),
        output,
        frozenset(str(d.operations[0].operation_id) for d in docs),
        EFFECTS,
        max_nodes=1,
    )
    result = plan_workflow(req, tuple(docs), validate_graph=_graph)
    keys = [(c.compiled.plan.instruction_bytes, c.syntax_digest) for c in result.candidates]
    assert keys == sorted(keys) and len(keys) == 3


@pytest.mark.parametrize(
    "change,code",
    [
        ("retired", "OPERATION_RETIRED"),
        ("unbound", "OPERATION_UNBOUND"),
        ("effects", "EFFECT_NOT_LICENSED"),
        ("tools", "TOOL_NOT_LICENSED"),
    ],
)
def test_restricted_operations_are_excluded_before_native(family, change, code):
    doc = family.documents[0]
    op = doc.operations[0]
    if change == "retired":
        op = replace(op, lifecycle=replace(op.lifecycle, admission=AdmissionFacet.RETIRED))
    if change == "unbound":
        op = replace(
            op, lifecycle=replace(op.lifecycle, executor_binding=ExecutorBindingFacet.UNBOUND)
        )
    if change == "tools":
        op = replace(op, tool_refs=("network",))
    if change == "effects":
        op = replace(op, effects=("write",))
    doc = replace(doc, operations=(op,))
    req = PlanSearchRequestV1(
        op.inputs, op.output, frozenset({str(op.operation_id)}), EFFECTS, max_nodes=1
    )
    result = plan_workflow(req, (doc,), validate_graph=lambda _: pytest.fail("must not compile"))
    assert not result.candidates and result.excluded_operations[0][1] == code


def test_bad_catalog_refuses(family):
    with pytest.raises(PlanRefusal, match="SOURCE_SHAPE_INVALID"):
        plan_workflow(request(family), ({},), validate_graph=_graph)


def test_syntax_stable_across_execution_profiles(family):
    other = load_claim_hygiene_family(ROOT, executor_digest=ContentDigest.sha256("b" * 64))
    a, b = plan(family).candidates[0], plan(other).candidates[0]
    assert a.syntax_digest == b.syntax_digest
    assert a.compiled.workflow_digest != b.compiled.workflow_digest
    assert a.compiled.plan.plan_digest != b.compiled.plan.plan_digest


def test_plan_search_request_rop_error_contracts(family):
    from omega_engine.moscow.operads.domain.errors.domain_errors import DomainInvariantError
    req = request(family)

    # Valid creation via ROP constructor
    ok_res = PlanSearchRequestV1.create(
        inputs=req.inputs,
        output=req.output,
        allowed_operation_ids=req.allowed_operation_ids,
        allowed_effects=req.allowed_effects,
        max_nodes=req.max_nodes,
    )
    assert ok_res.is_ok
    assert ok_res.unwrap() == req

    # Invalid inputs yields typed Err(DomainInvariantError) with code and locus
    err_res = PlanSearchRequestV1.create(
        inputs="not_a_tuple",  # type: ignore
        output=req.output,
        allowed_operation_ids=req.allowed_operation_ids,
    )
    assert err_res.is_err
    error = err_res.unwrap_err()
    assert isinstance(error, DomainInvariantError)
    assert error.code == "PLAN_INPUT_INVALID"
    assert error.locus == "PlanSearchRequestV1.inputs"

    # Direct constructor raises DomainInvariantError (which is also ValueError)
    with pytest.raises(DomainInvariantError) as exc_info:
        PlanSearchRequestV1(
            inputs="not_a_tuple",  # type: ignore
            output=req.output,
            allowed_operation_ids=req.allowed_operation_ids,
        )
    assert exc_info.value.code == "PLAN_INPUT_INVALID"
    assert isinstance(exc_info.value, ValueError)


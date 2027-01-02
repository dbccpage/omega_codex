from __future__ import annotations

import hashlib
import json
from dataclasses import replace

import pytest

from omega_engine_woland.profile import (
    InertMinedProposalV1,
    PredictionReceiptV1,
    WolandSealPacketV1,
    WolandSeatBindingV1,
    WolandSeatResultV1,
    adjudicate_woland_scene,
    build_woland_engineering_profile_v1,
    calibrate_prediction,
    evaluate_woland_anti_skill_gate,
    render_woland_seal_packet,
    verify_rendered_woland_seal,
    woland_scene_graph_v1,
    woland_seat_requirements_v1,
)
from omega_engine_woland.domain.stage_contracts import (
    AgentResultV1,
    ProgressMeasureV1,
    StopConditionV1,
    WorkPacketV1,
)
from omega_engine_woland.runtime import (
    stage_scheduler as DeterministicSchedulerV1,
    validate_profile_composition as validate_swarm_composition,
)
from omega_engine.moscow.operads.domain.anti_skills.anti_skill_v2 import (
    AntiSkillSubjectV1,
)


def _digest(value: str) -> str:
    return "sha256:" + hashlib.sha256(value.encode("utf-8")).hexdigest()


def _bindings() -> tuple[WolandSeatBindingV1, ...]:
    return tuple(
        WolandSeatBindingV1(
            seat_id=requirement.seat_id,
            agent_id=f"agent-{requirement.seat_id}",
            agent_license_id=_digest(f"license:{requirement.seat_id}"),
            capability_slice_ref=_digest(f"slice:{requirement.seat_id}"),
            operad_signature_ref=_digest("operad-signature"),
            licensed_operation_ids=requirement.required_operations,
            licensed_colours=requirement.required_colours,
        )
        for requirement in woland_seat_requirements_v1()
    )


def _assembly():
    return build_woland_engineering_profile_v1(
        catalog_id=_digest("catalog"),
        seat_bindings=_bindings(),
    )


def _scene_results(
    assembly,
    scene_id: str,
    work_packet_id: str,
    *,
    status: str = "PASS",
    residual_codes: tuple[str, ...] = (),
) -> tuple[WolandSeatResultV1, ...]:
    assignments = tuple(
        item for item in assembly.plan.assignments if item.scene_id == scene_id
    )
    requirements = {
        item.seat_id: item for item in assembly.definition.seat_requirements
    }
    return tuple(
        WolandSeatResultV1(
            assignment.seat_id,
            AgentResultV1(
                agent_id=assignment.agent_id,
                trust_domain=requirements[assignment.seat_id].trust_domain,
                scene_id=scene_id,
                work_packet_id=work_packet_id,
                status=status if index == 0 else "PASS",
                residual_codes=residual_codes if index == 0 else (),
            ),
        )
        for index, assignment in enumerate(assignments)
    )


def test_woland_graph_is_the_declared_nonlinear_factory() -> None:
    graph = woland_scene_graph_v1()
    assert graph.entry_scene_id == "patriarchs-ponds"
    assert {scene.scene_id for scene in graph.scenes} == {
        "patriarchs-ponds",
        "massolit",
        "techne-workshop",
        "variety-theatre",
        "stravinsky-clinic",
        "satans-ball",
        "woland-gate",
        "seal-and-mine",
    }
    assert {
        (edge.source_scene_id, edge.target_scene_id) for edge in graph.transitions
    } == {
        ("patriarchs-ponds", "massolit"),
        ("massolit", "techne-workshop"),
        ("techne-workshop", "variety-theatre"),
        ("variety-theatre", "stravinsky-clinic"),
        ("stravinsky-clinic", "massolit"),
        ("stravinsky-clinic", "techne-workshop"),
        ("variety-theatre", "satans-ball"),
        ("satans-ball", "variety-theatre"),
        ("satans-ball", "techne-workshop"),
        ("satans-ball", "woland-gate"),
        ("woland-gate", "stravinsky-clinic"),
        ("woland-gate", "seal-and-mine"),
    }


def test_profile_requires_exact_per_seat_operation_colour_and_independence() -> None:
    assembly = _assembly()
    assert validate_swarm_composition(
        assembly.definition, assembly.profile, assembly.graph, assembly.plan
    ).is_ok
    assert assembly.definition.max_parallelism == 1
    assert not assembly.plan.path2_evidence_ids
    assert len(assembly.seat_bindings) == len(woland_seat_requirements_v1())

    with pytest.raises(ValueError, match="binding mismatch"):
        build_woland_engineering_profile_v1(
            catalog_id=_digest("catalog"),
            seat_bindings=_bindings()[:-1],
        )

    bindings = list(_bindings())
    begemot = next(item for item in bindings if item.seat_id == "begemot")
    koroviev_index = next(
        index for index, item in enumerate(bindings) if item.seat_id == "koroviev"
    )
    bindings[koroviev_index] = replace(
        bindings[koroviev_index], agent_id=begemot.agent_id
    )
    with pytest.raises(ValueError, match="independent Woland seats"):
        build_woland_engineering_profile_v1(
            catalog_id=_digest("catalog"),
            seat_bindings=tuple(bindings),
        )

    bindings = list(_bindings())
    bindings[0] = replace(bindings[0], licensed_colours=("Audit",))
    with pytest.raises(ValueError, match="complete colour boundary"):
        build_woland_engineering_profile_v1(
            catalog_id=_digest("catalog"),
            seat_bindings=tuple(bindings),
        )


def test_scene_adjudication_refuses_skipped_seats_and_preserves_inspector_veto() -> (
    None
):
    assembly = _assembly()
    work_packet_id = _digest("work")
    workshop = _scene_results(assembly, "techne-workshop", work_packet_id)
    with pytest.raises(ValueError, match="every required seat"):
        adjudicate_woland_scene(
            assembly=assembly,
            scene_id="techne-workshop",
            work_packet_id=work_packet_id,
            seat_results=workshop[:-1],
        )

    vetoed = tuple(
        replace(
            item,
            result=replace(item.result, status="REFUSE", result_id=""),
        )
        if item.seat_id == "soviet-inspector"
        else item
        for item in workshop
    )
    result = adjudicate_woland_scene(
        assembly=assembly,
        scene_id="techne-workshop",
        work_packet_id=work_packet_id,
        seat_results=vetoed,
    )
    assert result.status == "REFUSE"
    assert len(result.causal_parent_ids) == len(workshop)


def test_permitted_scene_cycle_terminates_at_the_visit_budget() -> None:
    assembly = _assembly()
    scheduler = DeterministicSchedulerV1(
        assembly.definition,
        assembly.profile,
        assembly.graph,
        assembly.plan,
        StopConditionV1(40, 20, 40),
    )
    packet = WorkPacketV1(
        task_key="cycle-fixture",
        scene_id="patriarchs-ponds",
        objective="Exercise the quarantine and reframe cycle.",
        input_artifact_refs=(_digest("input"),),
        acceptance_criteria=("The cycle terminates without an unbounded retry.",),
        budget_units=40,
        evaluator_epoch_id=_digest("epoch"),
    )
    state = scheduler.start("cycle-run", packet)
    routes = {
        "patriarchs-ponds": ("PROPOSED", ()),
        "massolit": ("PROPOSED", ()),
        "techne-workshop": ("PROPOSED", ()),
        "variety-theatre": ("FINDING", ("QUARANTINE",)),
        "stravinsky-clinic": ("PROPOSED", ("REFRAME",)),
    }
    while state.terminal_status == "RUNNING":
        status, residual = routes[state.current_scene_id]
        panel = _scene_results(
            assembly,
            state.current_scene_id,
            packet.packet_id,
            status=status,
            residual_codes=residual,
        )
        result = adjudicate_woland_scene(
            assembly=assembly,
            scene_id=state.current_scene_id,
            work_packet_id=packet.packet_id,
            seat_results=panel,
        )
        adv_res = scheduler.advance(
            state,
            result,
            ProgressMeasureV1(refined_residual=1),
        )
        assert adv_res.is_ok
        state = adv_res.unwrap()
    assert state.terminal_status == "HOLD"
    assert state.scene_steps < 40


def test_prediction_calibration_and_unadmitted_antiskill_gate_are_inert() -> None:
    prediction = PredictionReceiptV1(
        work_packet_id=_digest("work"),
        producer_agent_id="begemot",
        prediction_key="candidate-a",
        expected_gate_results=("UNIT_PASS", "MUTATION_PASS"),
        expected_defect_classes=("TYPE_DRIFT",),
        resource_min_units=2,
        resource_max_units=8,
        bounded_confidence_bps=7_500,
        nonclaims=("The prediction is not evidence or truth.",),
    )
    calibration = calibrate_prediction(
        prediction,
        observed_gate_results=("UNIT_PASS", "MUTATION_FAIL"),
        observed_defect_classes=("MUTATION_SURVIVOR",),
        actual_resource_units=6,
        observed_success=False,
    )
    assert calibration.absolute_error_bps == 7_500
    assert calibration.use_scope == "STRATEGY_TIE_BREAK_ONLY"
    with pytest.raises(ValueError, match="independently derived"):
        replace(calibration, absolute_error_bps=0)

    subject = AntiSkillSubjectV1(
        claim_scope=("candidate_patch",),
        evidence_scope=("candidate_patch",),
        producer_identity="begemot",
        verifier_identity="koroviev",
        claim_mode="PROPOSAL",
        requested_effect="HOLD",
        nonclaims=("No registry mutation is requested.",),
    )
    for stage in ("PRE_DISPATCH", "POST_PRODUCTION", "PRE_SELECTION", "PRE_SEAL"):
        receipt = evaluate_woland_anti_skill_gate(
            stage=stage,
            subject=subject,
            runtime=None,
        )
        assert receipt.disposition == "HOLD"
        assert not receipt.hit_ids


def test_seal_and_mine_is_deterministic_dual_stream_and_inert() -> None:
    mined = InertMinedProposalV1(
        lane="SKILL_OOUTWIRE",
        subject_ref=_digest("candidate"),
        evidence_refs=(_digest("evidence"),),
        statement="Propose a typed mutation-test operation.",
    )
    packet = WolandSealPacketV1(
        run_receipt_id=_digest("run"),
        selection_proposal_id=_digest("selection"),
        artifact_refs=(_digest("patch"), _digest("tests")),
        finding_refs=(_digest("finding"),),
        valuation_receipt_ids=(_digest("valuation"),),
        prediction_receipt_ids=(_digest("prediction"),),
        calibration_receipt_ids=(_digest("calibration"),),
        anti_skill_gate_receipt_ids=(_digest("gate"),),
        mined_proposals=(mined,),
        draft_pr_text="Draft only. Human review and publication remain external.",
        nonclaims=("No push, PR opening, merge, publication, or registry write.",),
    )
    first = render_woland_seal_packet(packet)
    second = render_woland_seal_packet(packet)
    assert first == second
    assert "hidden chain-of-thought" in first.uns_text
    lines = first.jsonl_bytes.splitlines()
    assert [json.loads(line)["record_type"] for line in lines] == [
        "WOLAND_SEAL_PACKET",
        "INERT_MINED_PROPOSAL",
    ]
    assert json.loads(lines[1])["payload"]["status"] == "PROPOSED"
    replayed = verify_rendered_woland_seal(
        packet=packet,
        uns_bytes=first.uns_text.encode("utf-8"),
        jsonl_bytes=first.jsonl_bytes,
    )
    assert replayed.is_ok
    duplicate_key = first.jsonl_bytes.replace(
        b'{"authority_effect"',
        b'{"sequence":0,"authority_effect"',
        1,
    )
    assert verify_rendered_woland_seal(
        packet=packet,
        uns_bytes=first.uns_text.encode("utf-8"),
        jsonl_bytes=duplicate_key,
    ).is_err

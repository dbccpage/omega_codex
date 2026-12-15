"""The real composition subject must bind its native outcome to one task."""
from dataclasses import replace

import pytest

from omega_engine_woland.domain.models import WolandBoutOutcomeV1, WolandBoutRequestV1
from omega_engine_woland.use_cases.anti_skill_predispatch import bout_dispatch_subject
from omega_engine_woland.use_cases.base_swarm.woland_swarm import bout_claim_subject


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def _outcome(task):
    return WolandBoutOutcomeV1(
        receipt_id="sha256:" + "a" * 64,
        selected_candidate_id="",
        disposition="PROPOSE",
        consecration_state="UNCONSECRATED",
        terminal_verdict="OPEN_RESIDUAL",
        task_key=task,
        status="REFUSED",
        authorization_blockers=("finite control",),
    )


def test_other_task_outcome_cannot_be_sealed():
    request = WolandBoutRequestV1("Finite task binding control", "task_b", fixture_mode=False)
    with pytest.raises(ValueError, match="task"):
        bout_claim_subject("woland.research", _outcome("task_a"), request)


def test_dispatch_and_seal_carry_exact_task_tag():
    request = WolandBoutRequestV1("Finite task binding control", "task_b", fixture_mode=False)
    for subject in (
        bout_dispatch_subject("woland.research", request),
        bout_claim_subject("woland.research", _outcome("task_b"), request),
    ):
        assert tuple(value for value in subject.evidence_scope if value.startswith("task:")) == (
            "task:task_b",
        )


def test_task_binding_positive_and_changed_request_control():
    request = WolandBoutRequestV1("Finite task binding control", "task_b", fixture_mode=False)
    subject = bout_claim_subject("woland.research", _outcome("task_b"), request)
    other = bout_claim_subject(
        "woland.research", _outcome("task_b"), replace(request, objective="Different objective")
    )
    assert subject.subject_id != other.subject_id


def test_foreign_task_is_refused_before_estate_writes(tmp_path):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain.estate_ports import AntiSkillDecisionV1
    from omega_engine_woland.runtime import build_woland_swarm
    from omega_engine_woland.use_cases.base_swarm.specializations import (
        RESEARCH_PROFILE_V01,
    )
    from omega_engine_woland.use_cases.base_swarm.woland_swarm import (
        OmegaEngineWolandSwarm,
    )

    class Gate:
        def evaluate(self, stage, subject):
            return Ok(
                AntiSkillDecisionV1(
                    stage=stage,
                    subject_id=subject["subject_id"],
                    disposition="CLEAR",
                    registry_id="sha256:" + "1" * 64,
                    hit_ids=(),
                    receipt_id="sha256:" + "2" * 64,
                    activation_profile_digest="sha256:" + "3" * 64,
                )
            )

    class OtherTaskBout:
        def execute_bout(self, request):
            return Ok(_outcome("task_a"))

    class NoWrites:
        def __getattr__(self, name):
            raise AssertionError(f"foreign outcome reached {name}")

    built = build_woland_swarm(
        OmegaEngineWolandSwarm, repo_root=tmp_path, specialization=RESEARCH_PROFILE_V01
    )
    built.spine = replace(
        built.spine,
        bout=OtherTaskBout(),
        anti_skill=Gate(),
        immune=NoWrites(),
        sgt=NoWrites(),
        genealogy=NoWrites(),
    )
    # Supply the existing admission prerequisite so this reaches the intended
    # task-binding boundary. OtherTaskBout never dispatches a paid model.
    result = built.run_bout("objective", "task_b", fixture_mode=False,
        carrier_context={"live_execution": {"max_cost_microusd": 1}})
    assert result.is_err
    assert result.unwrap_err().code == "BOUT_OUTCOME_TASK_MISMATCH"


def test_composition_accepts_one_shared_explicit_gate(tmp_path):
    from omega_engine_woland.infrastructure.estates.oewas_anti_skill import (
        OeopAntiSkillAdapter,
    )
    from omega_engine_woland.runtime import build_woland_spine

    gate = OeopAntiSkillAdapter()
    spine = build_woland_spine(tmp_path, anti_skill_gate=gate)
    assert spine.anti_skill is gate
    assert spine.bout.service.anti_skill_gate is gate
    with pytest.raises(ValueError, match="one"):
        build_woland_spine(tmp_path, anti_skill_gate=gate, anti_skill_runtime=object())



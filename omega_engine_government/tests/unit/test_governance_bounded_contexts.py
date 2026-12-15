"""Unit tests for all 8 omega_engine_governance Bounded Contexts.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_governance.domain.change_control import (
    ChangeStatus,
    MutationAction,
    MutationItemV1,
    MutationManifestV1,
    PromotionFirewall,
)
from omega_engine_governance.use_cases.change_control import submit_change_proposal
from omega_engine_governance.domain.policy_compliance import (
    CompensatingControl,
)
from omega_engine_governance.use_cases.policy_compliance import create_deviation_record
from omega_engine_governance.domain.evidence_custody import (
    EvidenceStatus,
    ObservationRecord,
)
from omega_engine_governance.use_cases.evidence_custody import create_evidence_binding
from omega_engine_governance.domain.council_deliberation import (
    ResolutionDecree,
    SessionStatus,
)
from omega_engine_governance.use_cases.council_deliberation import convene_council_session
from omega_engine_governance.domain.task_orchestration import (
    TaskPriority,
    TaskStatus,
    WorkNode,
)
from omega_engine_governance.use_cases.task_orchestration import create_empty_task_dag
from omega_engine_governance.domain.agent_identity import (
    CapabilityToken,
    IdentityStatus,
)
from omega_engine_governance.use_cases.agent_identity import register_agent_identity
from omega_engine_governance.domain.shared_kernel.value_objects import (
    Digest,
    DigestKind,
    DomainInvariantError,
    UtcTimestamp,
)


def test_change_control_proposal_lifecycle_and_firewall() -> None:
    res = submit_change_proposal("CHG-001", "Update CI gate")
    assert res.is_ok()
    proposal = res.unwrap()
    assert proposal.status == ChangeStatus.PROPOSED

    manifest = MutationManifestV1((
        MutationItemV1(
            path="src/gate.py",
            action=MutationAction.CREATE,
            new_blob_oid="a" * 40,
            content_sha256="b" * 64,
        ),
    ))
    carrier_oid = Digest("c" * 64, DigestKind.SHA256)

    proposal.stage(carrier_oid, manifest)
    assert proposal.status == ChangeStatus.STAGED
    assert len(proposal.uncommitted_events()) == 1

    firewall = PromotionFirewall()
    assert firewall.verify_promotion_eligibility(proposal, reviewer_id="reviewer-1", author_id="author-1")

    with pytest.raises(DomainInvariantError):
        firewall.verify_promotion_eligibility(proposal, reviewer_id="author-1", author_id="author-1")

    from omega_engine_governance.domain.change_control.promotion_firewall import HumanPromotionConsent

    with pytest.raises(DomainInvariantError):
        proposal.promote(HumanPromotionConsent(
            reviewer_id="author-1",
            author_id="author-1",
            carrier_sha256=carrier_oid.value,
            manifest_sha256=manifest.manifest_sha256,
        ))
    with pytest.raises(DomainInvariantError):
        proposal.promote(HumanPromotionConsent(
            reviewer_id="reviewer-1",
            author_id="author-1",
            carrier_sha256="d" * 64,
            manifest_sha256=manifest.manifest_sha256,
        ))
    assert proposal.status == ChangeStatus.STAGED

    proposal.promote(HumanPromotionConsent(
        reviewer_id="reviewer-1",
        author_id="author-1",
        carrier_sha256=carrier_oid.value,
        manifest_sha256=manifest.manifest_sha256,
    ))
    assert proposal.status == ChangeStatus.PROMOTED
    assert len(proposal.uncommitted_events()) == 2


def test_policy_compliance_deviation_lifecycle() -> None:
    control = CompensatingControl("CTRL-01", "Manual verification of patch.")
    res = create_deviation_record(
        deviation_id="DEV-001",
        rule_id="RULE-01",
        justification="Emergency security hotfix.",
        adopter="human-operator",
        expires_at=UtcTimestamp.from_iso("2026-09-01T00:00:00Z"),
        controls=(control,),
    )
    assert res.is_ok()
    dev = res.unwrap()
    assert dev.validate_currency(UtcTimestamp.from_iso("2026-08-15T00:00:00Z"))

    with pytest.raises(DomainInvariantError):
        dev.validate_currency(UtcTimestamp.from_iso("2026-09-02T00:00:00Z"))


def test_evidence_custody_binding_lifecycle() -> None:
    res = create_evidence_binding("BIND-01", "PR-123")
    assert res.is_ok()
    binding = res.unwrap()
    obs = ObservationRecord(
        locator="https://ci.example/run/456",
        digest=Digest("e" * 64, DigestKind.SHA256),
        recorded_at=UtcTimestamp.now(),
    )
    binding.attach_observation(obs)
    assert len(binding.observations) == 1
    binding.verify()
    assert binding.status == EvidenceStatus.VERIFIED


def test_council_deliberation_voting_and_veto() -> None:
    res = convene_council_session("SESS-01", "L3_logos_techne", "Sprint Architecture")
    assert res.is_ok()
    session = res.unwrap()
    assert session.status == SessionStatus.CONVENED

    session.cast_vote("member-1", True)
    assert session.status == SessionStatus.DELIBERATING

    session.apply_blackrod_veto("Uncontracted interface breach detected.")
    assert session.status == SessionStatus.VETOED

    with pytest.raises(DomainInvariantError):
        decree = ResolutionDecree("L3_logos_techne", "Approved.", Digest("f" * 64, DigestKind.SHA256))
        session.ratify_resolution(decree)


def test_task_orchestration_dag_transitions() -> None:
    res = create_empty_task_dag("DAG-001")
    assert res.is_ok()
    dag = res.unwrap()
    node1 = WorkNode("NODE-1", "BUILD", TaskPriority.HIGH)
    node2 = WorkNode("NODE-2", "TEST", TaskPriority.HIGH)

    dag.add_node(node1)
    dag.add_node(node2)
    dag.add_dependency("NODE-1", "NODE-2")

    dag.transition_node("NODE-1", TaskStatus.COMPLETED)
    assert dag.nodes["NODE-1"].status == TaskStatus.COMPLETED


def test_agent_identity_and_capability_ceiling() -> None:
    res = register_agent_identity("AGT-001", "AuditAgent", Digest("1" * 64, DigestKind.SHA256))
    assert res.is_ok()
    agent = res.unwrap()
    assert agent.status == IdentityStatus.ACTIVE

    token = CapabilityToken("TOK-01", "READ_CODE", UtcTimestamp.from_iso("2026-09-01T00:00:00Z"))
    agent.grant_capability(token)
    assert len(agent.capabilities) == 1

    with pytest.raises(DomainInvariantError):
        CapabilityToken("TOK-02", "MINT_AUTHORITY", UtcTimestamp.now(), authority_effect="Full")

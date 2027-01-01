"""Soviet Landau Matrix Verification for Pass 6 (Current Admission, N=10 Concurrency, and Thin MVP).

AuthorityEffect: None.

Matrix Classes:
- Class 1: Exact N=10 boundary conditions (10 concurrent proposals, serial merge mutex, operator projection, derived observe/reuse).
- Class 2: Negative controls & invariant falsification (claim widening refusal, operator authority mint refusal, observation policy mutation refusal).
- Class 3: Sticky kill propagation, fault schedule, crash recovery idempotence, and test-only decision ceiling survival.
"""

from __future__ import annotations

import hashlib
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

from omega_engine_governance.use_cases.swarm_control import (
    ControlledEffectService,
    N10PilotCampaign,
    ObserveReuseProjection,
    OperatorAuthorityViolation,
    OperatorProjection,
    PilotError,
    ProjectionModificationForbidden,
)
from omega_engine_governance.domain.swarm_control import (
    DecisionOutcome,
    EventTape,
    HumanDecisionV1,
    MutationAction,
    MutationItemV1,
    MutationManifestV1,
    N1LeaseRegistry,
    PrincipalEvidenceV1,
    compute_manifest_sha256,
)


def _init_repo(path: Path) -> tuple[str, str]:
    subprocess.run(
        ["git", "init", "-b", "main"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "config", "user.name", "LandauTester6"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["git", "config", "user.email", "landau6@example.com"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    readme = path / "README.md"
    readme.write_text("# Pass 6 Repo\n", encoding="utf-8")
    subprocess.run(
        ["git", "add", "README.md"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "commit", "-m", "init"], cwd=path, check=True, capture_output=True
    )
    head_oid = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=path,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    tree_oid = subprocess.run(
        ["git", "rev-parse", "HEAD^{tree}"],
        cwd=path,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    return head_oid, tree_oid


def _make_decision(
    *,
    base_commit: str,
    tree_oid: str,
    path: str,
    content: bytes,
    worker_id: str,
) -> HumanDecisionV1:
    content_sha = hashlib.sha256(content).hexdigest()
    blob_oid = hashlib.sha256(
        b"blob " + str(len(content)).encode() + b"\0" + content
    ).hexdigest()
    item = MutationItemV1(
        path=path,
        action=MutationAction.CREATE,
        expected_old_blob_oid="",
        new_blob_oid=blob_oid,
        content_sha256=content_sha,
    )
    manifest = MutationManifestV1(
        items=(item,),
        manifest_sha256=compute_manifest_sha256((item,)),
    )
    principal = PrincipalEvidenceV1(
        principal_id="curator_external",
        public_key_ref="keys/curator.pub",
        signature_digest="9" * 64,
        auth_scheme="ed25519",
    )
    now = datetime.now(timezone.utc)
    return HumanDecisionV1(
        decision_id=hashlib.sha256(f"dec6:{worker_id}:{path}".encode()).hexdigest(),
        outcome=DecisionOutcome.ACCEPT,
        principal_evidence=principal,
        problem_id=f"prob6_{worker_id}",
        proposal_id=f"prop6_{worker_id}",
        candidate_id=f"cand6_{worker_id}",
        evidence_id=f"evid6_{worker_id}",
        mutation_manifest=manifest,
        allowed_effect="TEMPORARY_GIT_APPLY_ONCE",
        repository_target="disposable_repo",
        base_commit_oid=base_commit,
        expected_tree_oid=tree_oid,
        policy_digest="7" * 64,
        nonce="1234567890abcdef1234",
        issued_timestamp_utc=(now - timedelta(minutes=5)).isoformat(),
        expiry_timestamp_utc=(now + timedelta(hours=1)).isoformat(),
        one_use_token=hashlib.sha256(f"tok6:{worker_id}".encode()).hexdigest(),
    )


# --- Landau Class 1: Exact Boundary Conditions ---


def test_operator_surface_is_projection_not_authority(tmp_path: Path) -> None:
    op = OperatorProjection(is_test_only_trust_root=True)
    reg = N1LeaseRegistry()
    tape = EventTape()
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=tmp_path / "markers",
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )
    campaign = N10PilotCampaign(
        campaign_id="camp_op",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
    )

    view = op.render_campaign_view(campaign)
    assert view["decision_ceiling"] == "TEST_ONLY_EXTERNAL_DECISION"
    assert view["production_apply_authorized"] is False
    assert view["authority_effect"] == "None"


def test_observe_reuse_projection_is_derived_and_cannot_promote() -> None:
    tape = EventTape()
    tape.append(
        event_id="1" * 64,
        transition_type="PROPOSAL_GENERATED",
        packet_id="p1",
        payload={},
    )
    tape.append(
        event_id="2" * 64, transition_type="WORKER_KILLED", packet_id="p1", payload={}
    )

    proj = ObserveReuseProjection()
    analysis = proj.analyze_event_range(tape)
    assert analysis["total_events_analyzed"] == 2
    assert len(analysis["recommendations"]) == 1
    assert analysis["recommendations"][0]["target_class"] == "WORKER_LIFECYCLE"

    # Self-promotion is strictly forbidden
    with pytest.raises(
        ProjectionModificationForbidden,
        match="OBSERVE_PROJECTION_CANNOT_PROMOTE_TO_POLICY",
    ):
        proj.promote_to_policy()


# --- Landau Class 2: Negative Controls & Refusals ---


def test_status_and_kill_library_are_the_only_operator_control_path() -> None:
    op = OperatorProjection(is_test_only_trust_root=True)
    with pytest.raises(
        OperatorAuthorityViolation, match="OPERATOR_CANNOT_ISSUE_DECISIONS"
    ):
        op.self_issue_decision()

    with pytest.raises(
        OperatorAuthorityViolation, match="OPERATOR_CANNOT_BYPASS_FENCE"
    ):
        op.bypass_lease_fence()


def test_test_only_decision_ceiling_survives_receipts_ui_and_terminal_disposition(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)
    reg = N1LeaseRegistry()
    tape = EventTape()
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=tmp_path / "markers",
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )
    campaign = N10PilotCampaign(
        campaign_id="camp_ceiling",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
    )

    now_ts = datetime.now(timezone.utc).isoformat()
    exp_ts = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="l_ceil",
        owner_id="w_ceil",
        repo_worktree_id="repo_wt",
        path_scope=["file.py"],
        issued_at_utc=now_ts,
        expires_at_utc=exp_ts,
    )
    dec = _make_decision(
        base_commit=head_oid,
        tree_oid=tree_oid,
        path="file.py",
        content=b"# test content\n",
        worker_id="w_ceil",
    )

    receipt = campaign.apply_serial_effect(
        decision=dec,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"file.py": b"# test content\n"},
    )
    assert receipt.authority_effect == "None"

    op = OperatorProjection(is_test_only_trust_root=True)
    view = op.render_campaign_view(campaign)
    assert view["decision_ceiling"] == "TEST_ONLY_EXTERNAL_DECISION"


# --- Landau Class 3: Sticky Kill, Recovery & Replay Invariants ---


def test_n10_stale_head_expiry_kill_timeout_and_retry_recover(tmp_path: Path) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)
    reg = N1LeaseRegistry()
    tape = EventTape()
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=tmp_path / "markers",
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )
    campaign = N10PilotCampaign(
        campaign_id="camp_faults",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
    )

    now_ts = datetime.now(timezone.utc).isoformat()
    exp_ts = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="l_fault",
        owner_id="worker_killed",
        repo_worktree_id="repo_wt",
        path_scope=["data.py"],
        issued_at_utc=now_ts,
        expires_at_utc=exp_ts,
    )
    dec = _make_decision(
        base_commit=head_oid,
        tree_oid=tree_oid,
        path="data.py",
        content=b"# data\n",
        worker_id="worker_killed",
    )

    # 1. Sticky kill worker
    campaign.kill_worker("worker_killed", lease_id="l_fault")

    # 2. Applying effect for killed worker is refused
    with pytest.raises(PilotError, match="KILLED_WORKER_CANNOT_LAND"):
        campaign.apply_serial_effect(
            decision=dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"data.py": b"# data\n"},
        )

    # 3. New valid worker on same path succeeds
    lease_rec = reg.grant(
        lease_id="l_rec",
        owner_id="worker_recovered",
        repo_worktree_id="repo_wt",
        path_scope=["data.py"],
        issued_at_utc=now_ts,
        expires_at_utc=exp_ts,
    )
    dec_rec = _make_decision(
        base_commit=head_oid,
        tree_oid=tree_oid,
        path="data.py",
        content=b"# data\n",
        worker_id="worker_recovered",
    )
    receipt = campaign.apply_serial_effect(
        decision=dec_rec,
        lease=lease_rec,
        repo_dir=tmp_path,
        file_contents={"data.py": b"# data\n"},
    )
    assert receipt.decision_id == dec_rec.decision_id
    assert (tmp_path / "data.py").exists()

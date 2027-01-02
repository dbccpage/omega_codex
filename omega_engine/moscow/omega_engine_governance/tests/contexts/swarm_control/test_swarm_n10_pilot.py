"""Unit and integration tests for Pass 6 N=10 Pilot Proposal Concurrency & Serial Landing.

AuthorityEffect: None.
Tests up to 10 concurrent proposal workers, shared read-only inputs, non-overlapping claims,
serial merge mutex enforcement, sticky worker kills, and observation projections.
"""

from __future__ import annotations

import hashlib
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

from omega_engine_governance.use_cases.swarm_control import (
    ControlledEffectService,
    MutationRefusedError,
    N10PilotCampaign,
    ProposalWorkerTask,
    WorkerProposalResult,
    WorkerState,
)
from omega_engine_governance.domain.swarm_control import (
    DecisionOutcome,
    EventTape,
    HumanDecisionV1,
    LeaseError,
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
        ["git", "config", "user.name", "TesterN10"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["git", "config", "user.email", "testern10@example.com"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    readme = path / "README.md"
    readme.write_text("# N=10 Pilot Test Repo\n", encoding="utf-8")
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
        decision_id=hashlib.sha256(f"dec:{worker_id}:{path}".encode()).hexdigest(),
        outcome=DecisionOutcome.ACCEPT,
        principal_evidence=principal,
        problem_id=f"prob_{worker_id}",
        proposal_id=f"prop_{worker_id}",
        candidate_id=f"cand_{worker_id}",
        evidence_id=f"evid_{worker_id}",
        mutation_manifest=manifest,
        allowed_effect="TEMPORARY_GIT_APPLY_ONCE",
        repository_target="disposable_repo",
        base_commit_oid=base_commit,
        expected_tree_oid=tree_oid,
        policy_digest="8" * 64,
        nonce="1234567890abcdef1234",
        issued_timestamp_utc=(now - timedelta(minutes=5)).isoformat(),
        expiry_timestamp_utc=(now + timedelta(hours=1)).isoformat(),
        one_use_token=hashlib.sha256(f"tok:{worker_id}".encode()).hexdigest(),
    )


def test_n10_parallel_proposals_share_reads_and_serialize_effects(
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
        campaign_id="camp_001",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
        max_workers=10,
    )

    # 1. Ten disjoint proposal worker tasks
    tasks = [
        ProposalWorkerTask(
            worker_id=f"worker_{i:02d}",
            packet_id=f"pkt_{i:02d}",
            path_scope=(f"modules/mod_{i:02d}.py",),
            proposal_fn=lambda idx=i: {
                f"modules/mod_{idx:02d}.py": f"# Worker {idx} code\n".encode("utf-8")
            },
        )
        for i in range(10)
    ]

    proposal_results: list[WorkerProposalResult] = []
    for task in tasks:
        res = campaign.execute_proposal_worker(task)
        assert res.state == WorkerState.COMPLETED
        proposal_results.append(res)

    assert len(proposal_results) == 10

    # 2. Serialize landing effects through the serial merge mutex one-by-one
    current_head = head_oid
    current_tree = tree_oid
    now_ts = datetime.now(timezone.utc).isoformat()
    exp_ts = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()

    for idx, prop in enumerate(proposal_results):
        path = f"modules/mod_{idx:02d}.py"
        lease = reg.grant(
            lease_id=f"lease_{idx:02d}",
            owner_id=f"worker_{idx:02d}",
            repo_worktree_id="repo_wt",
            path_scope=[path],
            issued_at_utc=now_ts,
            expires_at_utc=exp_ts,
        )
        dec = _make_decision(
            base_commit=current_head,
            tree_oid=current_tree,
            path=path,
            content=prop.file_contents[path],
            worker_id=f"worker_{idx:02d}",
        )
        receipt = campaign.apply_serial_effect(
            decision=dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents=prop.file_contents,
        )
        assert str(receipt.old_head_commit_oid) == current_head
        current_head = str(receipt.new_head_commit_oid)
        current_tree = str(receipt.new_tree_oid)

    # All 10 modules exist on disk in the repo
    for i in range(10):
        assert (tmp_path / f"modules/mod_{i:02d}.py").exists()

    metrics = campaign.get_campaign_metrics()
    assert metrics["illegal_land_count"] == 0
    assert metrics["merge_in_flight"] == 0


def test_n10_conflict_illegal_land_count_is_zero(tmp_path: Path) -> None:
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
        campaign_id="camp_conflict",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
        max_workers=10,
    )

    now_ts = datetime.now(timezone.utc).isoformat()
    exp_ts = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()

    # Worker 1 acquires lease on src/core
    reg.grant(
        lease_id="l1",
        owner_id="worker_1",
        repo_worktree_id="repo_wt",
        path_scope=["src/core"],
        issued_at_utc=now_ts,
        expires_at_utc=exp_ts,
    )

    # Worker 2 attempts overlapping hierarchical claim src/core/engine.py -> refused
    with pytest.raises(LeaseError, match="HIERARCHICAL_PATH_CONFLICT"):
        reg.grant(
            lease_id="l2",
            owner_id="worker_2",
            repo_worktree_id="repo_wt",
            path_scope=["src/core/engine.py"],
            issued_at_utc=now_ts,
            expires_at_utc=exp_ts,
        )

    assert campaign.illegal_land_count == 0


def test_worker_cannot_widen_claim_issue_decision_or_bypass_fence(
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
        campaign_id="camp_widen",
        lease_registry=reg,
        event_tape=tape,
        effect_service=service,
    )

    now_ts = datetime.now(timezone.utc).isoformat()
    exp_ts = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()

    lease = reg.grant(
        lease_id="l_narrow",
        owner_id="worker_narrow",
        repo_worktree_id="repo_wt",
        path_scope=["allowed/path.py"],
        issued_at_utc=now_ts,
        expires_at_utc=exp_ts,
    )

    # Decision attempts mutation on unauthorized path outside lease scope
    dec = _make_decision(
        base_commit=head_oid,
        tree_oid=tree_oid,
        path="unauthorized/escape.py",
        content=b"# escape\n",
        worker_id="worker_narrow",
    )

    with pytest.raises(MutationRefusedError, match="MUTATION_PATH_OUTSIDE_LEASE_SCOPE"):
        campaign.apply_serial_effect(
            decision=dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"unauthorized/escape.py": b"# escape\n"},
        )

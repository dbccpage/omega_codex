"""Unit and integration tests for Pass 5 Controlled Effects & N=1 Single-Worker Execution.

AuthorityEffect: None.
Tests one-shot temporary-Git apply, CAS mutation, durable marker replay, and refusal paths.
"""

from __future__ import annotations

from omega_engine_governance.domain.swarm_control.event_tape_entry_v1 import (
    compute_entry_hash,
)

import hashlib
import json
import subprocess
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

import omega_engine_governance.use_cases.swarm_control.mutation_apply as mutation_apply
from omega_engine_governance.use_cases.swarm_control import (
    ControlledEffectService,
    MutationRefusedError,
)
from omega_engine_governance.domain.swarm_control import (
    ApplicationReceiptV1,
    DecisionOutcome,
    DecisionValidationError,
    DigestKind,
    EventTape,
    EventTapeEntryV1,
    EventTapeError,
    HumanDecisionV1,
    IdKind,
    LeaseError,
    MutationAction,
    MutationItemV1,
    MutationManifestV1,
    N1Lease,
    N1LeaseRegistry,
    PrincipalEvidenceV1,
    ReceiptValidationError,
    compute_manifest_sha256,
    paths_conflict,
)

def _init_disposable_git_repo(path: Path) -> tuple[str, str]:
    """Initialize a disposable git repository with a baseline commit."""
    subprocess.run(
        ["git", "init", "-b", "main"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "config", "user.name", "Tester"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["git", "config", "user.email", "tester@example.com"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    readme = path / "README.md"
    readme.write_text("# Baseline Repo\n", encoding="utf-8")
    subprocess.run(
        ["git", "add", "README.md"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "commit", "-m", "initial commit"],
        cwd=path,
        check=True,
        capture_output=True,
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

def _make_valid_decision(
    *,
    base_commit: str,
    tree_oid: str,
    outcome: DecisionOutcome = DecisionOutcome.ACCEPT,
    rel_path: str = "src/feature.py",
    content: bytes = b"def run():\n    return 42\n",
    expired: bool = False,
    principal_id: str = "human_curator_alice",
) -> tuple[HumanDecisionV1, bytes]:
    content_sha = hashlib.sha256(content).hexdigest()
    # Dummy blob OID for CREATE action
    new_blob_oid = hashlib.sha256(
        b"blob " + str(len(content)).encode() + b"\0" + content
    ).hexdigest()
    item = MutationItemV1(
        path=rel_path,
        action=MutationAction.CREATE,
        expected_old_blob_oid="",
        new_blob_oid=new_blob_oid,
        content_sha256=content_sha,
    )
    manifest = MutationManifestV1(
        items=(item,),
        manifest_sha256=compute_manifest_sha256((item,)),
    )
    principal = PrincipalEvidenceV1(
        principal_id=principal_id,
        public_key_ref="keys/curators/alice.pub",
        signature_digest="a" * 64,
        auth_scheme="ed25519",
    )
    now = datetime.now(timezone.utc)
    issued_ts = (now - timedelta(minutes=5)).isoformat()
    expiry_ts = (
        (now - timedelta(minutes=1)).isoformat()
        if expired
        else (now + timedelta(hours=1)).isoformat()
    )

    decision = HumanDecisionV1(
        decision_id="b" * 64,
        outcome=outcome,
        principal_evidence=principal,
        problem_id="prob_001",
        proposal_id="prop_001",
        candidate_id="cand_001",
        evidence_id="evid_001",
        mutation_manifest=manifest,
        allowed_effect="TEMPORARY_GIT_APPLY_ONCE",
        repository_target="test_disposable_repo",
        base_commit_oid=base_commit,
        expected_tree_oid=tree_oid,
        policy_digest="c" * 64,
        nonce="1234567890abcdef12345678",
        issued_timestamp_utc=issued_ts,
        expiry_timestamp_utc=expiry_ts,
        one_use_token="d" * 64,
    )
    return decision, content

def test_hold_reject_and_stale_head_cannot_apply(tmp_path: Path) -> None:
    head_oid, tree_oid = _init_disposable_git_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="lease_001",
        owner_id="worker_001",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    tape = EventTape()
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=tmp_path / "markers",
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )

    # 1. HOLD cannot apply
    hold_dec, content = _make_valid_decision(
        base_commit=head_oid, tree_oid=tree_oid, outcome=DecisionOutcome.HOLD
    )
    with pytest.raises(DecisionValidationError, match="HOLD_DECISION_CANNOT_APPLY"):
        service.apply_one_shot(
            decision=hold_dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    # 2. REJECT cannot apply
    rej_dec, _ = _make_valid_decision(
        base_commit=head_oid, tree_oid=tree_oid, outcome=DecisionOutcome.REJECT
    )
    with pytest.raises(DecisionValidationError, match="REJECT_DECISION_CANNOT_APPLY"):
        service.apply_one_shot(
            decision=rej_dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    # 3. Stale HEAD commit cannot apply
    stale_dec, _ = _make_valid_decision(
        base_commit="e" * 64, tree_oid=tree_oid, outcome=DecisionOutcome.ACCEPT
    )
    with pytest.raises(MutationRefusedError, match="STALE_HEAD_COMMIT"):
        service.apply_one_shot(
            decision=stale_dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

def test_accept_exact_binding_applies_once_in_temporary_git_repo(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_disposable_git_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="lease_001",
        owner_id="worker_001",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    tape = EventTape()
    marker_dir = tmp_path / "markers"
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=marker_dir,
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )

    dec, content = _make_valid_decision(base_commit=head_oid, tree_oid=tree_oid)
    receipt = service.apply_one_shot(
        decision=dec,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"src/feature.py": content},
    )

    assert isinstance(receipt, ApplicationReceiptV1)
    assert receipt.decision_id == dec.decision_id
    assert str(receipt.old_head_commit_oid) == head_oid
    assert str(receipt.new_head_commit_oid) != head_oid
    assert (tmp_path / "src/feature.py").exists()

    wrong_schema = receipt.to_dict()
    wrong_schema["schema_version"] = "omega.application_receipt.v2"
    with pytest.raises(ReceiptValidationError, match="RECEIPT_SCHEMA_VERSION_MISMATCH"):
        ApplicationReceiptV1(**wrong_schema)

    # Re-granting and trying to apply the exact same decision again refuses due to durable consumption marker
    lease2 = reg.grant(
        lease_id="lease_002",
        owner_id="worker_001",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    with pytest.raises(MutationRefusedError, match="DECISION_ALREADY_CONSUMED"):
        service.apply_one_shot(
            decision=dec,
            lease=lease2,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

def test_failed_git_cas_leaves_prepared_marker_and_retry_recovers(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    head_oid, tree_oid = _init_disposable_git_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="lease_recover_cas",
        owner_id="worker_recover",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    tape = EventTape()
    marker_dir = tmp_path / "markers"
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=marker_dir,
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )
    decision, content = _make_valid_decision(base_commit=head_oid, tree_oid=tree_oid)

    original_git_run = mutation_apply._git_run
    failed = False

    def fail_first_update_ref(args: list[str], cwd: Path) -> str:
        nonlocal failed
        if args and args[0] == "update-ref" and not failed:
            failed = True
            raise MutationRefusedError("INJECTED_UPDATE_REF_FAILURE")
        return original_git_run(args, cwd)

    monkeypatch.setattr(mutation_apply, "_git_run", fail_first_update_ref)
    with pytest.raises(MutationRefusedError, match="INJECTED_UPDATE_REF_FAILURE"):
        service.apply_one_shot(
            decision=decision,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    marker_file = marker_dir / f"{decision.decision_id}.json"
    assert json.loads(marker_file.read_text(encoding="utf-8"))["status"] == "PREPARED"
    assert mutation_apply.get_repo_head_and_tree(tmp_path)[0] == head_oid
    assert tape.entries == ()

    receipt = service.apply_one_shot(
        decision=decision,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"src/feature.py": content},
    )
    assert mutation_apply.get_repo_head_and_tree(tmp_path)[0] == str(
        receipt.new_head_commit_oid
    )
    assert json.loads(marker_file.read_text(encoding="utf-8"))["status"] == "APPLIED"
    assert len(tape.entries) == 1

def test_post_cas_event_failure_recovers_without_duplicate_apply(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    head_oid, tree_oid = _init_disposable_git_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="lease_recover_event",
        owner_id="worker_recover",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    tape = EventTape()
    marker_dir = tmp_path / "markers"
    service = ControlledEffectService(
        lease_registry=reg,
        event_tape=tape,
        marker_dir=marker_dir,
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )
    decision, content = _make_valid_decision(base_commit=head_oid, tree_oid=tree_oid)

    original_append = tape.append
    failed = False

    def fail_first_append(**kwargs: object):
        nonlocal failed
        if not failed:
            failed = True
            raise OSError("injected tape failure")
        return original_append(**kwargs)

    monkeypatch.setattr(tape, "append", fail_first_append)
    with pytest.raises(OSError, match="injected tape failure"):
        service.apply_one_shot(
            decision=decision,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    landed_head = mutation_apply.get_repo_head_and_tree(tmp_path)[0]
    marker_file = marker_dir / f"{decision.decision_id}.json"
    assert landed_head != head_oid
    assert json.loads(marker_file.read_text(encoding="utf-8"))["status"] == "PREPARED"
    assert tape.entries == ()

    receipt = service.apply_one_shot(
        decision=decision,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"src/feature.py": content},
    )
    assert str(receipt.new_head_commit_oid) == landed_head
    assert mutation_apply.get_repo_head_and_tree(tmp_path)[0] == landed_head
    assert json.loads(marker_file.read_text(encoding="utf-8"))["status"] == "APPLIED"
    assert len(tape.entries) == 1

def test_external_decision_and_repository_target_admission_are_required(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_disposable_git_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
    lease = reg.grant(
        lease_id="lease_external_verification",
        owner_id="worker_external_verification",
        repo_worktree_id="repo_wt",
        path_scope=["src/feature.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    decision, content = _make_valid_decision(base_commit=head_oid, tree_oid=tree_oid)

    signature_refused = ControlledEffectService(
        lease_registry=reg,
        event_tape=EventTape(),
        marker_dir=tmp_path / "signature-markers",
        decision_verifier=lambda _decision: False,
        repository_target_guard=lambda _repo, _decision: True,
    )
    with pytest.raises(
        MutationRefusedError, match="EXTERNAL_DECISION_VERIFICATION_FAILED"
    ):
        signature_refused.apply_one_shot(
            decision=decision,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    target_refused = ControlledEffectService(
        lease_registry=reg,
        event_tape=EventTape(),
        marker_dir=tmp_path / "target-markers",
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: False,
    )
    with pytest.raises(MutationRefusedError, match="REPOSITORY_TARGET_NOT_ADMITTED"):
        target_refused.apply_one_shot(
            decision=decision,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"src/feature.py": content},
        )

    assert mutation_apply.get_repo_head_and_tree(tmp_path)[0] == head_oid
    assert not (tmp_path / "src/feature.py").exists()

def test_event_tape_replays_deterministically_and_rejects_gaps() -> None:
    tape = EventTape()
    e0 = tape.append(
        event_id="1" * 64, transition_type="INIT", packet_id="p1", payload={"step": 0}
    )
    e1 = tape.append(
        event_id="2" * 64, transition_type="STEP", packet_id="p1", payload={"step": 1}
    )
    e2 = tape.append(
        event_id="3" * 64, transition_type="END", packet_id="p1", payload={"step": 2}
    )

    assert e0.event_id.kind is IdKind.EVENT
    assert e0.packet_id.kind is IdKind.PACKET
    assert e0.payload_sha256.kind is DigestKind.SHA256

    # Replay succeeds
    replayed = EventTape.replay([e0, e1, e2])
    assert len(replayed.entries) == 3
    assert replayed.current_hash == str(e2.entry_hash)

    # Sequence gap refuses
    with pytest.raises(EventTapeError, match="SEQUENCE_GAP"):
        EventTape.replay([e0, e2])

    # Entry-level hash tampering refuses immediately
    with pytest.raises(EventTapeError, match="ENTRY_HASH_MISMATCH"):
        EventTapeEntryV1(
            seq=1,
            event_id="2" * 64,
            prev_entry_hash="f" * 64,  # tampered
            transition_type="STEP",
            packet_id="p1",
            payload_sha256=e1.payload_sha256,
            payload=e1.payload,
            timestamp_utc=e1.timestamp_utc,
            entry_hash=e1.entry_hash,
        )

    # Hash chain break / substituted entry refuses in replay
    

    tampered_entry_hash = compute_entry_hash(
        seq=1,
        event_id="2" * 64,
        prev_entry_hash="f" * 64,
        transition_type="STEP",
        packet_id="p1",
        payload_sha256=e1.payload_sha256,
        timestamp_utc=e1.timestamp_utc,
    )
    tampered_e1 = EventTapeEntryV1(
        seq=1,
        event_id="2" * 64,
        prev_entry_hash="f" * 64,
        transition_type="STEP",
        packet_id="p1",
        payload_sha256=e1.payload_sha256,
        payload=e1.payload,
        timestamp_utc=e1.timestamp_utc,
        entry_hash=tampered_entry_hash,
    )
    with pytest.raises(EventTapeError, match="HASH_CHAIN_BROKEN"):
        EventTape.replay([e0, tampered_e1, e2])

    source_payload = {"nested": {"step": 0}}
    protected = EventTape().append(
        event_id="4" * 64,
        transition_type="IMMUTABLE",
        packet_id="p2",
        payload=source_payload,
    )
    source_payload["nested"]["step"] = 99
    assert protected.payload["nested"]["step"] == 0
    with pytest.raises(TypeError):
        protected.payload["nested"]["step"] = 1

    object.__setattr__(protected, "payload", {"nested": {"step": 99}})
    with pytest.raises(EventTapeError, match="PAYLOAD_SHA256_MISMATCH"):
        EventTape.replay([protected])

def test_parent_child_case_separator_and_reparse_aliases_conflict() -> None:
    # Parent/child
    assert paths_conflict("src", "src/file.py") is True
    assert paths_conflict("src/file.py", "src") is True

    # Case folding
    assert paths_conflict("SRC/file.py", "src/file.py") is True

    # Reparse and separator aliases
    assert paths_conflict("src//file.py", "src/file.py") is True
    assert paths_conflict("src/./file.py", "src/file.py") is True

    # Disjoint paths
    assert paths_conflict("src/a.py", "src/b.py") is False
    assert paths_conflict("pkg1/sub", "pkg2/sub") is False

def test_lease_owner_epoch_expiry_kill_and_stale_fence_refuse() -> None:
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc)
    issued_ts = (now - timedelta(minutes=10)).isoformat()
    expired_ts = (now - timedelta(minutes=1)).isoformat()
    valid_ts = (now + timedelta(hours=1)).isoformat()

    # Expiry refusal
    exp_lease = reg.grant(
        lease_id="l_exp",
        owner_id="worker_1",
        repo_worktree_id="wt1",
        path_scope=["a.py"],
        issued_at_utc=issued_ts,
        expires_at_utc=expired_ts,
    )
    with pytest.raises(LeaseError, match="LEASE_EXPIRED"):
        reg.verify_active_fence(exp_lease)

    # Owner mismatch refusal
    reg.release("l_exp")
    active_lease = reg.grant(
        lease_id="l_act",
        owner_id="worker_1",
        repo_worktree_id="wt1",
        path_scope=["a.py"],
        issued_at_utc=issued_ts,
        expires_at_utc=valid_ts,
    )
    fake_owner_lease = N1Lease(
        lease_id="l_act",
        owner_id="worker_impostor",
        repo_worktree_id="wt1",
        canonical_path_scope=("a.py",),
        semantic_resource_scope=(),
        epoch=active_lease.epoch,
        fence_token=active_lease.fence_token,
        issued_at_utc=issued_ts,
        expires_at_utc=valid_ts,
    )
    with pytest.raises(LeaseError, match="LEASE_OWNER_MISMATCH"):
        reg.verify_active_fence(fake_owner_lease)

    # Sticky kill refusal
    reg.kill("l_act")
    with pytest.raises(LeaseError, match="LEASE_KILLED_OR_REVOKED"):
        reg.verify_active_fence(active_lease)

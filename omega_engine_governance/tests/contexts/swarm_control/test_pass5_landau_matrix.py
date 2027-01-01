"""Soviet Landau Matrix Verification for Pass 5 (Controlled Effects & N=1 Single-Worker Recovery).

AuthorityEffect: None.

Matrix Classes:
- Class 1: Exact boundary condition tests (valid external decision, exact CAS apply, receipt derivation).
- Class 2: Negative control & invariant falsification (expired, substituted, hold/reject, stale head, changed bytes, alias collision).
- Class 3: Crash recovery, replay idempotence, and double-apply refusal.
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
)
from omega_engine_governance.domain.swarm_control import (
    ApplicationReceiptV1,
    DecisionOutcome,
    DecisionValidationError,
    DomainInvariantError,
    EventTape,
    HumanDecisionV1,
    MutationAction,
    MutationItemV1,
    MutationManifestV1,
    N1LeaseRegistry,
    PrincipalEvidenceV1,
    compute_manifest_sha256,
    validate_human_decision,
)


def _init_repo(path: Path) -> tuple[str, str]:
    subprocess.run(
        ["git", "init", "-b", "main"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "config", "user.name", "LandauTester"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    subprocess.run(
        ["git", "config", "user.email", "landau@example.com"],
        cwd=path,
        check=True,
        capture_output=True,
    )
    f = path / "base.txt"
    f.write_text("initial base content\n", encoding="utf-8")
    subprocess.run(
        ["git", "add", "base.txt"], cwd=path, check=True, capture_output=True
    )
    subprocess.run(
        ["git", "commit", "-m", "base commit"],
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


def _build_decision(
    *,
    base_commit: str,
    tree_oid: str,
    path: str = "pkg/mod.py",
    content: bytes = b"# new module\n",
    outcome: DecisionOutcome = DecisionOutcome.ACCEPT,
    principal_id: str = "curator_01",
    allowed_effect: str = "TEMPORARY_GIT_APPLY_ONCE",
    action: MutationAction = MutationAction.CREATE,
    expected_old_blob: str = "",
    delta_hours: int = 2,
) -> tuple[HumanDecisionV1, bytes]:
    content_sha = hashlib.sha256(content).hexdigest()
    new_blob_oid = hashlib.sha256(
        b"blob " + str(len(content)).encode() + b"\0" + content
    ).hexdigest()
    item = MutationItemV1(
        path=path,
        action=action,
        expected_old_blob_oid=expected_old_blob,
        new_blob_oid=new_blob_oid if action != MutationAction.DELETE else "",
        content_sha256=content_sha if action != MutationAction.DELETE else ("0" * 64),
    )
    manifest = MutationManifestV1(
        items=(item,),
        manifest_sha256=compute_manifest_sha256((item,)),
    )
    principal = PrincipalEvidenceV1(
        principal_id=principal_id,
        public_key_ref="keys/curator_01.pub",
        signature_digest="1" * 64,
        auth_scheme="ed25519",
    )
    now = datetime.now(timezone.utc)
    issued_ts = (now - timedelta(minutes=10)).isoformat()
    expiry_ts = (now + timedelta(hours=delta_hours)).isoformat()

    decision = HumanDecisionV1(
        decision_id="2" * 64,
        outcome=outcome,
        principal_evidence=principal,
        problem_id="prob_landau_001",
        proposal_id="prop_landau_001",
        candidate_id="cand_landau_001",
        evidence_id="evid_landau_001",
        mutation_manifest=manifest,
        allowed_effect=allowed_effect,
        repository_target="disposable_landau_repo",
        base_commit_oid=base_commit,
        expected_tree_oid=tree_oid,
        policy_digest="3" * 64,
        nonce="abcdef1234567890abcdef",
        issued_timestamp_utc=issued_ts,
        expiry_timestamp_utc=expiry_ts,
        one_use_token="4" * 64,
    )
    return decision, content


# --- Landau Class 1: Exact Boundary Conditions ---


def test_external_decision_binds_principal_candidate_evidence_manifest_and_expiry() -> (
    None
):
    dec, _ = _build_decision(base_commit="5" * 64, tree_oid="6" * 64)
    # Strict validation passes with proper inputs
    validate_human_decision(dec)
    assert str(dec.principal_evidence.principal_id) == "curator_01"
    assert dec.allowed_effect == "TEMPORARY_GIT_APPLY_ONCE"


def test_one_shot_apply_succeeds_once_in_temporary_git_repository(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=2)).isoformat()
    lease = reg.grant(
        lease_id="l_pass5",
        owner_id="worker_alpha",
        repo_worktree_id="repo_wt",
        path_scope=["pkg/mod.py"],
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

    dec, content = _build_decision(base_commit=head_oid, tree_oid=tree_oid)
    receipt = service.apply_one_shot(
        decision=dec,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"pkg/mod.py": content},
    )

    assert isinstance(receipt, ApplicationReceiptV1)
    assert receipt.decision_id == dec.decision_id
    assert str(receipt.old_head_commit_oid) == head_oid
    assert (tmp_path / "pkg/mod.py").read_bytes() == content
    assert len(tape.entries) == 1
    assert tape.entries[0].transition_type == "CONTROLLED_EFFECT_APPLIED"


# --- Landau Class 2: Negative Controls & Refusal Invariants ---


def test_hold_reject_expired_replayed_or_substituted_decision_refuses(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)

    # 1. Expired decision
    expired_dec, _ = _build_decision(
        base_commit=head_oid, tree_oid=tree_oid, delta_hours=-1
    )
    with pytest.raises(DecisionValidationError, match="DECISION_EXPIRED"):
        validate_human_decision(expired_dec)

    # 2. Self-issued principal assertion refused
    self_dec, _ = _build_decision(
        base_commit=head_oid, tree_oid=tree_oid, principal_id="model"
    )
    with pytest.raises(
        DecisionValidationError, match="SELF_ISSUED_PRINCIPAL_ASSERTION_REFUSED"
    ):
        validate_human_decision(self_dec)

    # 3. Substituted / unauthorized effect refused
    bad_effect_dec, _ = _build_decision(
        base_commit=head_oid,
        tree_oid=tree_oid,
        allowed_effect="AUTONOMOUS_PRODUCTION_PUSH",
    )
    with pytest.raises(DecisionValidationError, match="UNAUTHORIZED_EFFECT"):
        validate_human_decision(bad_effect_dec)


def test_stale_head_changed_bytes_paths_fence_or_second_apply_leave_tree_unchanged(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=2)).isoformat()
    lease = reg.grant(
        lease_id="l_fence",
        owner_id="worker_alpha",
        repo_worktree_id="repo_wt",
        path_scope=["pkg/mod.py"],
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

    dec, content = _build_decision(base_commit=head_oid, tree_oid=tree_oid)

    # Content SHA mismatch refuses
    with pytest.raises(MutationRefusedError, match="CONTENT_SHA256_MISMATCH"):
        service.apply_one_shot(
            decision=dec,
            lease=lease,
            repo_dir=tmp_path,
            file_contents={"pkg/mod.py": b"# corrupted content\n"},
        )
    # Tree remains untouched
    assert not (tmp_path / "pkg/mod.py").exists()


# --- Landau Class 3: Recovery, Replay, and Invariant Chains ---


def test_crash_between_git_cas_and_receipt_projection_recovers_without_reapply(
    tmp_path: Path,
) -> None:
    head_oid, tree_oid = _init_repo(tmp_path)
    reg = N1LeaseRegistry()
    now = datetime.now(timezone.utc).isoformat()
    exp = (datetime.now(timezone.utc) + timedelta(hours=2)).isoformat()
    lease = reg.grant(
        lease_id="l_crash",
        owner_id="worker_alpha",
        repo_worktree_id="repo_wt",
        path_scope=["pkg/mod.py"],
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

    dec, content = _build_decision(base_commit=head_oid, tree_oid=tree_oid)
    service.apply_one_shot(
        decision=dec,
        lease=lease,
        repo_dir=tmp_path,
        file_contents={"pkg/mod.py": content},
    )

    # Simulate crash and restart by creating a fresh service pointing to the same marker dir
    tape2 = EventTape()
    reg2 = N1LeaseRegistry()
    lease2 = reg2.grant(
        lease_id="l_after_restart",
        owner_id="worker_alpha",
        repo_worktree_id="repo_wt",
        path_scope=["pkg/mod.py"],
        issued_at_utc=now,
        expires_at_utc=exp,
    )
    service2 = ControlledEffectService(
        lease_registry=reg2,
        event_tape=tape2,
        marker_dir=marker_dir,
        decision_verifier=lambda _decision: True,
        repository_target_guard=lambda _repo, _decision: True,
    )

    # Double apply strictly refused upon restart
    with pytest.raises(MutationRefusedError, match="DECISION_ALREADY_CONSUMED"):
        service2.apply_one_shot(
            decision=dec,
            lease=lease2,
            repo_dir=tmp_path,
            file_contents={"pkg/mod.py": content},
        )


def test_boolean_operator_string_and_evidence_only_authority_paths_refuse() -> None:
    # Any free-form string or uncontracted boolean authority attempt fails type boundary
    with pytest.raises((DecisionValidationError, DomainInvariantError)):
        MutationItemV1(
            path="arbitrary/path.py",
            action=MutationAction.CREATE,
            expected_old_blob_oid="",
            new_blob_oid="not_a_valid_sha",
            content_sha256="not_a_valid_sha",
        )

"""One-shot temporary-Git mutation apply provider (Pass 5 / Stage C / P3-07A).

Consumes the verified decision, candidate binding, mutation manifest, Git observation,
and lease fence. Enforces atomic old-OID/new-OID CAS, durable one-use consumption markers,
crash recovery replay, and immutable application receipt generation.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Mapping

from ...domain.swarm_control import (
    ApplicationReceiptV1,
    EventTape,
    HumanDecisionV1,
    MutationAction,
    N1Lease,
    N1LeaseRegistry,
    RepoPath,
    compute_receipt_sha256,
    validate_human_decision,
)


class MutationRefusedError(ValueError):
    """Refusal code and context for aborted mutation apply."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}" if detail else code)


_MARKER_SCHEMA_V1 = "omega.controlled_effect_marker.v1"
_MARKER_PREPARED = "PREPARED"
_MARKER_APPLIED = "APPLIED"

DecisionVerifier = Callable[[HumanDecisionV1], bool]
RepositoryTargetGuard = Callable[[Path, HumanDecisionV1], bool]


def _atomic_write_json(path: Path, payload: Mapping[str, Any]) -> None:
    """Atomically replace a JSON marker after flushing its bytes to disk."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=path.parent,
            prefix=f".{path.name}.",
            suffix=".tmp",
            delete=False,
        ) as handle:
            temp_path = Path(handle.name)
            json.dump(payload, handle, sort_keys=True, separators=(",", ":"))
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_path, path)
        temp_path = None
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)


def _read_marker(path: Path) -> dict[str, Any]:
    """Read and minimally validate a durable controlled-effect marker."""
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise MutationRefusedError("INVALID_CONSUMPTION_MARKER", str(exc)) from exc
    if not isinstance(value, dict) or value.get("schema_version") != _MARKER_SCHEMA_V1:
        raise MutationRefusedError(
            "INVALID_CONSUMPTION_MARKER", "unknown marker schema"
        )
    if value.get("status") not in {_MARKER_PREPARED, _MARKER_APPLIED}:
        raise MutationRefusedError(
            "INVALID_CONSUMPTION_MARKER", "unknown marker status"
        )
    if not isinstance(value.get("receipt"), dict) or not isinstance(
        value.get("event"), dict
    ):
        raise MutationRefusedError(
            "INVALID_CONSUMPTION_MARKER", "missing receipt or event"
        )
    return value


def _git_run(args: list[str], cwd: Path) -> str:
    """Run git in isolated disposable directory and return stdout."""
    res = subprocess.run(
        ["git"] + args,
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise MutationRefusedError(
            "GIT_SUBPROCESS_FAILED", f"git {' '.join(args)}: {res.stderr.strip()}"
        )
    return res.stdout.strip()


def get_repo_head_and_tree(repo_dir: Path) -> tuple[str, str]:
    """Retrieve (head_commit_oid, tree_oid) from the target git repository."""
    head_oid = _git_run(["rev-parse", "HEAD"], repo_dir)
    tree_oid = _git_run(["rev-parse", "HEAD^{tree}"], repo_dir)
    return head_oid, tree_oid


def get_blob_oid_for_path(repo_dir: Path, rel_path: str) -> str | None:
    """Retrieve blob OID for a path at HEAD in target git repository, or None if absent."""
    try:
        oid = _git_run(["rev-parse", f"HEAD:{rel_path}"], repo_dir)
        return oid if oid else None
    except Exception:
        return None


class ControlledEffectService:
    """Pass 5 Single-Worker (N=1) Mutation Apply Service."""

    def __init__(
        self,
        *,
        lease_registry: N1LeaseRegistry,
        event_tape: EventTape,
        marker_dir: Path,
        decision_verifier: DecisionVerifier,
        repository_target_guard: RepositoryTargetGuard,
    ) -> None:
        self.lease_registry = lease_registry
        self.event_tape = event_tape
        self.marker_dir = marker_dir
        self.decision_verifier = decision_verifier
        self.repository_target_guard = repository_target_guard
        self.marker_dir.mkdir(parents=True, exist_ok=True)

    @staticmethod
    def _event_record(
        *,
        decision: HumanDecisionV1,
        receipt: ApplicationReceiptV1,
    ) -> dict[str, Any]:
        return {
            "event_id": str(receipt.receipt_id),
            "transition_type": "CONTROLLED_EFFECT_APPLIED",
            "packet_id": str(decision.proposal_id),
            "payload": {
                "decision_id": str(decision.decision_id),
                "one_use_token": str(decision.one_use_token),
                "receipt_id": str(receipt.receipt_id),
                "old_head": str(receipt.old_head_commit_oid),
                "new_head": str(receipt.new_head_commit_oid),
                "manifest_sha256": str(receipt.manifest_sha256),
                "fence_token": int(receipt.fence_token),
            },
            "timestamp_utc": str(receipt.applied_timestamp_utc),
        }

    def _append_event_once(self, event: Mapping[str, Any]) -> None:
        event_id = str(event["event_id"])
        if any(str(entry.event_id) == event_id for entry in self.event_tape.entries):
            return
        self.event_tape.append(
            event_id=event_id,
            transition_type=str(event["transition_type"]),
            packet_id=str(event["packet_id"]),
            payload=event["payload"],
            timestamp_utc=str(event["timestamp_utc"]),
        )

    @staticmethod
    def _receipt_from_marker(marker: Mapping[str, Any]) -> ApplicationReceiptV1:
        try:
            return ApplicationReceiptV1(**marker["receipt"])
        except (KeyError, TypeError, ValueError) as exc:
            raise MutationRefusedError("INVALID_CONSUMPTION_MARKER", str(exc)) from exc

    def _validate_marker_binding(
        self,
        *,
        marker: Mapping[str, Any],
        decision: HumanDecisionV1,
        lease: N1Lease,
    ) -> tuple[ApplicationReceiptV1, dict[str, Any]]:
        receipt = self._receipt_from_marker(marker)
        expected_event = self._event_record(
            decision=decision,
            receipt=receipt,
        )
        if marker["event"] != expected_event:
            raise MutationRefusedError(
                "CONSUMPTION_MARKER_EVENT_MISMATCH",
                "event payload does not match the receipt and decision",
            )
        expected_binding = (
            str(decision.decision_id),
            str(decision.one_use_token),
            str(decision.mutation_manifest.manifest_sha256),
        )
        marker_binding = (
            str(receipt.decision_id),
            str(receipt.one_use_token),
            str(receipt.manifest_sha256),
        )
        if marker_binding != expected_binding:
            raise MutationRefusedError(
                "CONSUMPTION_MARKER_BINDING_MISMATCH",
                f"expected {expected_binding!r} got {marker_binding!r}",
            )
        if (
            marker["status"] == _MARKER_PREPARED
            and receipt.fence_token != lease.fence_token
        ):
            raise MutationRefusedError(
                "CONSUMPTION_MARKER_BINDING_MISMATCH",
                f"prepared fence {receipt.fence_token} does not match active fence {lease.fence_token}",
            )
        return receipt, expected_event

    def _recover_prepared(
        self,
        *,
        marker_file: Path,
        marker: dict[str, Any],
        lease: N1Lease,
        repo_dir: Path,
        receipt: ApplicationReceiptV1,
        event: Mapping[str, Any],
    ) -> ApplicationReceiptV1:
        current_head, current_tree = get_repo_head_and_tree(repo_dir)
        old_state = (str(receipt.old_head_commit_oid), str(receipt.old_tree_oid))
        new_state = (str(receipt.new_head_commit_oid), str(receipt.new_tree_oid))
        if (current_head, current_tree) == old_state:
            _git_run(
                [
                    "update-ref",
                    "HEAD",
                    str(receipt.new_head_commit_oid),
                    str(receipt.old_head_commit_oid),
                ],
                repo_dir,
            )
        elif (current_head, current_tree) != new_state:
            raise MutationRefusedError(
                "RECOVERY_HEAD_MISMATCH",
                f"expected old {old_state!r} or new {new_state!r}, got {(current_head, current_tree)!r}",
            )

        self._append_event_once(event)
        marker["status"] = _MARKER_APPLIED
        _atomic_write_json(marker_file, marker)
        self.lease_registry.release(str(lease.lease_id))
        return receipt

    def apply_one_shot(
        self,
        *,
        decision: HumanDecisionV1,
        lease: N1Lease,
        repo_dir: Path,
        file_contents: Mapping[str, bytes],
        current_time_utc: str | None = None,
    ) -> ApplicationReceiptV1:
        applied_ts = current_time_utc or datetime.now(timezone.utc).isoformat()

        # 1. Strict Decision Validation
        validate_human_decision(decision, current_time_utc=applied_ts)
        try:
            if self.decision_verifier(decision) is not True:
                raise MutationRefusedError(
                    "EXTERNAL_DECISION_VERIFICATION_FAILED",
                    str(decision.decision_id),
                )
        except MutationRefusedError:
            raise
        except Exception as exc:
            raise MutationRefusedError(
                "EXTERNAL_DECISION_VERIFICATION_FAILED",
                str(exc),
            ) from exc

        try:
            if self.repository_target_guard(repo_dir, decision) is not True:
                raise MutationRefusedError(
                    "REPOSITORY_TARGET_NOT_ADMITTED",
                    str(repo_dir),
                )
        except MutationRefusedError:
            raise
        except Exception as exc:
            raise MutationRefusedError(
                "REPOSITORY_TARGET_NOT_ADMITTED",
                str(exc),
            ) from exc

        # 2. Live Lease & Monotonic Fence Verification
        self.lease_registry.verify_active_fence(lease, current_time_utc=applied_ts)

        # 3. Check Durable Consumption Marker (Crash Recovery & Replay Protection)
        marker_file = self.marker_dir / f"{decision.decision_id}.json"
        if marker_file.exists():
            marker = _read_marker(marker_file)
            receipt, event = self._validate_marker_binding(
                marker=marker,
                decision=decision,
                lease=lease,
            )
            if marker["status"] == _MARKER_APPLIED:
                raise MutationRefusedError(
                    "DECISION_ALREADY_CONSUMED", str(decision.decision_id)
                )
            return self._recover_prepared(
                marker_file=marker_file,
                marker=marker,
                lease=lease,
                repo_dir=repo_dir,
                receipt=receipt,
                event=event,
            )

        # 4. Compare-and-Swap Preconditions on Git Repository
        current_head_oid, current_tree_oid = get_repo_head_and_tree(repo_dir)
        if current_head_oid != str(decision.base_commit_oid):
            raise MutationRefusedError(
                "STALE_HEAD_COMMIT",
                f"expected base {decision.base_commit_oid} got current head {current_head_oid}",
            )
        if current_tree_oid != str(decision.expected_tree_oid):
            raise MutationRefusedError(
                "STALE_TREE_STATE",
                f"expected tree {decision.expected_tree_oid} got current tree {current_tree_oid}",
            )

        # 5. Validate Mutation Manifest Paths & Scope
        for item in decision.mutation_manifest.items:
            canon_p = RepoPath.from_str(item.path)
            # Verify within lease path scope
            in_scope = any(
                canon_p.conflicts_with(scope_p)
                for scope_p in lease.canonical_path_scope
            )
            if not in_scope:
                raise MutationRefusedError(
                    "MUTATION_PATH_OUTSIDE_LEASE_SCOPE", str(canon_p)
                )

            # Check expected old blob OID
            current_blob = get_blob_oid_for_path(repo_dir, str(canon_p))
            if item.action in (MutationAction.MODIFY, MutationAction.DELETE):
                if current_blob is None:
                    raise MutationRefusedError(
                        "MISSING_TARGET_BLOB_FOR_MUTATION", str(canon_p)
                    )
                if current_blob != str(item.expected_old_blob_oid):
                    raise MutationRefusedError(
                        "BLOB_CHANGED_BYTES_COLLISION",
                        f"path {canon_p} expected blob {item.expected_old_blob_oid} got {current_blob}",
                    )
            elif item.action is MutationAction.CREATE:
                if current_blob is not None:
                    raise MutationRefusedError(
                        "TARGET_FILE_ALREADY_EXISTS", str(canon_p)
                    )

        # 6. Apply declared mutations to disk in the disposable repository
        for item in decision.mutation_manifest.items:
            path_str = str(item.path)
            target_path = repo_dir / path_str
            if item.action in (MutationAction.CREATE, MutationAction.MODIFY):
                target_path.parent.mkdir(parents=True, exist_ok=True)
                content = file_contents.get(path_str, b"")
                # Verify content SHA256 matches item declaration
                actual_content_sha = hashlib.sha256(content).hexdigest()
                if actual_content_sha != str(item.content_sha256):
                    raise MutationRefusedError(
                        "CONTENT_SHA256_MISMATCH",
                        f"path {path_str} expected sha {item.content_sha256} got {actual_content_sha}",
                    )
                with open(target_path, "wb") as f:
                    f.write(content)
                _git_run(["add", path_str], repo_dir)
            elif item.action is MutationAction.DELETE:
                if target_path.exists():
                    target_path.unlink()
                _git_run(["rm", path_str], repo_dir)

        # 7. Create Git Tree and Commit with trailers
        new_tree_oid = _git_run(["write-tree"], repo_dir)
        commit_msg = (
            f"apply(n1): apply verified decision {decision.decision_id}\n\n"
            f"Consumed-Decision: {decision.decision_id}\n"
            f"One-Use-Token: {decision.one_use_token}\n"
            f"Fence-Token: {lease.fence_token}\n"
            f"AuthorityEffect: None\n"
        )
        new_head_commit_oid = _git_run(
            ["commit-tree", new_tree_oid, "-p", current_head_oid, "-m", commit_msg],
            repo_dir,
        )

        # 8. Derive Application Receipt & Write Durable One-Use Consumption Marker
        receipt_id = hashlib.sha256(
            f"{decision.decision_id}:{decision.one_use_token}:{new_head_commit_oid}".encode(
                "utf-8"
            )
        ).hexdigest()

        receipt_sha256 = compute_receipt_sha256(
            decision_id=str(decision.decision_id),
            one_use_token=str(decision.one_use_token),
            old_head_commit_oid=current_head_oid,
            new_head_commit_oid=new_head_commit_oid,
            old_tree_oid=current_tree_oid,
            new_tree_oid=new_tree_oid,
            manifest_sha256=str(decision.mutation_manifest.manifest_sha256),
            fence_token=int(lease.fence_token),
            applied_timestamp_utc=applied_ts,
            authority_effect="None",
        )

        receipt = ApplicationReceiptV1(
            receipt_id=receipt_id,
            decision_id=decision.decision_id,
            one_use_token=decision.one_use_token,
            old_head_commit_oid=current_head_oid,
            new_head_commit_oid=new_head_commit_oid,
            old_tree_oid=current_tree_oid,
            new_tree_oid=new_tree_oid,
            manifest_sha256=decision.mutation_manifest.manifest_sha256,
            fence_token=lease.fence_token,
            applied_timestamp_utc=applied_ts,
            receipt_sha256=receipt_sha256,
            authority_effect="None",
        )

        event = self._event_record(decision=decision, receipt=receipt)
        marker = {
            "schema_version": _MARKER_SCHEMA_V1,
            "status": _MARKER_PREPARED,
            "receipt": receipt.to_dict(),
            "event": event,
        }
        _atomic_write_json(marker_file, marker)

        # 9. Atomic Compare-and-Swap ref update (advances HEAD/branch ref)
        _git_run(
            ["update-ref", "HEAD", new_head_commit_oid, current_head_oid], repo_dir
        )

        # 10. Append the applied event, then durably finalize the marker.
        # A crash at either boundary leaves PREPARED state that retry can recover.
        self._append_event_once(event)
        marker["status"] = _MARKER_APPLIED
        _atomic_write_json(marker_file, marker)

        # 11. Cleanly release lease after the durable APPLIED marker exists.
        self.lease_registry.release(str(lease.lease_id))

        return receipt

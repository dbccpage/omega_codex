"""Atomic immutable snapshot publisher with stale-patch refusal, crash recovery, idempotency, and rollback (T10).

AuthorityEffect: None.
"""

from __future__ import annotations

from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import tempfile
import threading
import time
import tracemalloc
from typing import Any, Iterator, Mapping
import uuid

if os.name == "nt":
    import msvcrt
else:
    import fcntl

from ..domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from ..domain.services.impact_closures import validate_snapshot_full
from ..domain.services.snapshot_patch import (
    ProposalPatch,
    RecoveryReport,
    SnapshotManifest,
    apply_patch_with_endpoint_sync,
    compute_patch_payload_digest,
    compute_snapshot_etag,
)

_THREAD_LOCKS_GUARD = threading.Lock()
_THREAD_LOCKS: dict[Path, threading.Lock] = {}


def _get_thread_lock(lock_path: Path) -> threading.Lock:
    with _THREAD_LOCKS_GUARD:
        lock = _THREAD_LOCKS.get(lock_path)
        if lock is None:
            lock = threading.Lock()
            _THREAD_LOCKS[lock_path] = lock
        return lock


@contextmanager
def _cross_process_file_lock(lock_path: Path, timeout_seconds: float) -> Iterator[None]:
    """Acquire an intra-process + OS-level cross-process exclusive lock on `lock_path`."""
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    t_lock = _get_thread_lock(lock_path)
    deadline = time.monotonic() + timeout_seconds
    if not t_lock.acquire(timeout=timeout_seconds):
        raise TimeoutError(f"Timed out waiting for in-process snapshot store lock on {lock_path}")
    fd: int | None = None
    os_locked = False
    try:
        try:
            fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR)
            while True:
                try:
                    if os.name == "nt":
                        os.lseek(fd, 0, os.SEEK_SET)
                        msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                    else:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    os_locked = True
                    break
                except OSError as exc:
                    if time.monotonic() >= deadline:
                        raise TimeoutError(
                            f"Timed out after {timeout_seconds:.2f}s waiting for OS lockfile {lock_path}"
                        ) from exc
                    time.sleep(0.01)
            yield
        finally:
            if fd is not None:
                try:
                    if os_locked:
                        if os.name == "nt":
                            os.lseek(fd, 0, os.SEEK_SET)
                            msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
                        else:
                            fcntl.flock(fd, fcntl.LOCK_UN)
                finally:
                    os.close(fd)
    finally:
        t_lock.release()


def _atomic_write_json(target: Path, payload: Mapping[str, Any]) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{target.name}_", dir=str(target.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
            handle.flush()
            os.fsync(handle.fileno())
        for attempt in range(8):
            try:
                os.replace(tmp_path, target)
                break
            except PermissionError:
                if attempt == 7:
                    raise
                time.sleep(0.01 * (attempt + 1))
    except BaseException:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise


class AtomicSnapshotStore:
    """Immutable directory-versioned DAG v2 snapshot store with crash-safe atomic publication (T10)."""

    def __init__(self, store_root: Path, *, lock_timeout_seconds: float = 10.0) -> None:
        self._root = Path(store_root).resolve()
        self._lock_timeout_seconds = max(0.01, float(lock_timeout_seconds))
        self._snapshots_dir = self._root / "snapshots"
        self._staging_dir = self._root / "staging"
        self._current_ptr = self._root / "current_snapshot.json"
        self._journal_path = self._root / "publication_journal.jsonl"
        self._idempotency_path = self._root / "idempotency_index.json"
        self._lock_path = self._root / ".snapshot_store.lock"

    def initialize(
        self,
        *,
        nodes: Mapping[str, Mapping[str, Any]],
        edges: Mapping[str, Mapping[str, Any]],
        snapshot_revision: str = "seq_0001",
    ) -> Result[SnapshotManifest, Refusal]:
        """Seed sequence 1 as an immutable snapshot directory and atomic pointer."""
        try:
            with _cross_process_file_lock(self._lock_path, self._lock_timeout_seconds):
                return self._initialize_locked(
                    nodes=nodes,
                    edges=edges,
                    snapshot_revision=snapshot_revision,
                )
        except TimeoutError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_TIMEOUT: {exc}"))
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_ERROR: {exc}"))

    @staticmethod
    def _assert_contained(base_dir: Path, candidate: Path, *, allow_equal: bool = False) -> Result[Path, Refusal]:
        """Verify candidate resolves strictly inside base_dir without symlink escapes."""
        base_resolved = base_dir.resolve()
        try:
            if candidate.is_symlink():
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"UNSAFE_PATH_SYMLINK: {candidate}"))
            cand_resolved = candidate.resolve()
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"UNSAFE_PATH_RESOLUTION: {exc}"))
        if not cand_resolved.is_relative_to(base_resolved):
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"PATH_CONTAINMENT_VIOLATION: {cand_resolved} escapes {base_resolved}",
                )
            )
        if not allow_equal and cand_resolved == base_resolved:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"PATH_CONTAINMENT_VIOLATION: {cand_resolved} equals container {base_resolved}",
                )
            )
        return Ok(cand_resolved)

    def _initialize_locked(
        self,
        *,
        nodes: Mapping[str, Mapping[str, Any]],
        edges: Mapping[str, Mapping[str, Any]],
        snapshot_revision: str = "seq_0001",
    ) -> Result[SnapshotManifest, Refusal]:
        # Synchronize endpoint arrays on initial import
        init_patch = ProposalPatch(
            patch_id="PATCH-INIT-0001",
            idempotency_key="init:seq_0001",
            base_snapshot_seq=0,
            base_etag="0" * 64,
            upsert_nodes=nodes,
            upsert_edges=edges,
        )
        sync_res = apply_patch_with_endpoint_sync(base_nodes={}, base_edges={}, patch=init_patch)
        if sync_res.is_err:
            return Err(sync_res.unwrap_err())
        clean_nodes, clean_edges = sync_res.unwrap()
        etag = compute_snapshot_etag(snapshot_seq=1, nodes=clean_nodes, edges=clean_edges)

        existing_snap_entries = (
            [p for p in self._snapshots_dir.iterdir()] if self._snapshots_dir.is_dir() else []
        )
        already_initialized = (
            self._current_ptr.exists()
            or self._idempotency_path.exists()
            or bool(existing_snap_entries)
        )
        if already_initialized:
            if not self._current_ptr.exists():
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        "SNAPSHOT_STORE_ALREADY_INITIALIZED: partial store artifacts exist without active pointer.",
                    )
                )
            cur_res = self.current_manifest()
            if cur_res.is_err:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"SNAPSHOT_STORE_ALREADY_INITIALIZED: unreadable manifest ({cur_res.unwrap_err().message}).",
                    )
                )
            cur_manifest = cur_res.unwrap()
            if (
                self._next_monotonic_seq(cur_manifest.snapshot_seq) != 2
                or sorted(p.name for p in existing_snap_entries) != ["seq_0001"]
                or not (self._snapshots_dir / "seq_0001" / "manifest.json").is_file()
            ):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        "SNAPSHOT_STORE_ALREADY_INITIALIZED: store already contains snapshots beyond seq_0001.",
                    )
                )
            if (
                cur_manifest.snapshot_seq != 1
                or cur_manifest.snapshot_revision != snapshot_revision
                or cur_manifest.etag != etag
            ):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        "SNAPSHOT_STORE_ALREADY_INITIALIZED: existing seq_0001 manifest does not match initialize payload.",
                    )
                )
            return Ok(cur_manifest)

        self._snapshots_dir.mkdir(parents=True, exist_ok=True)
        self._staging_dir.mkdir(parents=True, exist_ok=True)
        snap_rel = "snapshots/seq_0001"
        snap_dir = self._root / snap_rel
        self._write_immutable_snapshot_dir(snap_dir, 1, snapshot_revision, etag, None, None, None, clean_nodes, clean_edges)
        manifest = SnapshotManifest(
            snapshot_seq=1,
            snapshot_revision=snapshot_revision,
            etag=etag,
            parent_snapshot_seq=None,
            node_count=len(clean_nodes),
            edge_count=len(clean_edges),
            applied_patch_id="PATCH-INIT-0001",
            idempotency_key="init:seq_0001",
            storage_dir_rel=snap_rel,
        )
        _atomic_write_json(self._current_ptr, self._manifest_to_dict(manifest))
        _atomic_write_json(self._idempotency_path, {})
        self._append_journal({"state": "COMMITTED", "snapshot_seq": 1, "etag": etag, "patch_id": "PATCH-INIT-0001"})
        return Ok(manifest)

    def current_manifest(self) -> Result[SnapshotManifest, Refusal]:
        if not self._current_ptr.is_file():
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Snapshot store is not initialized."))
        raw_text: str | None = None
        for attempt in range(8):
            try:
                raw_text = self._current_ptr.read_text(encoding="utf-8")
                break
            except PermissionError:
                if attempt == 7:
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"Unable to read current snapshot manifest due to transient file contention: {self._current_ptr}",
                        )
                    )
                time.sleep(0.01 * (attempt + 1))
            except OSError as exc:
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Unable to read current snapshot manifest: {exc}"))
        if raw_text is None:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "Snapshot store manifest could not be read."))
        try:
            data = json.loads(raw_text)
            return Ok(self._dict_to_manifest(data))
        except (json.JSONDecodeError, KeyError, TypeError, ValueError) as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Corrupt current snapshot manifest: {exc}"))

    def read_snapshot(
        self,
        snapshot_seq: int | None = None,
    ) -> Result[tuple[SnapshotManifest, dict[str, dict[str, Any]], dict[str, dict[str, Any]]], Refusal]:
        """Read an immutable snapshot by sequence number (or current active snapshot)."""
        if snapshot_seq is None:
            m_res = self.current_manifest()
            if m_res.is_err:
                return Err(m_res.unwrap_err())
            manifest = m_res.unwrap()
            snap_dir = self._root / manifest.storage_dir_rel
        else:
            snap_dir = self._snapshots_dir / f"seq_{snapshot_seq:04d}"
            mpath = snap_dir / "manifest.json"
            if not mpath.is_file():
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Snapshot sequence {snapshot_seq} not found."))
            manifest = self._dict_to_manifest(json.loads(mpath.read_text(encoding="utf-8")))

        nodes = json.loads((snap_dir / "nodes.json").read_text(encoding="utf-8"))
        edges = json.loads((snap_dir / "edges.json").read_text(encoding="utf-8"))
        return Ok((manifest, nodes, edges))

    def publish_patch(
        self,
        patch: ProposalPatch,
        *,
        simulate_crash: str | None = None,
    ) -> Result[SnapshotManifest, Refusal]:
        """Atomically publish a validated ProposalPatch with stale-base refusal and idempotent retry."""
        try:
            with _cross_process_file_lock(self._lock_path, self._lock_timeout_seconds):
                return self._publish_patch_locked(patch, simulate_crash=simulate_crash)
        except TimeoutError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_TIMEOUT: {exc}"))
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_ERROR: {exc}"))

    def _publish_patch_locked(
        self,
        patch: ProposalPatch,
        *,
        simulate_crash: str | None = None,
    ) -> Result[SnapshotManifest, Refusal]:
        idem_index = self._load_idempotency_index()
        payload_digest = compute_patch_payload_digest(patch)
        if patch.idempotency_key in idem_index:
            entry = idem_index[patch.idempotency_key]
            if entry.get("payload_digest") != payload_digest:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Idempotency key {patch.idempotency_key!r} reused with conflicting patch payload.",
                    )
                )
            existing_seq = int(entry["snapshot_seq"])
            read_res = self.read_snapshot(existing_seq)
            if read_res.is_err:
                return Err(read_res.unwrap_err())
            return Ok(read_res.unwrap()[0])

        cur_res = self.read_snapshot(None)
        if cur_res.is_err:
            return Err(cur_res.unwrap_err())
        cur_manifest, base_nodes, base_edges = cur_res.unwrap()

        # Reconcile idempotent retry if a previous crash occurred after pointer swap before journal commit
        if cur_manifest.idempotency_key == patch.idempotency_key:
            journal_entries = self._load_journal()
            matching_stage = next(
                (
                    e
                    for e in reversed(journal_entries)
                    if e.get("state") == "STAGING"
                    and int(e.get("snapshot_seq", -1)) == cur_manifest.snapshot_seq
                    and e.get("idempotency_key") == patch.idempotency_key
                ),
                None,
            )
            if matching_stage is not None:
                if matching_stage.get("payload_digest") != payload_digest:
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"Idempotency key {patch.idempotency_key!r} reused with conflicting patch payload.",
                        )
                    )
                idem_index[patch.idempotency_key] = {
                    "snapshot_seq": cur_manifest.snapshot_seq,
                    "etag": cur_manifest.etag,
                    "patch_id": cur_manifest.applied_patch_id,
                    "payload_digest": payload_digest,
                }
                _atomic_write_json(self._idempotency_path, idem_index)
                return Ok(cur_manifest)

        # Stale-patch refusal on base_snapshot_seq OR base_etag mismatch
        if patch.base_snapshot_seq != cur_manifest.snapshot_seq or patch.base_etag != cur_manifest.etag:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"OPTIMISTIC_CONCURRENCY_MISMATCH: stale patch base "
                    f"(seq={patch.base_snapshot_seq}, etag={patch.base_etag[:12]}), "
                    f"current=(seq={cur_manifest.snapshot_seq}, etag={cur_manifest.etag[:12]}).",
                )
            )

        sync_res = apply_patch_with_endpoint_sync(base_nodes=base_nodes, base_edges=base_edges, patch=patch)
        if sync_res.is_err:
            return Err(sync_res.unwrap_err())
        next_nodes, next_edges = sync_res.unwrap()

        # Structural safety check before publication
        val_report = validate_snapshot_full(next_nodes, next_edges)
        if not val_report.valid:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Candidate snapshot failed global structural validation: "
                    f"cycles={val_report.cycle_nodes}, asymmetric={val_report.asymmetric_edges}, "
                    f"unsupplied={val_report.unsupplied_term_nodes}",
                )
            )

        next_seq = self._next_monotonic_seq(cur_manifest.snapshot_seq)
        next_rev = f"seq_{next_seq:04d}"
        next_etag = compute_snapshot_etag(snapshot_seq=next_seq, nodes=next_nodes, edges=next_edges)
        snap_rel = f"snapshots/{next_rev}"
        final_dir = self._root / snap_rel
        final_check = self._assert_contained(self._snapshots_dir, final_dir)
        if final_check.is_err:
            return Err(final_check.unwrap_err())
        if final_dir.exists():
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Immutable snapshot directory already exists: {snap_rel}",
                )
            )
        stage_token = uuid.uuid4().hex
        stage_dir = self._staging_dir / f"stage_{next_rev}_{stage_token}"
        stage_check = self._assert_contained(self._staging_dir, stage_dir)
        if stage_check.is_err:
            return Err(stage_check.unwrap_err())
        if stage_dir.exists():
            shutil.rmtree(stage_dir)

        self._append_journal(
            {
                "state": "STAGING",
                "snapshot_seq": next_seq,
                "etag": next_etag,
                "patch_id": patch.patch_id,
                "idempotency_key": patch.idempotency_key,
                "payload_digest": payload_digest,
                "stage_dir": stage_dir.name,
            }
        )
        self._write_immutable_snapshot_dir(
            stage_dir,
            next_seq,
            next_rev,
            next_etag,
            cur_manifest.snapshot_seq,
            patch.patch_id,
            patch.idempotency_key,
            next_nodes,
            next_edges,
        )

        if simulate_crash == "before_publish":
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "SIMULATED_CRASH_BEFORE_PUBLISH: interrupted prior to atomic snapshot pointer swap.",
                )
            )

        os.replace(stage_dir, final_dir)

        manifest = SnapshotManifest(
            snapshot_seq=next_seq,
            snapshot_revision=next_rev,
            etag=next_etag,
            parent_snapshot_seq=cur_manifest.snapshot_seq,
            node_count=len(next_nodes),
            edge_count=len(next_edges),
            applied_patch_id=patch.patch_id,
            idempotency_key=patch.idempotency_key,
            storage_dir_rel=snap_rel,
        )
        _atomic_write_json(self._current_ptr, self._manifest_to_dict(manifest))

        if simulate_crash == "after_publish_before_journal_commit":
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "SIMULATED_CRASH_AFTER_PUBLISH: interrupted after atomic pointer swap before journal commit.",
                )
            )

        idem_index[patch.idempotency_key] = {
            "snapshot_seq": next_seq,
            "etag": next_etag,
            "patch_id": patch.patch_id,
            "payload_digest": payload_digest,
        }
        _atomic_write_json(self._idempotency_path, idem_index)
        self._append_journal(
            {
                "state": "COMMITTED",
                "snapshot_seq": next_seq,
                "etag": next_etag,
                "patch_id": patch.patch_id,
                "idempotency_key": patch.idempotency_key,
            }
        )
        return Ok(manifest)

    def recover(self) -> Result[RecoveryReport, Refusal]:
        """Recover cleanly from either a crash-before-publish or crash-after-publish interruption."""
        try:
            with _cross_process_file_lock(self._lock_path, self._lock_timeout_seconds):
                return self._recover_locked()
        except TimeoutError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_TIMEOUT: {exc}"))
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_ERROR: {exc}"))

    def _recover_locked(self) -> Result[RecoveryReport, Refusal]:
        cur_res = self.current_manifest()
        if cur_res.is_err:
            return Err(cur_res.unwrap_err())
        active = cur_res.unwrap()

        aborted: list[str] = []
        if self._staging_dir.is_dir():
            for entry in sorted(self._staging_dir.iterdir(), key=lambda p: p.name):
                entry_check = self._assert_contained(self._staging_dir, entry)
                if entry_check.is_err:
                    return Err(entry_check.unwrap_err())
                aborted.append(entry.name)
                if entry.is_dir():
                    shutil.rmtree(entry)
                else:
                    entry.unlink(missing_ok=True)

        reconciled = 0
        journal_entries = self._load_journal()
        committed_seqs = {int(e["snapshot_seq"]) for e in journal_entries if e.get("state") == "COMMITTED"}
        if active.snapshot_seq not in committed_seqs:
            # Pointer already moved atomically before crash; finalize journal & idempotency index
            matching_stage = next(
                (
                    e
                    for e in reversed(journal_entries)
                    if e.get("state") == "STAGING" and int(e.get("snapshot_seq", -1)) == active.snapshot_seq
                ),
                None,
            )
            if matching_stage and active.idempotency_key:
                idem_index = self._load_idempotency_index()
                idem_index[active.idempotency_key] = {
                    "snapshot_seq": active.snapshot_seq,
                    "etag": active.etag,
                    "patch_id": active.applied_patch_id,
                    "payload_digest": matching_stage.get("payload_digest", ""),
                }
                _atomic_write_json(self._idempotency_path, idem_index)
            self._append_journal(
                {
                    "state": "COMMITTED",
                    "snapshot_seq": active.snapshot_seq,
                    "etag": active.etag,
                    "patch_id": active.applied_patch_id,
                    "recovered": True,
                }
            )
            reconciled += 1

        if aborted:
            self._append_journal({"state": "ABORTED_UNPUBLISHED", "cleaned_staging_dirs": aborted})
            reconciled += len(aborted)

        return Ok(
            RecoveryReport(
                active_snapshot_seq=active.snapshot_seq,
                active_etag=active.etag,
                aborted_staging_dirs=tuple(aborted),
                reconciled_journal_entries=reconciled,
            )
        )

    def rollback_to(self, target_snapshot_seq: int) -> Result[SnapshotManifest, Refusal]:
        """Atomically roll back active pointer to an earlier immutable snapshot while preserving all snapshots."""
        try:
            with _cross_process_file_lock(self._lock_path, self._lock_timeout_seconds):
                return self._rollback_to_locked(target_snapshot_seq)
        except TimeoutError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_TIMEOUT: {exc}"))
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"SNAPSHOT_STORE_LOCK_ERROR: {exc}"))

    def _rollback_to_locked(self, target_snapshot_seq: int) -> Result[SnapshotManifest, Refusal]:
        target_res = self.read_snapshot(target_snapshot_seq)
        if target_res.is_err:
            return Err(target_res.unwrap_err())
        target_manifest = target_res.unwrap()[0]
        _atomic_write_json(self._current_ptr, self._manifest_to_dict(target_manifest))
        self._append_journal(
            {
                "state": "ROLLED_BACK",
                "target_snapshot_seq": target_snapshot_seq,
                "etag": target_manifest.etag,
            }
        )
        return Ok(target_manifest)

    def measure_read_metrics(self) -> dict[str, Any]:
        """Measure cold/warm read latency, peak memory bytes, and disk storage bytes for T10 reporting."""
        tracemalloc.start()
        t0 = time.perf_counter()
        cold_res = self.read_snapshot(None)
        cold_ms = (time.perf_counter() - t0) * 1000.0
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()

        t1 = time.perf_counter()
        _ = self.read_snapshot(None)
        warm_ms = (time.perf_counter() - t1) * 1000.0

        disk_bytes = sum(p.stat().st_size for p in self._root.rglob("*") if p.is_file())
        manifest = cold_res.unwrap()[0] if cold_res.is_ok else None
        return {
            "snapshot_seq": manifest.snapshot_seq if manifest else 0,
            "node_count": manifest.node_count if manifest else 0,
            "edge_count": manifest.edge_count if manifest else 0,
            "cold_read_ms": round(cold_ms, 3),
            "warm_read_ms": round(warm_ms, 3),
            "peak_memory_bytes": peak_bytes,
            "disk_storage_bytes": disk_bytes,
        }

    def _write_immutable_snapshot_dir(
        self,
        snap_dir: Path,
        snapshot_seq: int,
        snapshot_revision: str,
        etag: str,
        parent_seq: int | None,
        patch_id: str | None,
        idem_key: str | None,
        nodes: Mapping[str, Mapping[str, Any]],
        edges: Mapping[str, Mapping[str, Any]],
    ) -> None:
        snap_dir.mkdir(parents=True, exist_ok=True)
        manifest = SnapshotManifest(
            snapshot_seq=snapshot_seq,
            snapshot_revision=snapshot_revision,
            etag=etag,
            parent_snapshot_seq=parent_seq,
            node_count=len(nodes),
            edge_count=len(edges),
            applied_patch_id=patch_id,
            idempotency_key=idem_key,
            storage_dir_rel=f"snapshots/seq_{snapshot_seq:04d}",
        )
        _atomic_write_json(snap_dir / "manifest.json", self._manifest_to_dict(manifest))
        _atomic_write_json(snap_dir / "nodes.json", {k: dict(nodes[k]) for k in sorted(nodes)})
        _atomic_write_json(snap_dir / "edges.json", {k: dict(edges[k]) for k in sorted(edges)})

    @staticmethod
    def _manifest_to_dict(m: SnapshotManifest) -> dict[str, Any]:
        return {
            "snapshot_seq": m.snapshot_seq,
            "snapshot_revision": m.snapshot_revision,
            "etag": m.etag,
            "parent_snapshot_seq": m.parent_snapshot_seq,
            "node_count": m.node_count,
            "edge_count": m.edge_count,
            "applied_patch_id": m.applied_patch_id,
            "idempotency_key": m.idempotency_key,
            "storage_dir_rel": m.storage_dir_rel,
            "authority_effect": m.authority_effect,
        }

    @staticmethod
    def _dict_to_manifest(data: Mapping[str, Any]) -> SnapshotManifest:
        return SnapshotManifest(
            snapshot_seq=int(data["snapshot_seq"]),
            snapshot_revision=str(data["snapshot_revision"]),
            etag=str(data["etag"]),
            parent_snapshot_seq=int(data["parent_snapshot_seq"]) if data.get("parent_snapshot_seq") is not None else None,
            node_count=int(data["node_count"]),
            edge_count=int(data["edge_count"]),
            applied_patch_id=str(data["applied_patch_id"]) if data.get("applied_patch_id") is not None else None,
            idempotency_key=str(data["idempotency_key"]) if data.get("idempotency_key") is not None else None,
            storage_dir_rel=str(data["storage_dir_rel"]),
            authority_effect=str(data.get("authority_effect", "None")),
        )

    def _next_monotonic_seq(self, active_seq: int) -> int:
        highest = active_seq
        if self._snapshots_dir.is_dir():
            for entry in self._snapshots_dir.iterdir():
                if entry.is_dir() and entry.name.startswith("seq_"):
                    suffix = entry.name[4:]
                    if suffix.isdigit():
                        highest = max(highest, int(suffix))
        for jentry in self._load_journal():
            if jentry.get("state") == "COMMITTED":
                raw_seq = jentry.get("snapshot_seq")
                if isinstance(raw_seq, int):
                    highest = max(highest, raw_seq)
        return highest + 1

    def _load_idempotency_index(self) -> dict[str, dict[str, Any]]:
        if not self._idempotency_path.is_file():
            return {}
        return json.loads(self._idempotency_path.read_text(encoding="utf-8"))

    def _append_journal(self, entry: Mapping[str, Any]) -> None:
        self._journal_path.parent.mkdir(parents=True, exist_ok=True)
        with self._journal_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(dict(entry), sort_keys=True, ensure_ascii=False) + "\n")

    def _load_journal(self) -> list[dict[str, Any]]:
        if not self._journal_path.is_file():
            return []
        entries: list[dict[str, Any]] = []
        for line in self._journal_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                entries.append(json.loads(line))
        return entries


__all__ = ["AtomicSnapshotStore"]

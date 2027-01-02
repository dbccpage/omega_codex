"""Run folders for the research loop: ``<root>/_ic/darpa/research/runs/<run_id>/``.

* ``mission.json`` is written once.
* ``state.json`` holds the controller checkpoint. A save names the state it replaces;
  a save over any other state is refused, so two writers cannot interleave.
* ``state.guard`` is a persistent OS-lock file. Create, save and bundle publication
  hold its exclusive lock for the whole operation; process exit releases that lock.
  All concurrent writers must use this protocol on a filesystem honoring OS locks.
  The guard file is never unlinked: replacing its inode would split ownership.
* ``state.lock`` records the owner's token, host, pid and lease. Metadata left by a
  stopped writer is archived as ``state.lock.stale.<token>`` under the OS lock.
  Lease expiry never displaces a writer that still holds the OS lock. Legacy markers
  additionally require an expired lease/age or a known-dead local owner.
* ``events.jsonl`` mirrors the checkpoint's event tape, appended in sequence order.
  Every existing line must equal the canonical bytes of the event at that position; a
  torn last line that is a prefix of its canonical bytes is completed, and anything
  else is refused as ``RUN_EVENTS_DIVERGED`` without being rewritten.
* ``rounds/<r>/raw/`` holds raw responses, each written once before it is parsed.
* ``execution_occurrences.jsonl`` and ``receipts.jsonl`` are append-only.
* The final bundle (``summary.json``, ``receipt.json``, ``adapter_loss_ledger.jsonl``) is
  written once when the run ends.

AuthorityEffect: None.
"""

from __future__ import annotations

import errno
import json
import os
import re
import secrets
import socket
import time
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import intelligence_path
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.researcher.models import LoopSnapshotV1

_LOCUS = "omega_engine_woland.infrastructure.researcher.run_custody_store"
_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9._-]{0,199}\Z")
_LEDGERS = frozenset({"execution_occurrences.jsonl", "receipts.jsonl"})
_BUNDLE = frozenset({"summary.json", "receipt.json", "adapter_loss_ledger.jsonl"})
_LOCK_SCHEMA = "omega.woland.run-state-lock.v2"
_LEGACY_LOCK_SCHEMA = "omega.woland.run-state-lock.v1"
DEFAULT_LEASE_NS = 300 * 1_000_000_000


def _pid_alive(pid: int) -> bool:
    """Whether a local process id is running. Never sends a signal on Windows."""
    if pid <= 0:
        return False
    if os.name == "nt":
        return _windows_pid_alive(pid)
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _windows_pid_alive(pid: int) -> bool:
    """Unknown/denied process queries retain the lock; HANDLE is pointer-sized."""
    import ctypes
    from ctypes import wintypes

    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)  # type: ignore[attr-defined]
    kernel32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel32.OpenProcess.restype = wintypes.HANDLE
    kernel32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
    kernel32.GetExitCodeProcess.restype = wintypes.BOOL
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL
    handle = kernel32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not handle:
        return ctypes.get_last_error() != 87  # ERROR_INVALID_PARAMETER: no such pid
    try:
        code = wintypes.DWORD()
        if not kernel32.GetExitCodeProcess(handle, ctypes.byref(code)):
            return True
        return code.value == 259  # STILL_ACTIVE
    finally:
        kernel32.CloseHandle(handle)


def _guard_fd(lock: Path) -> Result[int, Refusal]:
    """Acquire an OS lock without unlinking/replacing the shared guard file."""
    fd = None
    try:
        fd = os.open(lock.with_name("state.guard"), os.O_CREAT | os.O_RDWR, 0o600)
        if os.fstat(fd).st_size == 0:
            os.write(fd, b"\0")
        os.lseek(fd, 0, os.SEEK_SET)
        if os.name == "nt":
            import msvcrt

            msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
        else:
            import fcntl

            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return Ok(fd)
    except OSError as exc:
        if fd is not None:
            os.close(fd)
        if exc.errno in {errno.EACCES, errno.EAGAIN}:
            return _refuse("RUN_STATE_LOCKED", f"{lock} is held by another writer")
        return _refuse("RUN_STATE_UNWRITABLE", str(exc))


def _refuse(code: str, message: str) -> Err[Refusal]:
    return Err(Refusal(code, message, _LOCUS))


def _json(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, allow_nan=False) + "\n").encode(
        "utf-8"
    )


def _write_once(path: Path, data: bytes) -> Result[str, Refusal]:
    """Create ``path`` with ``data``; the same bytes again are accepted, other bytes refused."""
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "xb") as stream:
            stream.write(data)
    except FileExistsError:
        if path.read_bytes() == data:
            return Ok(str(path))
        return _refuse("RUN_FILE_CONFLICT", f"{path} already holds different bytes")
    except OSError as exc:
        return _refuse("RUN_FILE_UNWRITABLE", f"{path}: {exc}")
    return Ok(str(path))


class FileRunCustody:
    def __init__(self, root: Path, *, lease_ns: int = DEFAULT_LEASE_NS) -> None:
        # Absolute, so the raw directory handed to the native transport is absolute too.
        self.runs = intelligence_path(Path(root).absolute(), "_intelligence/research/runs")
        if type(lease_ns) is not int or lease_ns <= 0:
            raise ValueError("lease_ns must be a positive integer of nanoseconds")
        self._lease_ns = lease_ns
        self._guards: dict[str, int] = {}

    def _run(self, run_id: str) -> Path:
        if _NAME.fullmatch(run_id) is None:
            raise ValueError(f"run id {run_id!r} is not a safe folder name")
        return self.runs / run_id

    def create(
        self, run_id: str, mission: Mapping[str, Any], snapshot: LoopSnapshotV1
    ) -> Result[str, Refusal]:
        try:
            folder = self._run(run_id)
        except ValueError as exc:
            return _refuse("RUN_ID_INVALID", str(exc))
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            return _refuse("RUN_STATE_UNWRITABLE", str(exc))
        lock = folder / "state.lock"
        owned = self._acquire(lock)
        if isinstance(owned, Err):
            return owned
        try:
            if (folder / "state.json").exists():
                return _refuse("RUN_EXISTS", f"{folder} already holds a run")
            written = _write_once(folder / "mission.json", _json(dict(mission)))
            if isinstance(written, Err):
                return written
            state = _write_once(folder / "state.json", _json({"checkpoint": snapshot.checkpoint}))
            if isinstance(state, Err):
                return state
            mirrored = self._mirror_events(folder, snapshot)
            if isinstance(mirrored, Err):
                return mirrored
            return Ok(str(folder))
        finally:
            self._release(lock, owned.value)

    def load(self, run_id: str) -> Result[Mapping[str, Any], Refusal]:
        try:
            path = self._run(run_id) / "state.json"
            return Ok(json.loads(path.read_text(encoding="utf-8")))
        except (OSError, ValueError) as exc:
            return _refuse("RUN_STATE_UNREADABLE", str(exc))

    def save(
        self, run_id: str, expected_state_sha256: str, snapshot: LoopSnapshotV1
    ) -> Result[str, Refusal]:
        try:
            folder = self._run(run_id)
        except ValueError as exc:
            return _refuse("RUN_ID_INVALID", str(exc))
        lock = folder / "state.lock"
        owned = self._acquire(lock)
        if isinstance(owned, Err):
            return owned
        token = owned.value
        try:
            current = self.load(run_id)
            if isinstance(current, Err):
                return current
            if current.value["checkpoint"]["state_sha256"] != expected_state_sha256:
                return _refuse(
                    "RUN_STATE_CONFLICT", "the stored state is not the one this save replaces"
                )
            prior = current.value["checkpoint"]
            prefix = self._event_suffix(folder, prior)
            if isinstance(prefix, Err):
                return prefix
            prior_events = prior["state"]["events"]
            next_events = snapshot.checkpoint["state"]["events"]
            if _json(prior_events) != _json(next_events[: len(prior_events)]):
                return _refuse("RUN_EVENTS_DIVERGED", "the new checkpoint changes prior events")
            temp = folder / f"state.{token}.tmp"
            temp.write_bytes(_json({"checkpoint": snapshot.checkpoint}))
            if self._owner(lock).get("token") != token:
                return _refuse("RUN_STATE_LOCK_LOST", f"{lock} no longer names this writer")
            os.replace(temp, folder / "state.json")
            return self._mirror_events(folder, snapshot)
        except OSError as exc:
            return _refuse("RUN_STATE_UNWRITABLE", str(exc))
        finally:
            self._release(lock, token)

    @staticmethod
    def _owner(lock: Path) -> dict[str, Any]:
        try:
            data = json.loads(lock.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}
        return data if isinstance(data, dict) else {}

    def _abandoned(self, lock: Path) -> bool:
        """Called only while holding the persistent OS guard."""
        owner = self._owner(lock)
        if owner.get("schema") == _LOCK_SCHEMA:
            # No v2 writer can still hold this guard. PID reuse and clock skew do not
            # prevent recovery of its retained metadata.
            return True
        now = time.time_ns()
        if owner.get("schema") != _LEGACY_LOCK_SCHEMA:
            # An unreadable or old-format (empty) marker: only its age can free it.
            try:
                return now - lock.stat().st_mtime_ns > self._lease_ns
            except OSError:
                return False
        expires = owner.get("lease_expires_ns")
        if type(expires) is int and now > expires:
            return True
        pid = owner.get("pid")
        return (
            owner.get("host") == socket.gethostname() and type(pid) is int and not _pid_alive(pid)
        )

    def _acquire(self, lock: Path) -> Result[str, Refusal]:
        guard = _guard_fd(lock)
        if isinstance(guard, Err):
            return guard
        token = secrets.token_hex(16)
        now = time.time_ns()
        record = {
            "schema": _LOCK_SCHEMA,
            "token": token,
            "host": socket.gethostname(),
            "pid": os.getpid(),
            "acquired_ns": now,
            "lease_expires_ns": now + self._lease_ns,
        }
        try:
            for _ in range(2):
                try:
                    with open(lock, "x", encoding="utf-8") as stream:
                        stream.write(json.dumps(record, sort_keys=True))
                    self._guards[token] = guard.value
                    return Ok(token)
                except FileExistsError:
                    if not self._abandoned(lock):
                        return _refuse("RUN_STATE_LOCKED", f"{lock} has a retained legacy owner")
                    try:
                        os.replace(lock, lock.with_name(f"state.lock.stale.{token}"))
                    except FileNotFoundError:
                        continue
                    except OSError as exc:
                        return _refuse("RUN_STATE_UNWRITABLE", str(exc))
                except OSError as exc:
                    return _refuse("RUN_STATE_UNWRITABLE", str(exc))
            return _refuse("RUN_STATE_LOCKED", f"{lock} was taken while recovering it")
        finally:
            if token not in self._guards:
                os.close(guard.value)

    def _release(self, lock: Path, token: str) -> None:
        fd = self._guards.pop(token, None)
        if fd is None:
            return
        try:
            if self._owner(lock).get("token") == token:
                lock.unlink(missing_ok=True)
        finally:
            os.close(fd)

    def _mirror_events(self, folder: Path, snapshot: LoopSnapshotV1) -> Result[str, Refusal]:
        return self._mirror_checkpoint(folder, snapshot.checkpoint)

    def _mirror_checkpoint(
        self, folder: Path, checkpoint: Mapping[str, Any]
    ) -> Result[str, Refusal]:
        """Make ``events.jsonl`` equal the canonical tape, appending only what is missing."""
        missing = self._event_suffix(folder, checkpoint)
        if isinstance(missing, Err):
            return missing
        path = folder / "events.jsonl"
        try:
            with open(path, "ab") as stream:
                stream.write(missing.value)
        except OSError as exc:
            return _refuse("RUN_EVENTS_UNWRITABLE", str(exc))
        return Ok(str(path))

    @staticmethod
    def _event_suffix(folder: Path, checkpoint: Mapping[str, Any]) -> Result[bytes, Refusal]:
        """Validate without publishing, including a torn final canonical line."""
        canonical = b"".join(_json(event) for event in checkpoint["state"]["events"])
        path = folder / "events.jsonl"
        try:
            held = path.read_bytes() if path.exists() else b""
        except OSError as exc:
            return _refuse("RUN_EVENTS_UNWRITABLE", str(exc))
        if not canonical.startswith(held):
            return _refuse("RUN_EVENTS_DIVERGED", "events.jsonl differs from the checkpoint prefix")
        return Ok(canonical[len(held) :])

    def raw_dir(self, run_id: str, round_id: int) -> str:
        return str(self._run(run_id) / "rounds" / str(round_id) / "raw")

    def write_raw(
        self, run_id: str, round_id: int, occurrence_id: str, raw: bytes
    ) -> Result[str, Refusal]:
        if _NAME.fullmatch(occurrence_id) is None:
            return _refuse("OCCURRENCE_ID_INVALID", f"{occurrence_id!r} is not a safe file name")
        return _write_once(Path(self.raw_dir(run_id, round_id)) / f"{occurrence_id}.txt", raw)

    def append(self, run_id: str, ledger: str, record: Mapping[str, Any]) -> Result[None, Refusal]:
        if ledger not in _LEDGERS:
            return _refuse("RUN_LEDGER_UNKNOWN", f"{ledger} is not an append-only ledger")
        try:
            with open(self._run(run_id) / ledger, "ab") as stream:
                stream.write(_json(dict(record)))
        except (OSError, ValueError) as exc:
            return _refuse("RUN_LEDGER_UNWRITABLE", str(exc))
        return Ok(None)

    def write_bundle(
        self, run_id: str, files: Mapping[str, Any]
    ) -> Result[tuple[str, ...], Refusal]:
        try:
            lock = self._run(run_id) / "state.lock"
        except ValueError as exc:
            return _refuse("RUN_ID_INVALID", str(exc))
        owned = self._acquire(lock)
        if isinstance(owned, Err):
            return owned
        try:
            return self._write_bundle_locked(run_id, files)
        finally:
            self._release(lock, owned.value)

    def _write_bundle_locked(
        self, run_id: str, files: Mapping[str, Any]
    ) -> Result[tuple[str, ...], Refusal]:
        # A writer that stopped after replacing state.json left the mirror short; finish it
        # from the stored checkpoint before the run is sealed.
        stored = self.load(run_id)
        if isinstance(stored, Err):
            return stored
        mirrored = self._mirror_checkpoint(self._run(run_id), stored.value["checkpoint"])
        if isinstance(mirrored, Err):
            return mirrored
        written = []
        for name, value in files.items():
            if name not in _BUNDLE:
                return _refuse("RUN_BUNDLE_UNKNOWN", f"{name} is not a bundle file")
            data = (
                b"".join(_json(row) for row in value) if name.endswith(".jsonl") else _json(value)
            )
            done = _write_once(self._run(run_id) / name, data)
            if isinstance(done, Err):
                return done
            written.append(done.value)
        return Ok(tuple(written))


__all__ = ["DEFAULT_LEASE_NS", "FileRunCustody"]

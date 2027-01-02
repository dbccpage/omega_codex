"""Run custody survives a writer killed at each write boundary.

Review finding (2026-11-17, anomalon 412505bf): ``state.lock`` was an empty marker,
so a writer killed while holding it stranded the run (``RUN_STATE_LOCKED`` forever);
and ``events.jsonl`` was checked by newline count only, so a rewritten event of the
same length survived a save.

Each crash test runs ``FileRunCustody.save`` in a child process that is killed with
``os._exit`` at one boundary. A second writer then resumes the way
``ResearchLoopUseCase._apply`` does (read ``state.json``, save the next snapshot over
it) and the test checks: bounded recovery, the events mirror equal to the canonical
tape with no duplicate line, the stale lock kept, and the raw reply and charge ledger
byte-identical.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import os
import socket
import subprocess
import sys
import textwrap
import time
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_woland.domain.researcher.models import LoopSnapshotV1
from omega_engine_woland.infrastructure.researcher.run_custody_store import (
    FileRunCustody,
    _json,
    _windows_pid_alive,
)

RUN = "crash_probe"


def _snapshot(n_events: int) -> LoopSnapshotV1:
    events = [{"sequence": i, "event": f"E{i}", "data": "x" * (i + 1)} for i in range(n_events)]
    return LoopSnapshotV1(
        checkpoint={"state_sha256": f"state-{n_events}", "state": {"events": events}},
        next_action={},
        spent={},
        terminal=None,
        output={},
    )


def _canonical(n_events: int) -> bytes:
    return b"".join(_json(e) for e in _snapshot(n_events).checkpoint["state"]["events"])


@pytest.fixture
def run(tmp_path: Path) -> tuple[Path, Path]:
    """A run with one save behind it, one raw reply and one charged occurrence."""
    custody = FileRunCustody(tmp_path)
    assert custody.create(RUN, {"run_id": RUN}, _snapshot(1)).is_ok
    assert custody.save(RUN, "state-1", _snapshot(2)).is_ok
    assert custody.write_raw(RUN, 1, "occ_1", b'{"raw": "reply"}').is_ok
    assert custody.append(RUN, "execution_occurrences.jsonl", {"occurrence_id": "occ_1"}).is_ok
    return tmp_path, custody._run(RUN)


def _evidence(folder: Path) -> dict[str, bytes]:
    return {
        "raw": (folder / "rounds" / "1" / "raw" / "occ_1.txt").read_bytes(),
        "charges": (folder / "execution_occurrences.jsonl").read_bytes(),
        "mission": (folder / "mission.json").read_bytes(),
    }


CHILD = textwrap.dedent(
    """
    import os, sys
    from pathlib import Path
    from omega_engine_woland.infrastructure.researcher import run_custody_store as store
    from omega_engine_woland.tests.researcher.test_run_custody_recovery import _snapshot

    boundary, root = sys.argv[1], Path(sys.argv[2])
    Custody = store.FileRunCustody

    def die(*_a, **_k):
        os._exit(9)

    if boundary == "after_lock":
        Custody.load = die
    elif boundary == "after_temp_write":
        store.os.replace = die
    elif boundary == "after_state_replace":
        Custody._mirror_events = die
    elif boundary == "mid_event_append":
        def torn(self, folder, checkpoint):
            line = store._json(checkpoint["state"]["events"][-1])
            with open(folder / "events.jsonl", "ab") as stream:
                stream.write(line[: len(line) // 2])
            os._exit(9)
        Custody._mirror_checkpoint = torn
    elif boundary == "before_lock_release":
        Custody._release = die
    Custody(root).save("crash_probe", "state-2", _snapshot(3))
    os._exit(0)
    """
)


def _crash(root: Path, boundary: str) -> None:
    done = subprocess.run(  # noqa: S603 - fixed interpreter and script
        [sys.executable, "-c", CHILD, boundary, str(root)],
        check=False,
        capture_output=True,
        timeout=120,
        env={**os.environ, "OMEGA_CREDENTIAL_DISCOVERY": "off"},
    )
    assert done.returncode == 9, done.stderr.decode(errors="replace")


@pytest.mark.parametrize(
    "boundary",
    [
        "after_lock",
        "after_temp_write",
        "after_state_replace",
        "mid_event_append",
        "before_lock_release",
    ],
)
def test_second_writer_recovers_after_crash(run: tuple[Path, Path], boundary: str) -> None:
    root, folder = run
    before = _evidence(folder)
    _crash(root, boundary)
    assert (folder / "state.lock").exists(), "the killed writer should leave its lock"

    custody = FileRunCustody(root)
    stored = custody.load(RUN).value["checkpoint"]["state_sha256"]
    published = stored == "state-3"
    # Only boundaries at or after the state replacement have published the new state.
    assert published is (
        boundary in {"after_state_replace", "mid_event_append", "before_lock_release"}
    )

    start = time.monotonic()
    resumed = custody.save(RUN, stored, _snapshot(4))
    assert resumed.is_ok, resumed
    assert time.monotonic() - start < 5

    assert (folder / "events.jsonl").read_bytes() == _canonical(4)
    assert (
        json.loads((folder / "state.json").read_text())["checkpoint"]["state_sha256"] == "state-4"
    )
    assert not (folder / "state.lock").exists()
    assert len(list(folder.glob("state.lock.stale.*"))) == 1
    assert _evidence(folder) == before


def test_bundle_finishes_a_short_mirror(run: tuple[Path, Path]) -> None:
    root, folder = run
    _crash(root, "after_state_replace")
    (folder / "state.lock").unlink()  # isolate the mirror repair from lock recovery
    assert FileRunCustody(root).write_bundle(RUN, {"summary.json": {"ok": True}}).is_ok
    assert (folder / "events.jsonl").read_bytes() == _canonical(3)


def test_live_writer_keeps_its_lock(run: tuple[Path, Path]) -> None:
    root, folder = run
    holder = FileRunCustody(root)
    token = holder._acquire(folder / "state.lock").value
    refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(3))
    assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"
    holder._release(folder / "state.lock", token)
    assert FileRunCustody(root).save(RUN, "state-2", _snapshot(3)).is_ok


def test_expired_lease_on_another_host_is_recovered(run: tuple[Path, Path]) -> None:
    root, folder = run
    (folder / "state.lock").write_text(
        json.dumps(
            {
                "schema": "omega.woland.run-state-lock.v1",
                "token": "elsewhere",
                "host": socket.gethostname() + "-other",
                "pid": 1,
                "acquired_ns": 0,
                "lease_expires_ns": 1,
            }
        )
    )
    assert FileRunCustody(root).save(RUN, "state-2", _snapshot(3)).is_ok


def test_unexpired_lease_on_another_host_is_respected(run: tuple[Path, Path]) -> None:
    root, folder = run
    far = time.time_ns() + 10**15
    (folder / "state.lock").write_text(
        json.dumps(
            {
                "schema": "omega.woland.run-state-lock.v1",
                "token": "elsewhere",
                "host": socket.gethostname() + "-other",
                "pid": 1,
                "acquired_ns": 0,
                "lease_expires_ns": far,
            }
        )
    )
    refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(3))
    assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"


def test_old_empty_marker_is_freed_only_by_age(run: tuple[Path, Path]) -> None:
    root, folder = run
    lock = folder / "state.lock"
    lock.write_text("")
    refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(3))
    assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"
    old = time.time() - 3600
    os.utime(lock, (old, old))
    assert FileRunCustody(root).save(RUN, "state-2", _snapshot(3)).is_ok


def test_writer_that_lost_its_lock_does_not_publish(run: tuple[Path, Path]) -> None:
    root, folder = run
    custody = FileRunCustody(root)
    real_write = Path.write_bytes

    def steal_after_temp(self: Path, data: bytes) -> int:
        written = real_write(self, data)
        if self.name.startswith("state.") and self.suffix == ".tmp":
            (folder / "state.lock").write_text(json.dumps({"token": "thief"}))
        return written

    Path.write_bytes = steal_after_temp  # type: ignore[method-assign]
    try:
        lost = custody.save(RUN, "state-2", _snapshot(3))
    finally:
        Path.write_bytes = real_write  # type: ignore[method-assign]
    assert lost.is_err and lost.unwrap_err().code == "RUN_STATE_LOCK_LOST"
    assert custody.load(RUN).value["checkpoint"]["state_sha256"] == "state-2"
    assert (folder / "state.lock").exists(), "the thief's lock is not released by the loser"


@pytest.mark.parametrize(
    "tamper",
    [
        lambda b: b.replace(b'"E0"', b'"F0"'),  # same length, same newline count
        lambda b: b.replace(b'"E1"', b'"FORGED"'),
        lambda b: b"\n".join(reversed(b.rstrip(b"\n").split(b"\n"))) + b"\n",
        lambda b: b + b'{"sequence": 9}\n',
        lambda b: b + b'{"not an event',
    ],
)
def test_differing_event_prefix_is_refused_not_rewritten(run: tuple[Path, Path], tamper) -> None:
    root, folder = run
    path = folder / "events.jsonl"
    path.write_bytes(tamper(path.read_bytes()))
    held = path.read_bytes()
    state_before = (folder / "state.json").read_bytes()
    refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(3))
    assert refused.is_err and refused.unwrap_err().code == "RUN_EVENTS_DIVERGED"
    assert path.read_bytes() == held
    assert (folder / "state.json").read_bytes() == state_before


PAUSED_WRITER = textwrap.dedent(
    """
    import os, sys
    from pathlib import Path
    from omega_engine_woland.infrastructure.researcher import run_custody_store as store
    from omega_engine_woland.tests.researcher.test_run_custody_recovery import _snapshot

    root, ready = Path(sys.argv[1]), Path(sys.argv[2])
    replace = os.replace
    def pause_at_publication(src, dst, *args, **kwargs):
        if Path(dst).name == "state.json":
            ready.write_text("ready")
            sys.stdin.readline()
        return replace(src, dst, *args, **kwargs)
    store.os.replace = pause_at_publication
    outcome = store.FileRunCustody(root, lease_ns=1).save("crash_probe", "state-2", _snapshot(3))
    if outcome.is_err:
        raise RuntimeError(str(outcome))
    """
)


def test_expired_live_writer_cannot_be_displaced_at_publication(run: tuple[Path, Path]) -> None:
    """A token check cannot fence a writer paused immediately before os.replace."""
    root, folder = run
    ready = root / "publication_ready"
    with subprocess.Popen(  # noqa: S603 - fixed interpreter and script
        [sys.executable, "-c", PAUSED_WRITER, str(root), str(ready)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        env={**os.environ, "OMEGA_CREDENTIAL_DISCOVERY": "off"},
    ) as writer:
        try:
            deadline = time.monotonic() + 10
            while not ready.exists() and writer.poll() is None and time.monotonic() < deadline:
                time.sleep(0.01)
            assert ready.exists(), "writer did not reach the publication boundary"
            refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(4))
            assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"
            assert FileRunCustody(root).load(RUN).value["checkpoint"]["state_sha256"] == "state-2"
        finally:
            _, errors = writer.communicate("\n", timeout=10)
        assert writer.returncode == 0, errors
    assert FileRunCustody(root).load(RUN).value["checkpoint"]["state_sha256"] == "state-3"
    assert (folder / "events.jsonl").read_bytes() == _canonical(3)


def test_bundle_cannot_publish_while_a_writer_owns_the_run(run: tuple[Path, Path]) -> None:
    root, folder = run
    holder = FileRunCustody(root)
    token = holder._acquire(folder / "state.lock").value
    before = (folder / "events.jsonl").read_bytes()
    try:
        refused = FileRunCustody(root).write_bundle(RUN, {"summary.json": {"ok": True}})
        assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"
        assert not (folder / "summary.json").exists()
        assert (folder / "events.jsonl").read_bytes() == before
    finally:
        holder._release(folder / "state.lock", token)


def test_create_obeys_the_same_run_lock(tmp_path: Path) -> None:
    holder = FileRunCustody(tmp_path)
    folder = holder._run(RUN)
    folder.mkdir(parents=True)
    token = holder._acquire(folder / "state.lock").value
    try:
        refused = FileRunCustody(tmp_path).create(RUN, {"run_id": RUN}, _snapshot(1))
        assert refused.is_err and refused.unwrap_err().code == "RUN_STATE_LOCKED"
        assert not (folder / "state.json").exists()
        assert not (folder / "mission.json").exists()
    finally:
        holder._release(folder / "state.lock", token)


def test_short_mirror_does_not_allow_checkpoint_history_to_shrink(run: tuple[Path, Path]) -> None:
    root, folder = run
    (folder / "events.jsonl").write_bytes(_canonical(1))
    state_before = (folder / "state.json").read_bytes()
    refused = FileRunCustody(root).save(RUN, "state-2", _snapshot(1))
    assert refused.is_err and refused.unwrap_err().code == "RUN_EVENTS_DIVERGED"
    assert (folder / "state.json").read_bytes() == state_before
    assert (folder / "events.jsonl").read_bytes() == _canonical(1)


@pytest.mark.parametrize("error,alive", [(5, True), (6, True), (87, False)])
def test_windows_process_query_failure_keeps_unknown_owner(monkeypatch, error, alive) -> None:
    """API-contract control on any host; this is not a Windows process execution."""
    import ctypes
    from ctypes import wintypes

    def open_process(*_args):
        return None

    def unused(*_args):
        raise AssertionError("a failed OpenProcess must not use a handle")

    kernel = SimpleNamespace(
        OpenProcess=open_process, GetExitCodeProcess=unused, CloseHandle=unused
    )
    monkeypatch.setattr(ctypes, "WinDLL", lambda *_a, **_k: kernel, raising=False)
    monkeypatch.setattr(ctypes, "get_last_error", lambda: error, raising=False)
    assert _windows_pid_alive(123) is alive
    assert kernel.OpenProcess.restype is wintypes.HANDLE
    assert kernel.OpenProcess.argtypes == [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]


@pytest.mark.parametrize(
    "query_ok,code,alive", [(True, 259, True), (True, 0, False), (False, 0, True)]
)
def test_windows_query_uses_pointer_sized_handle_and_closes_it(
    monkeypatch, query_ok, code, alive
) -> None:
    """Checks bindings and cleanup with an injected Win32 API contract."""
    import ctypes
    from ctypes import wintypes

    handle = 1 << 40
    closed = []

    def open_process(*_args):
        return handle

    def exit_code(received, output):
        assert received == handle
        output._obj.value = code
        return query_ok

    def close_handle(received):
        closed.append(received)
        return True

    kernel = SimpleNamespace(
        OpenProcess=open_process, GetExitCodeProcess=exit_code, CloseHandle=close_handle
    )
    monkeypatch.setattr(ctypes, "WinDLL", lambda *_a, **_k: kernel, raising=False)
    assert _windows_pid_alive(123) is alive
    assert kernel.OpenProcess.restype is wintypes.HANDLE
    assert kernel.GetExitCodeProcess.argtypes == [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
    assert closed == [handle]

import io
import threading
from pathlib import Path
from time import monotonic

from omega_engine_operating_system.adapters.rust_host import ffi


class _BoundedStdout(io.BytesIO):
    def readline(self, size=-1):
        assert 0 < size <= 33
        return super().readline(size)


class _BlockingStdin:
    def __init__(self):
        self.release = threading.Event()
        self.started = threading.Event()
        self.finished = threading.Event()
        self.writes = 0

    def write(self, data):
        self.writes += 1
        self.started.set()
        self.release.wait()
        self.finished.set()
        return len(data)

    def flush(self):
        pass

    def close(self):
        self.release.set()


class _FakeProcess:
    def __init__(self, stdout, stdin=None):
        self.stdin = stdin if stdin is not None else io.BytesIO()
        self.stdout = stdout
        self.stderr = io.BytesIO()
        self.killed = False

    def poll(self):
        return -9 if self.killed else None

    def kill(self):
        self.killed = True
        if isinstance(self.stdin, _BlockingStdin):
            self.stdin.release.set()

    def wait(self, timeout=None):
        return self.poll()


def test_stdout_overflow_poisons_and_kills(monkeypatch):
    stdout = _BoundedStdout(b"x" * 100 + b"\n")
    proc = _FakeProcess(stdout)
    monkeypatch.setattr(ffi.subprocess, "Popen", lambda *args, **kwargs: proc)
    worker = ffi._PersistentDaemonWorker(Path("daemon"), max_line_bytes=32)
    try:
        worker._stdout_thread.join(timeout=1.0)
        assert not worker._stdout_thread.is_alive()
        line, error = worker._stdout_queue.get(timeout=1.0)
        assert line is None
        assert isinstance(error, ValueError)
        assert worker._poisoned
        assert proc.killed
        assert not worker.is_alive()
        assert stdout.tell() == 33
    finally:
        worker.close()


def test_blocked_stdin_returns_host_timeout_without_retry(monkeypatch):
    stdin = _BlockingStdin()
    proc = _FakeProcess(io.BytesIO(), stdin)
    spawns = []

    def spawn(*args, **kwargs):
        spawns.append(proc)
        return proc

    # Inspect the refusal code without depending on the Result implementation.
    monkeypatch.setattr(ffi.subprocess, "Popen", spawn)
    monkeypatch.setattr(
        ffi, "_refuse", lambda code, message, **details: (code, details)
    )
    worker = ffi._PersistentDaemonWorker(Path("daemon"))
    try:
        started = monotonic()
        result = worker.execute(b"{}", timeout=0.05)
        elapsed = monotonic() - started
        assert result[0] == "HOST_TIMEOUT"
        assert elapsed < 1.0
        assert proc.killed
        assert worker._poisoned
        assert stdin.started.wait(timeout=1.0)
        assert stdin.finished.wait(timeout=1.0)
        assert stdin.writes == 1
        assert len(spawns) == 1
    finally:
        proc.kill()
        worker.close()

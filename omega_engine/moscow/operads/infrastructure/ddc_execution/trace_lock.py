"""Stable local OS locks; no stale-lock deletion or network-filesystem promise."""

import contextlib
import errno
import os
import threading
import time
from pathlib import Path

from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from .trace_files import guard_path

_THREADS: dict[str, threading.Lock] = {}
_GUARD = threading.Lock()
_OPEN: set[int] = set()


def _after_fork() -> None:
    global _GUARD, _THREADS, _OPEN
    for descriptor in _OPEN:
        try:
            os.close(descriptor)
        except OSError:
            continue
    _GUARD = threading.Lock()
    _THREADS = {}
    _OPEN = set()


if hasattr(os, "register_at_fork"):
    os.register_at_fork(after_in_child=_after_fork)


@contextlib.contextmanager
def trace_lock(root: Path, path: Path, timeout: float = 30.0):
    guard_path(root, path)
    deadline = time.monotonic() + timeout
    with _GUARD:
        local = _THREADS.setdefault(
            str(path.absolute()).casefold() if os.name == "nt" else str(path.absolute()),
            threading.Lock(),
        )
    if not local.acquire(timeout=max(0.0, deadline - time.monotonic())):
        raise TraceError("TRACE_LOCK_TIMEOUT", "Timed out acquiring trace thread lock")
    fd = None
    locked = False
    owner = os.getpid()
    try:
        fd = os.open(
            path,
            os.O_CREAT | os.O_RDWR | getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0),
            0o600,
        )
        os.set_inheritable(fd, False)
        guard_path(root, path)
        with _GUARD:
            _OPEN.add(fd)
        if os.fstat(fd).st_size == 0:
            os.write(fd, b"0")
            os.fsync(fd)
        while True:
            try:
                if os.name == "nt":
                    import msvcrt

                    os.lseek(fd, 0, os.SEEK_SET)
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                else:
                    import fcntl

                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                locked = True
                break
            except OSError as exc:
                if exc.errno not in (errno.EACCES, errno.EAGAIN, errno.EDEADLK, errno.EBUSY):
                    raise
                if time.monotonic() >= deadline:
                    raise TraceError(
                        "TRACE_LOCK_TIMEOUT", "Timed out acquiring trace process lock"
                    ) from exc
                time.sleep(min(0.01, max(0.0, deadline - time.monotonic())))
        yield
    finally:
        if os.getpid() == owner:
            if fd is not None:
                try:
                    if locked:
                        if os.name == "nt":
                            import msvcrt

                            os.lseek(fd, 0, os.SEEK_SET)
                            msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
                        else:
                            import fcntl

                            fcntl.flock(fd, fcntl.LOCK_UN)
                finally:
                    with _GUARD:
                        _OPEN.discard(fd)
                    os.close(fd)
            local.release()

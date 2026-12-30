"""Process memory cap for the Python AlephIR commands (infrastructure).

AuthorityEffect: None.

The same setting as the Rust ``aleph-ir`` binary: ``--max-memory SIZE``
anywhere on the command line, else ``ALEPH_IR_MAX_MEMORY``, else 2 GiB.
``SIZE`` needs a binary unit (``512M``, ``2G``, ``1.5G``, ``1T``) or is
``unlimited``; a bare number is refused so megabytes are never read as bytes.

How it bounds a run: a daemon thread samples this process's resident set
every 50 ms (``/proc/self/statm`` on Linux, ``K32GetProcessMemoryInfo`` on
Windows, the ``ru_maxrss`` peak elsewhere, which only over-counts). When it
passes the cap the thread interrupts the main thread; :func:`run_capped`
turns that, or a ``MemoryError``, into one ``memory-cap-exceeded`` refusal
envelope on stdout and exit code 11, the Rust refusal code. A single
allocation larger than the remaining room can still overshoot between two
samples; the cap is a run bound, not a per-allocation one.

The resolved cap is written back to ``ALEPH_IR_MAX_MEMORY`` so child
processes (the Rust engine, the replay verifier) apply the same number to
themselves. Child resident memory is not added to this process's count.
"""
from __future__ import annotations

import json
import os
import sys
import threading
import time
from typing import Callable

ENV_VAR = "ALEPH_IR_MAX_MEMORY"
FLAG = "--max-memory"
DEFAULT_MAX_MEMORY_BYTES = 2 << 30
MIN_MAX_MEMORY_BYTES = 64 << 20
REFUSAL_CODE = "memory-cap-exceeded"
REFUSED_EXIT = 11
SAMPLE_SECONDS = 0.05
_SHIFT = {"K": 10, "M": 20, "G": 30, "T": 40}


class CapError(ValueError):
    """A malformed or out-of-range cap setting (usage error)."""


def parse_size(raw: str) -> int | None:
    """Bytes for ``SIZE``, or ``None`` for ``unlimited``. Exact (no floats)."""
    s = raw.strip()
    if s.lower() == "unlimited":
        return None
    i = 0
    while i < len(s) and (s[i].isdigit() or s[i] == "."):
        i += 1
    num, unit = s[:i], s[i:].strip().upper()
    if not unit:
        raise CapError(f"{FLAG} {raw!r}: a unit is required (for example 512M, 2G, 1T, or unlimited)")
    if unit.endswith("IB"):
        unit = unit[:-2]
    elif unit.endswith("B"):
        unit = unit[:-1]
    if unit not in _SHIFT:
        raise CapError(f"{FLAG} {raw!r}: unknown unit (use K, M, G or T)")
    int_part, _, frac_part = num.partition(".")
    if (not int_part and not frac_part) or "." in frac_part or len(frac_part) > 6:
        raise CapError(f"{FLAG} {raw!r}: malformed number")
    if not (int_part or "0").isdigit() or (frac_part and not frac_part.isdigit()):
        raise CapError(f"{FLAG} {raw!r}: malformed number")
    unit_bytes = 1 << _SHIFT[unit]
    value = int(int_part or "0") * unit_bytes
    if frac_part:
        value += int(frac_part) * unit_bytes // (10 ** len(frac_part))
    if value >= 1 << 64:
        raise CapError(f"{FLAG} {raw!r}: too large")
    if value < MIN_MAX_MEMORY_BYTES:
        raise CapError(f"{FLAG} {raw!r}: below the minimum of {MIN_MAX_MEMORY_BYTES >> 20} MiB")
    return value


def resolve(argv: list[str], env: str | None) -> tuple[int | None, str]:
    """Strip ``--max-memory`` from ``argv`` in place; return (cap, source)."""
    found: str | None = None
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == FLAG or a.startswith(FLAG + "="):
            if found is not None:
                raise CapError(f"{FLAG} given twice")
            if a == FLAG:
                if i + 1 >= len(argv):
                    raise CapError(f"missing value for {FLAG}")
                found = argv[i + 1]
                del argv[i : i + 2]
            else:
                found = a.split("=", 1)[1]
                del argv[i]
            continue
        i += 1
    if found is not None:
        return parse_size(found), "flag"
    if env is not None and env.strip():
        try:
            return parse_size(env), "env"
        except CapError as e:
            raise CapError(f"{ENV_VAR}: {e}") from None
    return DEFAULT_MAX_MEMORY_BYTES, "default"


def current_rss_bytes() -> int | None:
    """Resident bytes of this process now (peak on platforms without a
    cheap current reading), or ``None`` if unavailable."""
    if sys.platform.startswith("linux"):
        try:
            with open("/proc/self/statm", "rb") as f:
                return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            return None
    if sys.platform == "win32":
        return _windows_working_set()
    try:
        import resource

        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return peak if sys.platform == "darwin" else peak * 1024
    except (ImportError, OSError):
        return None


def _windows_working_set() -> int | None:
    import ctypes
    from ctypes import wintypes

    class Counters(ctypes.Structure):
        _fields_ = [
            ("cb", wintypes.DWORD),
            ("PageFaultCount", wintypes.DWORD),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
            ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
            ("PagefileUsage", ctypes.c_size_t),
            ("PeakPagefileUsage", ctypes.c_size_t),
        ]

    c = Counters()
    c.cb = ctypes.sizeof(Counters)
    k32 = ctypes.WinDLL("kernel32")
    k32.GetCurrentProcess.restype = wintypes.HANDLE
    ok = k32.K32GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(c), c.cb)
    return int(c.WorkingSetSize) if ok else None


class _Watch:
    def __init__(self, cap: int) -> None:
        self.cap = cap
        self.tripped_at: int | None = None
        self.peak = 0
        self._stop = threading.Event()

    def start(self) -> None:
        threading.Thread(target=self._loop, name="aleph-ir-memory-cap", daemon=True).start()

    def stop(self) -> None:
        self._stop.set()

    def _loop(self) -> None:
        import _thread

        while not self._stop.wait(SAMPLE_SECONDS):
            rss = current_rss_bytes()
            if rss is None:
                return
            self.peak = max(self.peak, rss)
            if rss > self.cap and self.tripped_at is None:
                self.tripped_at = rss
                _thread.interrupt_main()
                return


def refusal_envelope(detail: str) -> dict:
    """Same shape as the Rust engine's refusal envelope."""
    return {
        "schema": "aleph_ir.engine_result/v1",
        "authority_effect": "None",
        "outcome": "refused",
        "payload": {"code": REFUSAL_CODE, "detail": detail},
    }


def _emit_refusal(detail: str) -> int:
    sys.stdout.write(json.dumps(refusal_envelope(detail), sort_keys=True) + "\n")
    sys.stdout.flush()
    return REFUSED_EXIT


def run_capped(
    main: Callable[[], object], argv: list[str] | None = None, *, keep_rc: bool = True
) -> int:
    """Resolve and apply the cap (stripping the flag from ``sys.argv``), run
    ``main``, and return its exit code, or 11 with a refusal envelope when
    the cap stops the run. A bad setting is a usage error (exit 2).
    ``keep_rc=False`` keeps the old behaviour of scripts whose ``__main__``
    called ``main()`` and ignored its return value (exit 0)."""
    args = sys.argv if argv is None else argv
    rest = args[1:]
    try:
        cap, source = resolve(rest, os.environ.get(ENV_VAR))
    except CapError as e:
        sys.stderr.write(f"usage: {e}\n")
        return 2
    args[1:] = rest
    os.environ[ENV_VAR] = "unlimited" if cap is None else f"{cap >> 10}K"
    watch = _Watch(cap) if cap is not None else None
    if watch is not None:
        watch.start()
    try:
        rc = main()
    except KeyboardInterrupt:
        if watch is None or watch.tripped_at is None:
            raise
        return _emit_refusal(
            f"resident memory reached {watch.tripped_at >> 20} MiB, past the {cap >> 20} MiB cap "
            f"({source}); raise it with {FLAG} or {ENV_VAR}"
        )
    except MemoryError:
        return _emit_refusal(
            f"allocation failed (MemoryError) under the {'unlimited' if cap is None else str(cap >> 20) + ' MiB'} cap; "
            f"raise it with {FLAG} or {ENV_VAR}"
        )
    finally:
        if watch is not None:
            watch.stop()
    if not keep_rc:
        return 0
    if isinstance(rc, bool) or rc is None:
        return 0 if rc in (None, False) else 1
    if isinstance(rc, int):
        return rc
    return 1

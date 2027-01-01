"""Bounded subprocess execution with finite output capture."""

from __future__ import annotations

import os
import signal
import subprocess
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from .review_contracts import MAX_CAPTURE_BYTES, BoundedProcessResult, ReviewRefusal


@dataclass(frozen=True, slots=True)
class BoundedProcessRequest:
    command: tuple[str, ...]
    cwd: Path
    env: Mapping[str, str]
    deadline: float
    max_capture_bytes: int = MAX_CAPTURE_BYTES


@dataclass(slots=True)
class _CaptureSession:
    stdout: bytearray
    stderr: bytearray
    overflow: threading.Event
    overflow_streams: list[str]
    readers: tuple[threading.Thread, threading.Thread]


@dataclass(slots=True)
class _CaptureSink:
    stream: object
    destination: bytearray
    label: str
    overflow: threading.Event
    overflow_streams: list[str]


def run_bounded_process(
    request: BoundedProcessRequest,
    *,
    clock: Callable[[], float] = time.monotonic,
) -> BoundedProcessResult:
    if request.max_capture_bytes != MAX_CAPTURE_BYTES:
        raise ReviewRefusal("CAPTURE_BOUND_REFUSED", "capture bound is not canonical")
    if request.deadline <= clock():
        return BoundedProcessResult(-1, "", "deadline elapsed before spawn", True)
    process = _spawn_bounded_process(request.command, cwd=request.cwd, env=request.env)
    capture = _start_capture(process)
    timed_out, termination_attempted = _wait_for_bounded_process(
        process, deadline=request.deadline, clock=clock, overflow=capture.overflow
    )
    return _finish_capture(
        process,
        capture,
        timed_out=timed_out,
        termination_attempted=termination_attempted,
    )


def _terminate_process_tree(process: subprocess.Popen[bytes]) -> None:
    if process.poll() is not None:
        return
    try:
        if os.name == "nt":
            taskkill = (
                Path(os.environ.get("SYSTEMROOT", r"C:\Windows"))
                / "System32"
                / "taskkill.exe"
            )
            if taskkill.is_file():
                subprocess.run(
                    [str(taskkill), "/PID", str(process.pid), "/T", "/F"],
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    check=False,
                    timeout=10,
                )
            if process.poll() is None:
                process.kill()
        else:
            os.killpg(process.pid, signal.SIGKILL)
    except (OSError, ProcessLookupError, subprocess.SubprocessError):
        try:
            process.kill()
        except OSError:
            pass


def _start_capture(process: subprocess.Popen[bytes]) -> _CaptureSession:
    stdout_buffer = bytearray()
    stderr_buffer = bytearray()
    overflow = threading.Event()
    overflow_streams: list[str] = []
    if process.stdout is None or process.stderr is None:
        raise RuntimeError("Process stdout/stderr cannot be None")
    sinks = (
        _CaptureSink(process.stdout, stdout_buffer, "stdout", overflow, overflow_streams),
        _CaptureSink(process.stderr, stderr_buffer, "stderr", overflow, overflow_streams),
    )
    readers = (
        threading.Thread(target=_read_bounded_stream, args=(sinks[0],), daemon=True),
        threading.Thread(target=_read_bounded_stream, args=(sinks[1],), daemon=True),
    )
    for reader in readers:
        reader.start()
    return _CaptureSession(stdout_buffer, stderr_buffer, overflow, overflow_streams, readers)


def _finish_capture(
    process: subprocess.Popen[bytes],
    capture: _CaptureSession,
    *,
    timed_out: bool,
    termination_attempted: bool,
) -> BoundedProcessResult:
    for reader in capture.readers:
        reader.join(timeout=5)
    assert process.stdout is not None and process.stderr is not None
    process.stdout.close()
    process.stderr.close()
    return BoundedProcessResult(
        returncode=process.returncode if process.returncode is not None else -1,
        stdout=_decode_child_output(capture.stdout),
        stderr=_decode_child_output(capture.stderr),
        timed_out=timed_out,
        overflow_stream=",".join(sorted(set(capture.overflow_streams))) or None,
        termination_attempted=termination_attempted,
    )


def _spawn_bounded_process(
    command: Sequence[str], *, cwd: Path, env: Mapping[str, str]
) -> subprocess.Popen[bytes]:
    creationflags = 0
    popen_kwargs: dict[str, object] = {}
    if os.name == "nt":
        creationflags = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
    else:
        popen_kwargs["start_new_session"] = True
    return subprocess.Popen(
        list(command), cwd=str(cwd), env=dict(env), stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        creationflags=creationflags, **popen_kwargs,
    )


def _read_bounded_stream(sink: _CaptureSink) -> None:
    if not hasattr(sink.stream, "read"):
        raise RuntimeError(f"Stream {sink.label} missing read method")
    while chunk := sink.stream.read(65_536):  # type: ignore[union-attr]
        available = MAX_CAPTURE_BYTES - len(sink.destination)
        sink.destination.extend(chunk[: max(0, available)])
        if len(chunk) > available:
            sink.overflow_streams.append(sink.label)
            sink.overflow.set()
            return


def _wait_for_bounded_process(
    process: subprocess.Popen[bytes],
    *,
    deadline: float,
    clock: Callable[[], float],
    overflow: threading.Event,
) -> tuple[bool, bool]:
    timed_out = False
    termination_attempted = False
    while process.poll() is None:
        remaining = deadline - clock()
        if overflow.is_set() or remaining <= 0:
            timed_out = remaining <= 0 and not overflow.is_set()
            termination_attempted = True
            _terminate_process_tree(process)
            break
        try:
            process.wait(timeout=min(0.05, remaining))
        except subprocess.TimeoutExpired:
            continue
    if overflow.is_set() and not termination_attempted:
        termination_attempted = True
        _terminate_process_tree(process)
    try:
        process.wait(timeout=10)
    except subprocess.TimeoutExpired:
        termination_attempted = True
        _terminate_process_tree(process)
        process.wait(timeout=10)
    return timed_out, termination_attempted


def _decode_child_output(buffer: bytearray) -> str:
    try:
        return buffer.decode("utf-8", errors="strict")
    except UnicodeDecodeError as error:
        raise ReviewRefusal("NON_UTF8_CHILD_OUTPUT", str(error)) from error

"""Tests for LocalProcessSandbox keyed HMAC channel and active process limit configuration."""

from __future__ import annotations

from omega_engine_operating_system.adapters.rust_host.ffi import RustSandboxHost
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.ports.process_sandbox import SandboxOutcomeKind
from omega_engine_pfp.infrastructure.sandbox.local_process_sandbox import LocalProcessSandbox


def test_sandbox_passes_active_process_limit_and_secret_key_to_host(monkeypatch):
    calls = []

    def execute(host, config, *, observe_resources=False):
        calls.append(config)
        return Ok({
            "outcome": "Completed",
            "detail": {
                "exit_code": 0,
                "stdout": "@@RESULT@@aabb body",
                "stderr": "",
                "duration_ms": 10,
                "peak_memory_bytes": 1024,
            },
        })

    monkeypatch.setattr(RustSandboxHost, "execute", execute)
    sandbox = LocalProcessSandbox()
    result = sandbox.execute(
        ["echo", "hi"],
        active_process_limit=4,
        secret_key="deadbeef",
    )
    assert result.is_success
    assert len(calls) == 1
    assert calls[0]["active_process_limit"] == 4
    assert calls[0]["secret_key"] == "deadbeef"


def test_sandbox_rejects_non_positive_active_process_limit():
    sandbox = LocalProcessSandbox()
    res1 = sandbox.execute(["echo", "hi"], active_process_limit=0)
    assert res1.outcome == SandboxOutcomeKind.LAUNCH_REFUSED
    assert "Active process limit must be a positive integer" in (res1.detail or "")

    res2 = sandbox.execute(["echo", "hi"], active_process_limit=-5)
    assert res2.outcome == SandboxOutcomeKind.LAUNCH_REFUSED

    res3 = sandbox.execute(["echo", "hi"], active_process_limit="five")  # type: ignore
    assert res3.outcome == SandboxOutcomeKind.LAUNCH_REFUSED


def test_sandbox_rejects_empty_or_non_string_secret_key():
    sandbox = LocalProcessSandbox()
    res1 = sandbox.execute(["echo", "hi"], secret_key="")
    assert res1.outcome == SandboxOutcomeKind.LAUNCH_REFUSED
    assert "Secret key must be a non-empty string" in (res1.detail or "")

    res2 = sandbox.execute(["echo", "hi"], secret_key=12345)  # type: ignore
    assert res2.outcome == SandboxOutcomeKind.LAUNCH_REFUSED


def test_sandbox_parses_tampered_result_refused_outcome(monkeypatch):
    monkeypatch.setattr(
        RustSandboxHost,
        "execute",
        lambda host, config, **kwargs: Ok({
            "outcome": "TamperedResultRefused",
            "detail": "TAMPERED_RESULT_REFUSED: 1 forged line(s) detected",
        }),
    )
    sandbox = LocalProcessSandbox()
    result = sandbox.execute(["malicious_eval"], secret_key="deadbeef")
    assert result.outcome == SandboxOutcomeKind.TAMPERED_RESULT_REFUSED
    assert result.detail == "TAMPERED_RESULT_REFUSED: 1 forged line(s) detected"
    assert not result.is_success


def test_sandbox_parses_process_limit_exceeded_outcome(monkeypatch):
    monkeypatch.setattr(
        RustSandboxHost,
        "execute",
        lambda host, config, **kwargs: Ok({
            "outcome": "ProcessLimitExceeded",
        }),
    )
    sandbox = LocalProcessSandbox()
    result = sandbox.execute(["fork_bomb"], active_process_limit=1)
    assert result.outcome == SandboxOutcomeKind.PROCESS_LIMIT_EXCEEDED
    assert not result.is_success


def test_keyed_channel_never_claims_authenticated_verdict():
    """A valid HMAC shows framing integrity only; the child holds the key."""
    from omega_engine_pfp.domain.ports.process_sandbox import SandboxExecutionResult

    result = SandboxExecutionResult(outcome=SandboxOutcomeKind.COMPLETED, exit_code=0)
    assert result.verdict_authenticated is False

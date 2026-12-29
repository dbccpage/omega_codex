"""Real native gate controls; no provider or human admission is exercised."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.infrastructure.estates.oewas_native_anti_skill import (
    load_native_anti_skill_gate,
)
from omega_engine.moscow.operads.domain.anti_skills.anti_skill_v2 import (
    AntiSkillSubjectV1,
)


def _binary() -> Path:
    return Path(os.environ["OMEGA_SYMBOL_GAME_HOST"])


def _gate():
    binary = _binary()
    return load_native_anti_skill_gate(
        binary, hashlib.sha256(binary.read_bytes()).hexdigest()
    ).unwrap()


def _subject(**changes):
    fields = dict(
        claim_scope=("candidate_result",),
        evidence_scope=("task:native-control", "request:sha256:" + "a" * 64),
        producer_identity="woland.control",
        verifier_identity="native.checker",
        claim_mode="PROPOSAL",
        requested_effect="NONE",
        nonclaims=("Finite detector control; no authority.",),
    )
    fields.update(changes)
    return AntiSkillSubjectV1(**fields)


def test_actual_native_gate_clears_scoped_proposal_and_detects_self_certification():
    gate = _gate()
    subject = _subject()
    clear = gate.evaluate("PRE_DISPATCH", subject.to_dict()).unwrap()
    assert clear.disposition == "CLEAR"
    assert clear.subject_id == subject.subject_id
    assert clear.registry_id == gate.snapshot.registry_id
    assert clear.authority_effect == "None"
    detected = gate.evaluate(
        "PRE_SEAL",
        _subject(claim_mode="SELF_CERTIFIED", verifier_identity="woland.control").to_dict(),
    ).unwrap()
    assert detected.disposition == "REFUSE"
    assert detected.hit_ids
    assert gate.probe("unused").connected


def test_actual_native_bounded_evidence_overclaim_keeps_hold_hit():
    detected = _gate().evaluate("PRE_SEAL", _subject(claim_mode="UNRESTRICTED").to_dict()).unwrap()
    assert detected.disposition == "HOLD"
    assert len(detected.hit_ids) == 1


def test_missing_changed_and_unpinned_native_binary_refuse(tmp_path):
    assert load_native_anti_skill_gate(tmp_path / "missing.exe", "a" * 64).is_err
    assert load_native_anti_skill_gate(_binary(), "a" * 64).is_err
    assert load_native_anti_skill_gate(_binary(), "").is_err


def test_binary_change_after_snapshot_refuses_before_native_call(tmp_path, monkeypatch):
    copied = tmp_path / "host.exe"
    copied.write_bytes(_binary().read_bytes())
    gate = load_native_anti_skill_gate(
        copied, hashlib.sha256(copied.read_bytes()).hexdigest()
    ).unwrap()
    with copied.open("ab") as stream:
        stream.write(b"changed deployment")

    def forbidden(*args, **kwargs):
        raise AssertionError("changed binary reached host")

    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime", forbidden)
    assert gate.evaluate("PRE_DISPATCH", _subject().to_dict()).is_err


@pytest.mark.parametrize(
    "change",
    [
        {"claim_scope": ("unknown_scope",)},
        {"claim_scope": ("candidate_result", "unknown_scope")},
    ],
)
def test_no_clear_for_partial_or_unknown_native_profile_scope(change):
    decision = _gate().evaluate("PRE_SEAL", _subject(**change).to_dict()).unwrap()
    assert decision.disposition == "HOLD"
    assert not decision.hit_ids


@pytest.mark.parametrize(
    "scope",
    [
        ("request:sha256:" + "a" * 64,),
        ("task:native-control",),
        ("task:native-control", "task:another", "request:sha256:" + "a" * 64),
        ("task:native-control", "request:sha256:" + "a" * 64, "request:sha256:" + "b" * 64),
    ],
)
def test_native_adapter_requires_exact_task_and_request_tags(scope):
    assert _gate().evaluate("PRE_DISPATCH", _subject(evidence_scope=scope).to_dict()).is_err


def test_native_adapter_recomputes_subject_identity_and_rejects_unknown_fields():
    gate = _gate()
    changed = _subject().to_dict()
    changed["nonclaims"] = ["mutated after identity"]
    assert gate.evaluate("PRE_DISPATCH", changed).is_err
    changed = _subject().to_dict()
    changed["unrecognized"] = True
    assert gate.evaluate("PRE_DISPATCH", changed).is_err
    assert gate.evaluate("UNRECOGNIZED_STAGE", _subject().to_dict()).is_err


@pytest.mark.parametrize(
    "field,value",
    [
        ("task_key", "another-task"),
        ("stage", "PRE_SEAL"),
        ("subject_id", "sha256:" + "b" * 64),
        ("subject_raw_sha256", "sha256:" + "c" * 64),
        ("registry_id", "sha256:" + "d" * 64),
        ("activation_profile_digest", "sha256:" + "e" * 64),
        ("implementation_digest", "sha256:" + "f" * 64),
        ("receipt_id", "sha256:" + "0" * 64),
        ("authority_effect", "ADMIT"),
        ("can_authorize", True),
        ("unknown_field", "injected"),
    ],
)
def test_actual_native_response_tampering_is_refused(monkeypatch, field, value):
    gate = _gate()
    original = RustSymbolGameHost.invoke_runtime

    def tampered(host, action, payload):
        outcome = original(host, action, payload)
        wire = json.loads(json.dumps(outcome.unwrap()))
        decision = wire["result"]
        decision[field] = value
        if field != "receipt_id":
            body = {k: v for k, v in decision.items() if k != "receipt_id"}
            raw = json.dumps(
                body, sort_keys=True, separators=(",", ":"), ensure_ascii=False
            ).encode("utf-8")
            decision["receipt_id"] = "sha256:" + hashlib.sha256(raw).hexdigest()
        return Ok(wire)

    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime", tampered)
    assert gate.evaluate("PRE_DISPATCH", _subject().to_dict()).is_err


def test_actual_native_receipt_replay_cannot_clear_a_changed_task(monkeypatch):
    gate = _gate()
    captured = []
    original = RustSymbolGameHost.invoke_runtime

    def capture(host, action, payload):
        outcome = original(host, action, payload)
        captured.append(outcome)
        return outcome

    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime", capture)
    assert gate.evaluate("PRE_DISPATCH", _subject().to_dict()).unwrap().disposition == "CLEAR"
    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime", lambda *args: captured[0])
    changed = _subject(evidence_scope=("task:another-task", "request:sha256:" + "a" * 64))
    assert gate.evaluate("PRE_DISPATCH", changed.to_dict()).is_err

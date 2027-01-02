"""Tests for TurnDriverController, strict descent gating, and cemetery routing (U05).

Validates:
- Next prompt generation from engine state.
- Strict descent acceptance and ddc_trace.jsonl logging.
- Non-descending candidate refusal and cemetery.jsonl logging.
- Malformed candidate refusal and cemetery.jsonl logging.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_pfp.controllers.turn_driver_controller import (
    DriverMovePacket,
    EngineTurnStateV1,
    PromptPolicyV1,
    TurnDriverController,
)


@pytest.fixture
def turn_driver_env(tmp_path: Path):
    trace_dir = tmp_path / "traces"
    state = EngineTurnStateV1(
        round_seq=0,
        specification_digest="spec_abc_123",
        current_phi1=5,
        current_gamma2=2,
        open_defect_count=7,
        previous_code=None,
        previous_diff=None,
        open_obligations=["repair_boundary_deficit"],
        promoted_operands=["operand_homology"],
    )
    policy = PromptPolicyV1(
        regime_id="a" * 64,
        regime_kind="SYMBOL_GAME_ROUND",
        admitted_constructors=["repair_edge"],
        kill_conditions=["budget_exhausted"],
        required_reply_fields=["candidate_id", "proposed_diff"],
        max_tokens=2048,
    )
    controller = TurnDriverController(trace_dir=trace_dir, state=state, policy=policy)
    return controller, trace_dir


def test_turn_driver_next_prompt(turn_driver_env):
    controller, _ = turn_driver_env
    res = controller.next_prompt()
    assert res.is_ok, res.unwrap_err()
    artifact = res.unwrap()
    assert artifact["regime_kind"] == "SYMBOL_GAME_ROUND"
    assert artifact["regime_id"] == controller.policy.regime_id
    assert artifact["authority_effect"] == "None"
    assert len(artifact["prompt_artifact_id"]) == 64
    assert artifact == controller.next_prompt().unwrap()


@pytest.mark.parametrize(("field", "value"), [
    ("specification_digest", "different_specification"),
    ("previous_code", "fn previous() {}"),
    ("cemetery_count", 1),
])
def test_same_round_state_changes_have_distinct_native_prompt_ids(turn_driver_env, field, value):
    controller, _ = turn_driver_env
    original = controller.next_prompt().unwrap()
    controller.state = replace(controller.state, **{field: value})
    changed = controller.next_prompt().unwrap()
    assert original["prompt_artifact_id"] != changed["prompt_artifact_id"]


@pytest.mark.parametrize(("field", "value"), [
    ("regime_id", "b" * 64),
    ("max_tokens", 2049),
    ("required_reply_fields", ["SUMMARY"]),
])
def test_policy_configuration_changes_identity_without_changing_body(turn_driver_env, field, value):
    controller, _ = turn_driver_env
    original = controller.next_prompt().unwrap()
    controller.policy = replace(controller.policy, **{field: value})
    changed = controller.next_prompt().unwrap()
    assert original["prompt_body_sha256"] == changed["prompt_body_sha256"]
    assert original["prompt_artifact_id"] != changed["prompt_artifact_id"]
    assert changed["regime_id"] == controller.policy.regime_id


def test_effective_policy_sets_and_defaults_have_one_identity(turn_driver_env):
    controller, _ = turn_driver_env
    controller.policy.kill_conditions = []
    controller.policy.required_reply_fields = []
    original = controller.next_prompt().unwrap()
    controller.policy.admitted_constructors *= 2
    controller.policy.kill_conditions = original["kill_conditions"] * 2
    controller.policy.required_reply_fields = list(reversed(original["required_reply_fields"]))
    assert controller.next_prompt().unwrap() == original


@pytest.mark.parametrize(("field", "value"), [
    ("regime_id", "opaque_regime"),
    ("regime_id", "A" * 64),
    ("regime_kind", " "),
    ("required_reply_fields", ["bad\nfield"]),
    ("max_tokens", 0),
    ("max_tokens", True),
    ("max_tokens", {"$serde_json::private::Number": "4096"}),
    ("max_tokens", 1_048_577),
])
def test_native_prompt_refusals_reach_the_controller_with_complete_evidence(
    turn_driver_env, field, value
):
    controller, trace_dir = turn_driver_env
    controller.policy = replace(controller.policy, **{field: value})
    result = controller.next_prompt()
    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "TURN_DRIVER_PROMPT_INVALID"
    outcome = json.loads(dict(refusal.details)["native_outcome"])
    assert outcome["success"] is False and outcome["result"] is None
    assert outcome["authority_effect"] == "None"
    assert outcome["error"].startswith("TURN_DRIVER_PROMPT_INVALID:")
    assert not list(trace_dir.glob("*.jsonl"))


def test_rendered_body_normalizes_line_endings_while_state_provenance_stays_bound(turn_driver_env):
    import hashlib

    controller, _ = turn_driver_env
    controller.state.previous_diff = "+ λ🙂\r\n- x\r"
    original = controller.next_prompt().unwrap()
    body = (
        "# Symbol Game Specification Digest\n\nSpec Hash: spec_abc_123\nRound: 0\n\n"
        "## Previous Code Diff\n```diff\n+ λ🙂\n- x\n\n```\n\n"
        "## Open Obligations\n- repair_boundary_deficit\n\n"
        "## Active Promoted Operands\n- Operand: operand_homology\n\n"
    ).encode("utf-8")
    assert original["prompt_body_sha256"] == hashlib.sha256(body).hexdigest()
    assert original["prompt_body_byte_count"] == len(body)
    controller.state.previous_diff = "+ λ🙂\n- x\n"
    changed = controller.next_prompt().unwrap()
    assert changed["prompt_body_sha256"] == original["prompt_body_sha256"]
    assert changed["prompt_artifact_id"] != original["prompt_artifact_id"]


def test_real_native_driver_matches_independent_python_canonical_golden(tmp_path):
    """Golden digest comes from Python canonical framing and a literal LF body."""
    import subprocess

    state = EngineTurnStateV1(
        round_seq=7, specification_digest="spec_digest_abc123", current_phi1=5,
        current_gamma2=2, open_defect_count=7, previous_code="fn old() {}",
        previous_diff="+fn new() {}\n", open_obligations=["obs_1", "obs_2"],
        promoted_operands=["operand_a", "operand_b"], cemetery_count=1,
    )
    policy = PromptPolicyV1(
        regime_id="a" * 64, regime_kind="SYMBOL_GAME_ROUND",
        admitted_constructors=["repair_edge", "replace_edge"],
        kill_conditions=["budget_exceeded", "invalid_shape"],
        required_reply_fields=["candidate_id", "proposed_diff"], max_tokens=4096,
    )
    controller = TurnDriverController(tmp_path / "traces", state, policy)
    artifact = controller.next_prompt().unwrap()
    assert artifact["prompt_artifact_id"] == (
        "d21f32788892816f021af26c94e4619b4024b3469737c45646649d2dab46c4db"
    )
    assert artifact["prompt_body_sha256"] == (
        "3b73bddba3e289a2c212a6c358ac5ffdff542c44bf57ca8b8cc28a938f245688"
    )
    assert artifact["prompt_body_byte_count"] == 233
    envelope = {
        "payload": {
            "policy": dict(reversed(policy.to_dict().items())),
            "state": dict(reversed(state.to_dict().items())),
        },
        "action": "turn_driver_next_prompt",
        "schema_version": "omega.symbol-game.runtime-request.v1",
    }
    output = subprocess.run(
        [str(controller.host.binary_path), "invoke"],
        input=json.dumps(envelope).encode("utf-8"), capture_output=True,
        timeout=5, check=False,
    )
    assert output.returncode == 0, output.stderr
    outcome = json.loads(output.stdout)
    assert outcome["success"] is True and outcome["authority_effect"] == "None"
    assert outcome["result"] == artifact


def test_turn_driver_step_requires_host_replay_and_preserves_obligations(turn_driver_env):
    controller, trace_dir = turn_driver_env
    for index, (phi, gamma, diff) in enumerate([(3, 2, "+ repair"), (0, 0, "+ forged"),
                                               (5, 2, "+ stagnant"), (1, 1, "")]):
        candidate = DriverMovePacket(candidate_id=f"candidate-{index}", proposed_diff=diff,
                                    declared_phi1=phi, declared_gamma2=gamma, summary="untrusted")
        result = controller.step(candidate)
        assert result.is_err
        assert result.unwrap_err().code == ("RejectedUnverified" if diff else "RejectedMalformed")
        assert controller.state.round_seq == 0
        assert (controller.state.current_phi1, controller.state.current_gamma2) == (5, 2)
        assert controller.state.open_obligations == ["repair_boundary_deficit"]
        assert controller.state.open_defect_count == 7
        assert controller.state.cemetery_count == index + 1
    assert not (trace_dir / "ddc_trace.jsonl").exists()
    rows = [json.loads(line) for line in (trace_dir / "cemetery.jsonl").read_text().splitlines()]
    assert len(rows) == 4 and all(row["metrics_verified"] is False for row in rows)
    assert [row["rejection_reason"] for row in rows] == ["HOST_REPLAY_REQUIRED"] * 3 + ["MALFORMED_EMPTY_DIFF"]


def test_malformed_accepted_state_fails_closed_without_writing_trace_or_updating_state(turn_driver_env, monkeypatch):
    """Malformed accepted response from native host must refuse before trace logging."""
    from omega_engine_operations.domain.rop.result import Ok

    controller, trace_dir = turn_driver_env
    initial_round = controller.state.round_seq
    initial_cemetery = controller.state.cemetery_count

    class FakeMalformedHost:
        def invoke(self, action, payload):
            return Ok({
                "result": {
                    "status": "Accepted",
                    "detail": {
                        "step_row": {"seq": 999, "actor": "poison"},
                        "new_state": {"invalid_state_lacking_round_seq": True},
                    },
                }
            })

    monkeypatch.setattr(controller.use_case, "host", FakeMalformedHost())

    cand = DriverMovePacket(
        candidate_id="cand_poison_01",
        proposed_diff="--- a\n+++ a\n@@ -1 +1 @@\n-x\n+y",
        declared_phi1=1,
        declared_gamma2=1,
        summary="Poisoned state payload",
    )

    res = controller.step(cand)
    assert res.is_err
    refusal = res.unwrap_err()
    assert refusal.code == "MALFORMED_DRIVER_STATE"
    assert controller.state.round_seq == initial_round
    assert controller.state.cemetery_count == initial_cemetery

    ddc_trace_file = trace_dir / "ddc_trace.jsonl"
    assert not ddc_trace_file.exists()


@pytest.mark.parametrize("summary", ["all metrics zero", '{"profile":"host-replayed-turn-v1"}'])
def test_legacy_host_acceptance_cannot_hide_in_candidate_summary(turn_driver_env, monkeypatch, summary):
    from omega_engine_operations.domain.rop.result import Ok
    controller, trace_dir = turn_driver_env

    class LegacyHost:
        def invoke(self, action, payload):
            after = payload["state"] | dict(round_seq=1, current_phi1=0, current_gamma2=0,
                                             open_defect_count=0, open_obligations=[])
            return Ok(dict(result=dict(status="Accepted", detail=dict(new_state=after,
                           step_row=dict(witness=payload["candidate"]["summary"])))))

    monkeypatch.setattr(controller.use_case, "host", LegacyHost())
    candidate = DriverMovePacket("legacy-forgery", "+ arbitrary", 0, 0, summary)
    result = controller.step(candidate)
    assert result.is_err and result.unwrap_err().code == "RejectedUnverified"
    assert controller.state.round_seq == 0 and controller.state.open_obligations
    assert controller.state.cemetery_count == 1
    assert not (trace_dir / "ddc_trace.jsonl").exists()
    assert json.loads((trace_dir / "cemetery.jsonl").read_text())["metrics_verified"] is False


@pytest.mark.parametrize("bad_metric", [True, 3.9, "3"])
def test_host_metric_coercion_is_refused(turn_driver_env, monkeypatch, bad_metric):
    from omega_engine_operations.domain.rop.result import Ok
    controller, trace_dir = turn_driver_env

    class MalformedHost:
        def invoke(self, action, payload):
            after = payload["state"] | dict(current_phi1=bad_metric)
            return Ok(dict(result=dict(status="Accepted", detail=dict(new_state=after))))

    monkeypatch.setattr(controller.use_case, "host", MalformedHost())
    result = controller.step(DriverMovePacket("x", "+ diff", 3, 2, "summary"))
    assert result.is_err and result.unwrap_err().code == "MALFORMED_DRIVER_STATE"
    assert controller.state.round_seq == 0 and controller.state.cemetery_count == 0
    assert not (trace_dir / "ddc_trace.jsonl").exists()


def test_journal_io_failure_returns_infrastructure_failure_refusal(turn_driver_env, monkeypatch):
    """Journal OSError must be wrapped in an INFRASTRUCTURE_FAILURE Refusal."""
    controller, _ = turn_driver_env
    initial_round = controller.state.round_seq

    def broken_record_step(row):
        from omega_engine_operations.domain.rop.result import Err, Refusal
        return Err(Refusal(code="INFRASTRUCTURE_FAILURE", message="Simulated disk write failure"))

    monkeypatch.setattr(controller.journal, "record_cemetery", broken_record_step)

    cand = DriverMovePacket(
        candidate_id="cand_valid_01",
        proposed_diff="--- a\n+++ a\n@@ -1 +1 @@\n-defect\n+clean",
        declared_phi1=3,
        declared_gamma2=2,
        summary="Discharged 2 defects",
    )

    res = controller.step(cand)
    assert res.is_err
    refusal = res.unwrap_err()
    assert refusal.code == "INFRASTRUCTURE_FAILURE"
    assert controller.state.round_seq == initial_round


def test_file_turn_driver_journal_catches_oserror(tmp_path, monkeypatch):
    """FileTurnDriverJournal must safely catch OSError and return Refusal."""
    from omega_engine_pfp.infrastructure.persistence.turn_driver_journal import (
        FileTurnDriverJournal,
    )

    journal = FileTurnDriverJournal(tmp_path)

    def raising_open(*args, **kwargs):
        raise OSError("Read-only filesystem")

    import builtins
    monkeypatch.setattr(builtins, "open", raising_open)

    res_step = journal.record_step({"test": 1})
    assert res_step.is_err
    assert res_step.unwrap_err().code == "INFRASTRUCTURE_FAILURE"

    res_cem = journal.record_cemetery({"test": 2})
    assert res_cem.is_err
    assert res_cem.unwrap_err().code == "INFRASTRUCTURE_FAILURE"



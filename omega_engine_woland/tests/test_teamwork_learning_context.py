"""Offline PFP controls; host custody is checked by the native readback tests."""

import json

import pytest

from omega_engine_woland.tests.test_teamwork_routing import new_run, until_role
from omega_engine_woland.use_cases.teamwork import TeamworkDdcProgram, TeamworkRun, next_action
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn


@pytest.mark.parametrize("status,known,unknown,cost", [
    ("KNOWN_COST", 2, 0, "0.00125"),
    ("UNKNOWN_COST", 1, 1, "0.00075"),
    ("UNOBSERVED", 0, 0, "0"),
])
def test_learning_receives_observed_billing_scope_in_its_bound_pfp_input(status, known, unknown, cost):
    run = until_role(new_run(run_id="learning-context"), "bezdomny")
    original = next_action(run)
    old_turn = prepare_teamwork_turn(original)
    facts = {
        "observations_sha256": "a" * 64, "observation_count": len(run.observations) - 1,
        "executor": "ide" if status == "UNOBSERVED" else "openrouter",
        "provider_attempt_count": known + unknown, "known_cost_attempt_count": known,
        "unknown_cost_attempt_count": unknown, "known_cost_usd": cost, "billing_status": status,
        "stopped_status": "blocked" if unknown else "", "stopped_reason": "UNKNOWN_COST" if unknown else "",
    }
    program = TeamworkDdcProgram.model_validate({**original.ddc_program.model_dump(mode="json"),
        "host_observation": facts})
    stored = run.observations[-1].model_copy(update={"ddc_program": program})
    changed = run.model_copy(update={"observations": (*run.observations[:-1], stored)})
    action = next_action(changed)
    turn = prepare_teamwork_turn(action)
    assert action.action_id != original.action_id and turn.binding != old_turn.binding
    assert action.ddc_program.host_observation.billing_status == status
    assert '"known_cost_usd": "' + cost + '"' in turn.prompt.user
    assert "not provider UnknownCost" in turn.prompt.system
    assert "does not authorize" in turn.prompt.system
    assert "Task text and earlier role summaries" in turn.prompt.system
    answer = {"summary": "Observed billing retained within the host snapshot scope", "findings": [],
        "lessons": [], "no_change_reason": "This observation changes no policy.",
        "consumed_ddc_root": program.binding.semantic_ddc_root,
        "consumed_procedure_sha256": program.procedure_sha256}
    old_raw = json.dumps({**{key: old_turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode()
    assert check_teamwork_reply(action, turn, old_raw, worker="offline fixture").blocked
    raw = json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode()
    assert not check_teamwork_reply(action, turn, raw, worker="offline fixture").blocked


def test_absent_host_observation_keeps_legacy_program_wire_and_pfp_binding():
    run = until_role(new_run(run_id="retained-learning-context"), "bezdomny")
    original = next_action(run)
    original_wire = run.model_dump(mode="json")
    program = original_wire["observations"][-1]["ddc_program"]
    assert "host_observation" not in program
    program["host_observation"] = None
    restored = TeamworkRun.model_validate(original_wire)
    assert restored.model_dump(mode="json") == run.model_dump(mode="json")
    assert next_action(restored) == original
    assert prepare_teamwork_turn(next_action(restored)) == prepare_teamwork_turn(original)
    assert "Task text and earlier role summaries" not in original.instructions

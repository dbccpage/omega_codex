"""Synthetic learning projection; no native, Lean, provider or live run mutation."""
import json

from omega_engine_woland.domain.native_gate_check import native_digest
from omega_engine_woland.tests.test_teamwork_kernel_observation import configured_action
from omega_engine_woland.tests.test_teamwork_routing import new_run, until_role
from omega_engine_woland.use_cases.teamwork import ddc_task_premises, next_action
from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn


def test_kernel_learning_projection_retains_host_premises_but_hides_private_config(tmp_path):
    selected = configured_action(tmp_path).model_copy(update={
        "workflow_version": "omega.woland.teamwork.v4"})
    original = next_action(until_role(new_run(run_id="kernel-learning-privacy"), "bezdomny"))
    program = original.ddc_program.model_copy(update={"premises": ddc_task_premises(selected)})
    action = original.model_copy(update={"workflow_version": "omega.woland.teamwork.v4",
        "native_gate_check": selected.native_gate_check, "ddc_program": program})
    before = action.model_dump(mode="json")
    turn = prepare_teamwork_turn(action)
    context = json.loads(turn.prompt.user)["input"]["context"]
    selection = selected.native_gate_check.model_dump(mode="json")
    expected = {"binding_sha256": native_digest(selection),
        "policy": selection["policy"], "binary_sha256": selection["binary_sha256"]}
    assert context["ddc_program"]["premises"]["native_gate_check"] == expected
    assert context["native_gate_check"] == expected
    config = selected.native_gate_check.kernel_check
    assert context["kernel_obligation"]["required_declarations"] == [["observed_truth", "True"]]
    for private in (config.observer.private_key_path, config.observer.private_key_sha256,
                    config.observer.policy_path, config.lake_binary_path):
        assert private not in turn.prompt.user
    assert action.model_dump(mode="json") == before
    assert program.premises["native_gate_check"] == selection

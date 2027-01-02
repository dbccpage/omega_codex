"""Actual single-execution resource capture and retained-wire projection controls."""
import copy
import hashlib
import json
import os
import shutil
from pathlib import Path

import pytest

from omega_engine_woland.domain.native_gate_check import NativeGateCheck, ResourceCheckConfig
from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    _execute_recheck,
    bind_acceptance,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import _requests
from omega_engine_woland.infrastructure.teamwork_resource_observation import (
    RATSLAYER,
    RESOURCE_PROFILE,
    bind_resource_check_config,
    resource_gate_payload,
)
from omega_engine_woland.tests.test_teamwork_process_observation import (
    checker_action,
    observer_config,
)


def configured(tmp_path, *, timeout_ms=5000):
    source = Path(os.environ["OMEGA_SANDBOX_HOST"]).resolve()
    binary = tmp_path / source.name
    shutil.copyfile(source, binary)
    assert binary.stat().st_nlink == 1
    config = ResourceCheckConfig(sandbox_binary_path=str(binary),
        sandbox_binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
        timeout_ms=timeout_ms, memory_limit_bytes=268435456, max_output_bytes=4096)
    return checker_action(tmp_path).model_copy(update={"native_gate_check": NativeGateCheck(resource_check=config)})


def next_gate(action, result):
    return action.model_copy(update={"kind":"native_gates", "action_id":"next-gates",
        "native_host_observations": ({"action_id":result.action_id,
            "check":result.check.model_dump(mode="json") if result.check else None,
            "resource_capture":result.metadata["resource_capture"]},)})


def test_real_original_checker_once_and_exact_raw_projection(tmp_path):
    action = configured(tmp_path)
    counter = tmp_path / "count.txt"
    script = Path(action.check_command[1])
    script.write_bytes(f"open({str(counter)!r}, 'a').write('called\\n')\n".encode() + script.read_bytes())
    bound = bind_acceptance(action.checker_id, action.check_command, source_paths=(script,))
    action = action.model_copy(update={"check_source_id":bound.source_id, "check_source_paths":bound.check_source_paths})
    result = _execute_recheck(action)
    assert result.check is not None, result
    assert result.check.exit_status == 0
    assert counter.read_text().splitlines() == ["called"]
    capture = result.metadata["resource_capture"]
    measurements = capture["native_result"]["observation"]
    assert measurements["task_pid"] > 0 and measurements["memory_bytes"] > 0
    assert bytes.fromhex(measurements["stdout_hex"]) == b"actual\xffstdout"
    gate = next_gate(action,result)
    payload = resource_gate_payload(gate)
    assert payload["resource_observation"]["native_outcome"] == "Completed"
    assert payload["resource_observation"]["measurements"]["memory_metric"] == "windows_job_peak_committed_bytes"
    request = next(r for r in _requests(gate,{"gates":{RATSLAYER:{"resource_profile":"forged"}}},[])
                   if r["gate_id"] == RATSLAYER)
    assert request["payload"]["resource_profile"] == RESOURCE_PROFILE
    assert request["payload"]["resource_observation"] == payload["resource_observation"]


def test_offline_projection_never_reexecutes_and_detects_raw_change(tmp_path, monkeypatch):
    from omega_engine_pfp.infrastructure.sandbox.local_process_sandbox import LocalProcessSandbox

    action = configured(tmp_path)
    result = _execute_recheck(action)
    gate = next_gate(action, result)
    original=resource_gate_payload(gate)
    monkeypatch.setattr(LocalProcessSandbox,"execute_observed",lambda *a,**k:pytest.fail("replay executed"))
    assert resource_gate_payload(gate,replay=True)==original
    bad=copy.deepcopy(gate.native_host_observations)
    bad[0]["resource_capture"]["native_result"]["observation"]["memory_bytes"]+=1
    with pytest.raises(ValueError,match="RESOURCE_NATIVE_RESULT_CHANGED"):
        resource_gate_payload(gate.model_copy(update={"native_host_observations":bad}),replay=True)
    assert resource_gate_payload(gate.model_copy(update={"candidate":"different"}),replay=True)["resource_observation"] is None


def test_real_timeout_retains_latest_unavailable_without_old_success(tmp_path):
    action=configured(tmp_path,timeout_ms=100)
    script = Path(action.check_command[1])
    script.write_text("import time;time.sleep(2)\n")
    bound=bind_acceptance(action.checker_id,action.check_command,source_paths=(script,))
    action=action.model_copy(update={"check_source_id":bound.source_id,"check_source_paths":bound.check_source_paths})
    result=_execute_recheck(action)
    assert result.blocked and result.check is None
    payload=resource_gate_payload(next_gate(action,result))
    assert payload["resource_observation"]["native_outcome"]=="TimedOut"
    assert payload["resource_observation"]["measurements"]["memory_bytes"] is None
    failed={"action_id":"new-failure","resource_capture":{
        "action_id":"new-failure","context":payload["resource_expected"],"failure_code":"MISSING_BINARY",
        "native_process":None,"native_result":None}}
    gate=next_gate(action,result)
    gate=gate.model_copy(update={"native_host_observations":(*gate.native_host_observations,failed)})
    assert resource_gate_payload(gate,replay=True)["resource_observation"]["native_outcome"] is None


def test_optional_selection_old_wire_and_config_digest_refusal(tmp_path):
    assert "resource_check" not in NativeGateCheck().model_dump(mode="json")
    action=configured(tmp_path)
    path = tmp_path / "resource.json"
    path.write_text(action.native_gate_check.resource_check.model_dump_json())
    assert bind_resource_check_config(path)==action.native_gate_check.resource_check
    raw = json.loads(path.read_text())
    raw["sandbox_binary_sha256"] = "0" * 64
    path.write_text(json.dumps(raw))
    with pytest.raises(ValueError,match="RESOURCE_SANDBOX_BINARY_CHANGED"):
        bind_resource_check_config(path)


def test_resource_and_existing_process_observer_share_one_execution(tmp_path):
    action=configured(tmp_path)
    action=action.model_copy(update={"native_gate_check":action.native_gate_check.model_copy(update={
        "process_observer":observer_config(tmp_path)})})
    result=_execute_recheck(action)
    assert result.check is not None, result
    assert result.metadata["resource_capture"]["native_result"]["outcome"]["detail"]["exit_code"]==0
    assert result.metadata["process_observations"]


def test_cli_exposes_operator_selection_only(capsys):
    from omega_engine_woland.entrypoints.teamwork_cli import main
    with pytest.raises(SystemExit) as stopped:
        main(["start","--help"])
    assert stopped.value.code==0
    assert "--resource-check-config" in capsys.readouterr().out

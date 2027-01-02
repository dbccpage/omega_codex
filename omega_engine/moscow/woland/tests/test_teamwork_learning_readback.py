"""Native source custody for informational fixture observations; no model sends."""
import tempfile
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.teamwork_intelligence_host import readback_host_observation
from omega_engine_woland.use_cases.prompt_family_replay import (
    _program_digest,
    load_ddc_program,
    persist_ddc_program,
)
from omega_engine_woland.use_cases.teamwork import TeamworkDdcProgram
from omega_engine.moscow.operads.skill_operad.ddc_trace_logger import TraceLogger


@pytest.mark.parametrize("executor,missing_cost,status,known,unknown,total", [
    ("openrouter", False, "KNOWN_COST", 2, 0, "0.000001"),
    ("openrouter", True, "UNKNOWN_COST", 1, 1, "0"),
    ("ide", True, "UNOBSERVED", 0, 0, "0"),
])
def test_native_readback_scopes_attempts_costs_and_ide_billing(
        tmp_path, monkeypatch, executor, missing_cost, status, known, unknown, total):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    # Synthetic captured observations, not a paid run or a manufactured verdict.
    first = {"attempt_id": "attempt-zero", "cost_usd": 0,
        "attempt_state": "CompletedSettled", "raw_reply_sha256": "a" * 64}
    final = {"attempt_id": "attempt-final", "cost_usd": None if missing_cost else 0.000001,
        "attempt_state": "CompletedCostUnknown" if missing_cost else "CompletedSettled",
        "raw_reply_sha256": "b" * 64}
    observations = [{"action_id": "fixture", "worker": "fixture", "summary": "Captured fixture only",
        "metadata": {**final, "pfp_attempts": [first, final]}}]
    snapshot = {"observation_count": 1, "observations_sha256": _program_digest(observations),
        "stopped_status": "blocked" if executor == "openrouter" and missing_cost else "",
        "stopped_reason": "CompletedCostUnknown" if executor == "openrouter" and missing_cost else "",
        "open_findings": [], "observed_operations": []}
    context = {"schema_version": "omega.woland.teamwork.v4", "executor": executor,
        "observations": observations}
    logger = TraceLogger("fixture", trace_dir=tmp_path / "trace", auto_lifecycle=False)
    for index, letter in enumerate(("C", "R", "I", "T")):
        logger.record_step(letter, "fixture:" + letter, str(index), str(index + 1),
            "Informational fixture only", evidence={"teamwork_procedure": snapshot,
                "retained_context_sha256": _program_digest(context)} if letter == "R" else None)
    path, binding = persist_ddc_program(output_dir=tmp_path / "native", task_key="fixture",
        trace_path=logger.jsonl_path, prompt_text="Fixture only", family_id="woland-teamwork-v4",
        template_version="omega.woland.teamwork.v4", premises={}, retained_context=context, native_support=DefaultNativeOperationPort())
    loaded = load_ddc_program(path, expected=binding, initial_task_id="fixture", native_support=DefaultNativeOperationPort())
    program = TeamworkDdcProgram(binding=binding, run_path=str(path), source_id=loaded["source_id"],
        steps=tuple(loaded["steps"]), premises={})
    assert "host_observation" not in program.model_dump(mode="json")  # Retained absence is unchanged.
    facts = readback_host_observation(program, loaded)
    assert (facts.billing_status, facts.known_cost_attempt_count, facts.unknown_cost_attempt_count,
        facts.known_cost_usd) == (status, known, unknown, total)
    assert facts.provider_attempt_count == known + unknown  # Retry/final captures count once.
    assert facts.observation_count == 1 and facts.observations_sha256 == snapshot["observations_sha256"]
    assert facts.stopped_status == snapshot["stopped_status"]
    before = (Path(path) / "summary.json").read_bytes()
    (Path(path) / "summary.json").write_bytes(before + b" ")
    with pytest.raises(ValueError, match="DDC_HOST_OBSERVATION_SOURCE_CHANGED"):
        readback_host_observation(program, loaded)

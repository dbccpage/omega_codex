"""Versioned typed artifact generation without laundering invalid raw replies."""
import base64
import json

import pytest

from omega_engine_woland.domain.providers.types import DecodingParamsV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.tests.test_teamwork_openrouter import (
    Gateway,
    OfflineFixtureOpenRouterTeamworkExecutor,
    action,
)
from omega_engine_woland.use_cases.teamwork import TeamworkBrief, TeamworkDdcProgram
from omega_engine_woland.use_cases.teamwork_pfp import (
    check_teamwork_reply,
    prepare_teamwork_turn,
    validate_teamwork_observation,
)

SCHEMA = {"type": "object", "properties": {
    "status": {"type": "string", "enum": ["QUERY_USER_MORE_INFO", "PROPOSAL"]},
    "seed": {"type": "string"}}, "required": ["status", "seed"], "additionalProperties": False}


def pending(kind="build"):
    return action(kind).model_copy(update={"brief": TeamworkBrief(
        response_profile="compact-v1", artifact_schema=SCHEMA)})


def test_default_profile_preserves_old_brief_wire_and_task_binding():
    old = TeamworkBrief().model_dump(mode="json")
    assert "response_profile" not in old and "artifact_schema" not in old
    first = prepare_teamwork_turn(action())
    again = prepare_teamwork_turn(action().model_copy(update={"brief": None}))
    assert first == again


def test_structured_builder_preserves_original_raw_envelope_and_encodes_answer():
    item = pending()
    answer = {"status": "QUERY_USER_MORE_INFO", "seed": "The exact seed"}
    gateway = Gateway(json.dumps(answer))
    result = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model")(item)
    assert not result.blocked
    assert json.loads(result.content) == answer
    request = gateway.calls[0][0]
    assert request.decoding.thinking == "disabled"
    assert request.decoding.response_format["json_schema"]["strict"] is True
    turn = prepare_teamwork_turn(item)
    expected = DecodingParamsV1(response_format={"schema": turn.prompt.response_schema})
    assert request.decoding.response_format["json_schema"]["schema"] == expected.response_format["schema"]
    raw = base64.b64decode(result.metadata["pfp"]["raw_reply_base64"])
    assert json.loads(raw)["answer"] == answer
    validate_teamwork_observation(item, result)
    with pytest.raises(ValueError, match="PFP_OBSERVATION_MISMATCH"):
        validate_teamwork_observation(item, result.model_copy(update={"content": "Invented prose"}))


def test_unbound_builder_prose_is_not_repaired_into_a_checked_object():
    item = pending()
    gateway = Gateway("{\"status\":\"QUERY_USER_MORE_INFO\"}", raw=True)
    result = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model", max_reply_repairs=0)(item)
    assert result.blocked and result.content == ""
    assert base64.b64decode(result.metadata["pfp"]["raw_reply_base64"]) == gateway.content.encode()


def test_compact_review_rejects_extra_fields_and_keeps_action_digest():
    item = pending("review")
    turn = prepare_teamwork_turn(item)
    public = json.loads(turn.prompt.user)
    context = public["input"]["context"]
    assert context["response_profile"] == "omega.woland.role-prompt.compact.v1"
    assert len(context["full_action_sha256"]) == 64
    raw = json.dumps({**{name: turn.binding[name] for name in (
        "task_id", "attempt_id", "input_sha256")},
        "answer": {"summary": "Reviewed", "findings": [], "accepted": True}}).encode()
    assert check_teamwork_reply(item, turn, raw, worker="unit reviewer").blocked


def test_compact_prompt_keeps_operator_task_guidance():
    brief = TeamworkBrief(response_profile="compact-v1", builder="builder-sentinel",
        reviewer="reviewer-sentinel", repairer="repair-sentinel", scene="scene-sentinel")
    item = action().model_copy(update={"brief": brief, "operator": "operator-sentinel"})
    public = json.loads(prepare_teamwork_turn(item).prompt.user)
    assert public["input"]["context"]["operator"] == "operator-sentinel"
    assert all(value in json.dumps(public) for value in (
        "builder-sentinel", "reviewer-sentinel", "repair-sentinel", "scene-sentinel"))


@pytest.mark.parametrize("invalid", [
    {**SCHEMA, "additionalProperties": True},
    {**SCHEMA, "required": ["seed"]},
    {**SCHEMA, "required": ["seed", "seed", "status"]},
    {**SCHEMA, "required": [True, "seed"]},
])
def test_open_or_malformed_artifact_contract_refuses(invalid):
    with pytest.raises(ValueError, match="CLOSED_ARTIFACT_SCHEMA_REQUIRED"):
        TeamworkBrief(response_profile="compact-v1", artifact_schema=invalid)


def test_artifact_contract_cannot_change_legacy_reply_meaning():
    with pytest.raises(ValueError, match="ARTIFACT_SCHEMA_PROFILE_REQUIRED"):
        TeamworkBrief(artifact_schema=SCHEMA)


def test_compact_learning_prepares_and_replays_nonempty_native_ddc_steps(tmp_path):
    from omega_engine_woland.use_cases.prompt_family_replay import (
        load_ddc_program,
        persist_ddc_program,
    )
    from omega_engine.moscow.operads.skill_operad.ddc_trace_logger import TraceLogger

    source = action()
    logger = TraceLogger("compact-learning-control", trace_dir=tmp_path, auto_lifecycle=False)
    for index, letter in enumerate(("C", "R", "I", "T")):
        logger.record_step(letter, "control:" + letter, str(index), str(index + 1),
                           "Explicit offline learning control; no model execution")
    path, binding = persist_ddc_program(output_dir=tmp_path / "native", task_key="compact-learning-control",
        trace_path=logger.jsonl_path, prompt_text=source.objective, family_id="compact-learning-control",
        template_version="compact-v1", premises={}, native_support=DefaultNativeOperationPort())
    loaded = load_ddc_program(path, expected=binding, initial_task_id=source.initial_task_id, native_support=DefaultNativeOperationPort())
    program = TeamworkDdcProgram(binding=binding, run_path=str(path), source_id=loaded["source_id"],
        steps=tuple(loaded["steps"]), premises={})
    program = TeamworkDdcProgram(**{**program.model_dump(), "learning_reply_binding": {
        "consumed_ddc_root": program.binding.semantic_ddc_root,
        "consumed_procedure_sha256": program.procedure_sha256}})
    learning = source.model_copy(update={"kind": "learn", "role_id": "bezdomny", "phase": "learning",
        "brief": TeamworkBrief(response_profile="compact-v1"), "ddc_program": program})
    before = program.model_dump_json()
    turn = prepare_teamwork_turn(learning)
    public = json.loads(turn.prompt.user)
    retained = public["input"]["context"]["ddc_program"]
    assert type(retained["steps"]) is list and len(retained["steps"]) == 4
    assert retained["steps"] == program.model_dump(mode="json")["steps"]
    assert retained["binding"]["semantic_ddc_root"] == binding.semantic_ddc_root
    assert retained["mathematical_acceptance"] == "UNVERIFIED"
    answer = {"summary": "Read the actual native-sealed procedure; claims remain scoped.",
        "findings": [], "lessons": ["Fresh task checks remain necessary."],
        **program.learning_reply_binding, "changed_paths": [],
        "no_change_reason": "Offline preparation/replay control; no guidance installed."}
    raw = json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode()
    observed = check_teamwork_reply(learning, turn, raw, worker="explicit offline learning control")
    assert not observed.blocked and observed.metadata["consumed_ddc_root"] == binding.semantic_ddc_root
    validate_teamwork_observation(learning, observed)
    assert program.model_dump_json() == before

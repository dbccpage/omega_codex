"""Offline replay of the actual v003 overflow, never a new provider result."""

import base64
import copy
import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.native_gate_check import native_digest
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    DecodingParamsV1,
    PromptTooLarge,
)
from omega_engine_woland.tests.test_teamwork_openrouter import (
    Gateway,
    OfflineFixtureOpenRouterTeamworkExecutor,
    action,
)
from omega_engine_woland.use_cases.teamwork import TeamworkAction, TeamworkBrief
from omega_engine_woland.use_cases.teamwork_pfp import (
    check_teamwork_reply,
    prepare_teamwork_turn,
    validate_teamwork_observation,
)

FIXTURE = Path(__file__).parent / "fixtures/teamwork/compact_v003_long_ddc.json"
FIXTURE_SHA256 = "79f3fcf5371d97d11aaf1f0cf11586d2bee7ed5a3b544f1805f2b8f9ec06500c"


@pytest.fixture
def actual_v003():
    raw = FIXTURE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FIXTURE_SHA256
    retained = json.loads(raw)
    item = TeamworkAction.model_validate(retained["action"])
    assert native_digest(item.model_dump(mode="json")) == retained["action_sha256"]
    assert native_digest(retained["actual_v003_digestion"]) == retained["actual_v003_digestion_sha256"]
    return retained, item


def v2(item):
    return item.model_copy(update={"brief": item.brief.model_copy(update={"response_profile": "compact-v2"})})


def context(turn):
    return json.loads(turn.prompt.user)["input"]["context"]


def learning_answer(item):
    return {"summary": "Reviewed projected DDC structure; omitted evidence remains host-retained.",
        "findings": [], "lessons": ["A checked missing-premise request is not a solved mathematical result."],
        **item.ddc_program.learning_reply_binding, "changed_paths": [],
        "no_change_reason": "Offline projection/replay control; no guidance was installed."}


def bound_learning(item):
    turn = prepare_teamwork_turn(item)
    raw = json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": learning_answer(item)}).encode("utf-8")
    observed = check_teamwork_reply(item, turn, raw, worker="explicit offline compact-v2 replay control")
    assert not observed.blocked
    return turn, raw, observed


def test_exact_v003_v1_binding_remains_frozen_and_v2_fits_actual_prompt_limit(actual_v003):
    retained, item = actual_v003
    original = item.model_dump_json()
    old = prepare_teamwork_turn(item)
    expected = retained["expected_v1"]
    assert old.binding == expected["binding"]
    assert hashlib.sha256(old.prompt.system.encode()).hexdigest() == expected["system_sha256"]
    assert hashlib.sha256(old.prompt.user.encode()).hexdigest() == expected["user_sha256"]
    assert native_digest(old.prompt.response_schema) == expected["response_schema_sha256"]
    request = CandidateRequest(system=old.prompt.system, user=old.prompt.user)
    assert request.estimated_payload_bytes() == 172480
    with pytest.raises(PromptTooLarge) as refused:
        request.check_payload_ceiling()
    assert refused.value.receipt.limit_bytes == 65536
    assert refused.value.receipt.observed_bytes == 65537

    revised = prepare_teamwork_turn(v2(item))
    bounded = CandidateRequest(system=revised.prompt.system, user=revised.prompt.user)
    bounded.check_payload_ceiling()
    assert bounded.estimated_payload_bytes() < 65536
    assert context(revised)["findings"] == context(old)["findings"]
    assert item.model_dump_json() == original


def test_v2_retains_all_ddc_structure_native_pins_and_explicit_evidence_references(actual_v003):
    _retained, original = actual_v003
    item = v2(original)
    full = original.model_dump(mode="json")
    public = context(prepare_teamwork_turn(item))
    program = public["ddc_program"]
    source = full["ddc_program"]
    assert program["binding"] == source["binding"]
    assert program["procedure_sha256"] == original.ddc_program.procedure_sha256
    assert program["learning_reply_binding"] == source["learning_reply_binding"]
    assert program["run_path"] == source["run_path"]
    assert program["source_id"] == source["source_id"]
    assert program["host_observation"] == source["host_observation"]
    assert program["fresh_checker_required"] is True
    assert program["mathematical_acceptance"] == "UNVERIFIED"
    assert program["authority_effect"] == "None"
    assert program["certificate_text_included"] is False
    assert "host-readback" in program["model_view"]
    assert len(program["steps"]) == len(source["steps"]) == 4
    for projected, step in zip(program["steps"], source["steps"], strict=True):
        assert {key: projected[key] for key in step if key not in (
            "certificate", "observed_procedure")} == {
                key: value for key, value in step.items() if key not in ("certificate", "observed_procedure")}
        assert projected["complete_step_sha256"] == native_digest(step)
        assert projected["certificate_sha256"] == hashlib.sha256(step["certificate"].encode("utf-8")).hexdigest()
        assert projected["certificate_characters"] == len(step["certificate"])
        assert "certificate" not in projected
        if "observed_procedure" in step:
            reference = projected["observed_procedure_reference"]
            assert reference["sha256"] == native_digest(step["observed_procedure"])
            assert reference["items"] == len(step["observed_procedure"])
            assert "omitted" in reference["model_view"]
            assert "observed_procedure" not in projected
    assert public["full_action_sha256"] == native_digest(item.model_dump(mode="json"))
    assert public["findings"] == full["findings"]
    assert public["task_premises"] == original.brief.task_premises
    for projected, row in zip(public["role_contributions"], full["role_contributions"], strict=True):
        assert {key: projected[key] for key in row if key != "findings"} == {
            key: value for key, value in row.items() if key != "findings"}
        assert projected["findings_count"] == len(row["findings"])
        assert projected["findings_sha256"] == native_digest(row["findings"])
    for projected, row in [(public["intelligence"], full["intelligence"]),
                            *zip(public["source_reads"], full["source_reads"], strict=True)]:
        assert {key: projected[key] for key in row if key != "findings"} == {
            key: value for key, value in row.items() if key != "findings"}
        assert projected["complete_record_sha256"] == native_digest(row)
        assert projected["findings_reference"]["sha256"] == native_digest(row["findings"])
        assert projected["findings_reference"]["count"] == len(row["findings"])
        assert "omitted" in projected["findings_reference"]["model_view"]


def test_changed_certificate_changes_projected_digest_and_refuses_old_reply_binding(actual_v003):
    _retained, original = actual_v003
    item = v2(original)
    turn, _raw, observed = bound_learning(item)
    altered = copy.deepcopy(item.ddc_program.model_dump(mode="json"))
    altered["steps"][1]["certificate"] += " Explicit offline tamper control: potato 🥔."
    program = item.ddc_program.model_validate(altered)
    changed = item.model_copy(update={"ddc_program": program})
    changed_turn = prepare_teamwork_turn(changed)
    before = context(turn)["ddc_program"]["steps"][1]
    after = context(changed_turn)["ddc_program"]["steps"][1]
    assert before["certificate_sha256"] != after["certificate_sha256"]
    assert before["complete_step_sha256"] != after["complete_step_sha256"]
    assert turn.binding != changed_turn.binding
    with pytest.raises(ValueError, match="PFP_REPLAY_MISMATCH"):
        validate_teamwork_observation(changed, observed)


def test_v2_actual_ddc_learning_replays_bound_bytes_without_installing_guidance(actual_v003):
    _retained, original = actual_v003
    item = v2(original)
    before = item.model_dump_json()
    turn, raw, observed = bound_learning(item)
    assert base64.b64decode(observed.metadata["pfp"]["raw_reply_base64"], validate=True) == raw
    assert turn.replay(observed.metadata["pfp"])["answer"] == learning_answer(item)
    validate_teamwork_observation(item, observed)
    assert observed.metadata["host_tools_executed"] is False
    assert observed.metadata["installed_changes"] is False
    assert observed.metadata["changed_paths"] == []
    assert item.model_dump_json() == before


def test_late_learning_review_projects_actual_v003_digestion_without_losing_learning_claims(actual_v003):
    retained, original = actual_v003
    learning = v2(original)
    _turn, _raw, learned = bound_learning(learning)
    observed = learned.model_dump(mode="json")
    observed["metadata"].update({
        "learning_stage": "learn", "cost_usd": None, "input_tokens": 20, "output_tokens": 10,
        "transport": "synthetic-unit", "attempt_id": "explicit-offline-attempt",
        "raw_reply_base64": "explicit offline untrusted vendor-wire body " * 2000})
    actual_digestion = retained["actual_v003_digestion"]
    query = json.loads(original.candidate)
    clarification = {"policy": "strict-query-v1", "outcome": "QUERY_USER_MORE_INFO",
        "mathematical_acceptance": "NOT_SOLVED", "questions": query["questions"],
        "missing_fields": query["missing_fields"], "authority_effect": "None",
        "source_mode": "Explicit synthetic projection control; no fresh checker executed",
        "advisory_findings": actual_digestion["findings"]}
    late = learning.model_copy(update={"kind": "review", "role_id": "koroviev", "phase": "learning_review",
        "learning_context": {"learning": observed, "digestion": actual_digestion,
            "host_observation": learning.ddc_program.host_observation.model_dump(mode="json"),
            "clarification_context": clarification}, "clarification_context": clarification})
    before = late.model_dump_json()
    turn = prepare_teamwork_turn(late)
    request = CandidateRequest(system=turn.prompt.system, user=turn.prompt.user)
    request.check_payload_ceiling()
    assert request.estimated_payload_bytes() < 65536
    public = context(turn)
    projected = public["learning_context"]["learning"]
    assert projected["summary"] == observed["summary"]
    assert projected["findings"] == observed["findings"]
    assert projected["complete_observation_sha256"] == native_digest(observed)
    assert projected["metadata_reference"]["sha256"] == native_digest(observed["metadata"])
    for key in ("lessons", "learning_findings", "consumed_ddc_root", "consumed_procedure_sha256",
                "cost_usd", "input_tokens", "output_tokens", "transport", "attempt_id"):
        assert projected["metadata"][key] == observed["metadata"][key]
    assert projected["metadata"]["pfp"]["answer"] == learning_answer(learning)
    assert "raw_reply_base64" not in projected["metadata"]
    assert "raw_reply_base64" not in projected["metadata"]["pfp"]
    digestion = public["learning_context"]["digestion"]
    assert digestion["complete_observation_sha256"] == native_digest(actual_digestion)
    assert digestion["findings_reference"]["sha256"] == native_digest(actual_digestion["findings"])
    assert digestion["findings_reference"]["count"] == len(actual_digestion["findings"])
    for projected_query in (public["clarification_context"], public["learning_context"]["clarification_context"]):
        assert {key: projected_query[key] for key in clarification if key != "advisory_findings"} == {
            key: value for key, value in clarification.items() if key != "advisory_findings"}
        assert projected_query["advisory_findings_reference"]["sha256"] == native_digest(actual_digestion["findings"])
        assert projected_query["advisory_findings_reference"]["count"] == len(actual_digestion["findings"])
        assert "advisory_findings" not in projected_query
    assert public["findings"] == list(late.findings)
    assert late.model_dump_json() == before


def test_v2_backend_request_keeps_strict_schema_no_fallback_and_bound_typed_reply():
    schema = {"type": "object", "properties": {
        "status": {"type": "string", "enum": ["QUERY_USER_MORE_INFO"]},
        "seed": {"type": "string"}}, "required": ["status", "seed"], "additionalProperties": False}
    item = action().model_copy(update={"brief": TeamworkBrief(response_profile="compact-v2", artifact_schema=schema)})
    answer = {"status": "QUERY_USER_MORE_INFO", "seed": "Define a potato as a homological object."}
    gateway = Gateway(json.dumps(answer))
    observed = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model")(item)
    assert not observed.blocked and json.loads(observed.content) == answer
    assert len(gateway.calls) == 1
    request = gateway.calls[0][0]
    request.check_payload_ceiling()
    assert request.decoding.temperature == 0.0
    assert request.decoding.thinking == "disabled"
    assert request.decoding.allow_fallbacks is False
    assert request.decoding.response_format["json_schema"]["strict"] is True
    turn = prepare_teamwork_turn(item)
    strict = DecodingParamsV1(response_format={"schema": turn.prompt.response_schema})
    assert request.decoding.response_format["json_schema"]["schema"] == strict.response_format["schema"]
    raw = base64.b64decode(observed.metadata["pfp"]["raw_reply_base64"], validate=True)
    public = json.loads(raw)
    assert {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")} == {
        key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")}
    assert public["answer"] == answer
    assert observed.metadata["transport"] == "synthetic-unit"
    assert observed.metadata["host_tools_executed"] is False
    validate_teamwork_observation(item, observed)

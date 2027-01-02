"""Selected exact answer kinds cross the real PFP completion and replay boundary."""

from __future__ import annotations

import base64
import json
from fractions import Fraction

import pytest

from omega_engine_pfp.domain.services.exact_reply import exact_reply_schema
from omega_engine_pfp.infrastructure.task_turn import (
    PfpTurnRefusal,
    complete_task_turn,
    prepare_task_turn,
)
from omega_engine_woland.domain.providers.types import CandidateRequest, CandidateResponse


class RawReplyGateway:
    def __init__(self, answer_token: str) -> None:
        self.answer_token = answer_token
        self.calls: list[CandidateRequest] = []
        self.raw = b""

    def complete(self, request: CandidateRequest):
        self.calls.append(request)
        public = json.loads(request.user)
        fields = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        self.raw = (json.dumps(fields)[:-1] + ', "answer":' + self.answer_token + "}").encode()
        return CandidateResponse(self.raw.decode(), "fixture", "fixture", transport="fixture"), None


def complete_exact(kind: str, token: str):
    gateway = RawReplyGateway(token)
    schema = exact_reply_schema(kind)
    turn = prepare_task_turn(system="Keep the exact value.", user="Reply on the declared wire.",
                             task_id="w03-exact", attempt_id="attempt-1", answer_schema=schema)
    candidate, receipt, checked = complete_task_turn(
        gateway, CandidateRequest("Keep the exact value.", "Reply on the declared wire."),
        task_id="w03-exact", attempt_id="attempt-1", answer_schema=schema)
    assert len(gateway.calls) == 1
    assert receipt is None
    assert candidate.transport == "fixture"
    assert base64.b64decode(checked["raw_reply_base64"]) == gateway.raw
    assert turn.replay(checked)["answer"] == checked["answer"]
    return checked, gateway.raw


def test_exact_reply_kinds_exact_values_round_trip():
    cases = (
        ("integer", "-9223372036854775808", -9223372036854775808),
        ("integer", "9223372036854775807", 9223372036854775807),
        ("integer", "9007199254740993", 9007199254740993),
        ("rational", '"1/3"', "1/3"),
        ("rational", '"2/6"', "1/3"),
        ("rational", '"3/3"', "1"),
        ("rational", '"0/3"', "0"),
        ("rational", '"0/1"', "0"),
        ("rational", '"1/1"', "1"),
        ("rational", '"-1/1"', "-1"),
        ("rational", '"1"', "1"),
        ("string", '"1"', "1"),
        ("status", '"CHECK_PASSED"', "CHECK_PASSED"),
        ("status", '"CHECK_FAILED"', "CHECK_FAILED"),
        ("status", '"REFUSED"', "REFUSED"),
        ("status", '"HOLD"', "HOLD"),
    )
    for kind, token, expected in cases:
        checked, raw = complete_exact(kind, token)
        assert checked["schema_valid"] is True
        assert checked["failure_class"] == "NONE"
        assert checked["answer"] == expected
        assert type(checked["answer"]) is type(expected)
        assert checked["authority_effect"] == "None"
        assert raw.endswith(('"answer":' + token + "}").encode())


@pytest.mark.parametrize(("kind", "token"), (
    ("integer", "9223372036854775808"),
    ("integer", "-9223372036854775809"),
    ("integer", "true"),
    ("integer", "false"),
    ("integer", '"1"'),
    ("integer", "9007199254740993.0"),
    ("integer", "9.007199254740993e15"),
    ("integer", '1,"answer":2'),
    ("rational", '"1/0"'),
    ("rational", "0.5"),
    ("status", '"AUTHORIZED"'),
))
def test_exact_reply_kinds_duplicate_or_wrong_kind_refused(kind, token):
    gateway = RawReplyGateway(token)
    with pytest.raises(PfpTurnRefusal) as raised:
        complete_task_turn(gateway, CandidateRequest("Exact.", "Keep exact kind."),
                           task_id="w03-bad", attempt_id="attempt-bad",
                           answer_schema=exact_reply_schema(kind))
    assert len(gateway.calls) == 1
    checked = raised.value.checked
    assert checked["schema_valid"] is False
    assert checked["failure_class"] == "TASK_ENVELOPE"
    assert base64.b64decode(checked["raw_reply_base64"]) == gateway.raw


def test_exact_reply_kinds_decision_vectors():
    checked, raw = complete_exact("rational", '"-14/42"')
    assert checked["answer"] == str(Fraction(-14, 42))
    assert raw.endswith(b'"answer":"-14/42"}')
    with pytest.raises(ValueError, match="EXACT_REPLY_KIND_UNSUPPORTED"):
        exact_reply_schema("boolean")
    with pytest.raises(ValueError, match="EXACT_REPLY_PROFILE_UNSUPPORTED"):
        exact_reply_schema("integer", version=2)


def test_exact_nested_duplicate_is_refused_before_schema_acceptance():
    turn = prepare_task_turn(system="Exact.", user="Reply.", task_id="nested", attempt_id="one",
                             answer_schema=exact_reply_schema("integer"))
    fields = {key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")}
    raw = (json.dumps(fields)[:-1] + ', "answer":1,"extra":{"x":1,"x":2}}').encode()
    checked = turn.check(raw)
    assert checked["schema_valid"] is False
    assert checked["reason"] == "Duplicate JSON key: x"
    assert base64.b64decode(checked["raw_reply_base64"]) == raw


def test_exact_profile_identity_cannot_select_an_unknown_version():
    schema = exact_reply_schema("integer")
    schema["$id"] = schema["$id"].replace(":v1:", ":v999:")
    with pytest.raises(ValueError, match="EXACT_REPLY_PROFILE_UNSUPPORTED"):
        prepare_task_turn(system="Exact.", user="Reply.", task_id="version", attempt_id="one",
                          answer_schema=schema)

    gateway = RawReplyGateway("1")
    with pytest.raises(ValueError, match="EXACT_REPLY_PROFILE_UNSUPPORTED"):
        complete_task_turn(gateway, CandidateRequest("Exact.", "Reply."),
                           task_id="version", attempt_id="one", answer_schema=schema)
    assert gateway.calls == []

def test_generic_boolean_schemas_keep_the_existing_validator_behavior():
    from omega_engine_pfp.use_cases.pfp_proposal import task_turn_validator

    assert task_turn_validator(True).is_valid({"retained": "value"}) is True
    assert task_turn_validator(False).is_valid({"retained": "value"}) is False

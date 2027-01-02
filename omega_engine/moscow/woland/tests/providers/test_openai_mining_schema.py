"""OpenAI WF4/WF5 wire schemas checked against the independent host and native relay."""

import json
import threading
from copy import deepcopy
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest
from jsonschema import Draft202012Validator

from omega_engine_pfp.workflows.scripted import SPEC
from omega_engine_pfp.workflows.wf0004 import runner as wf4
from omega_engine_pfp.workflows.wf0004.scripted import scripted_factory
from omega_engine_pfp.workflows.wf0005 import runner as wf5
from omega_engine_pfp.workflows.wf0005.scripted import factory_for
from omega_engine_woland.domain.providers.attempt import TransportFailure
from omega_engine_woland.domain.providers.types import Provider, ProviderConfigError
from omega_engine_woland.infrastructure.providers.http import declared_answer_schema, post_json
from omega_engine_woland.infrastructure.providers.openai_compat import (
    _openai_mining_response_schema,
    build_openai_compat_body,
)

ROOT = Path(__file__).resolve().parents[3]


@pytest.fixture(params=[(wf4, "wf0004", "wf4_miner"), (wf5, "wf0005", "wf5_miner")])
def mining_request(request, tmp_path):
    runner, folder, name = request.param
    task = ROOT / "omega_engine_pfp" / "workflows" / folder / "examples/integer_sum.task.json"
    run = tmp_path / "run"
    runner.prepare_run(json.loads(task.read_bytes()), run)
    mine = run / "mining"
    return (
        runner.request(runner.MINER, mine),
        json.loads((mine / "response_schema.json").read_bytes()),
        name,
    )


def _answer_fields(schema):
    return schema["properties"]["answer"]["properties"]


def _candidate_schema(schema):
    return _answer_fields(schema)["operad_candidates"]["items"]


def _nodes(schema):
    yield schema
    for child in schema.get("properties", {}).values():
        yield from _nodes(child)
    for child in schema.get("anyOf", ()):
        yield from _nodes(child)
    if "items" in schema:
        yield from _nodes(schema["items"])


def _candidate(arity, colours, *, fixed):
    return {
        "id": "sum",
        "operation": "add",
        "arity": arity,
        "source_colours": colours,
        "target_colour": "Integer" if fixed else "integer",
        "source": {"kind": "seed_prompt", "quote": "sum"},
        "witness_refs": ["task_result"] if fixed else [],
    }


def test_openai_wire_preserves_every_arity_branch(mining_request):
    request, host, expected_name = mining_request
    original = deepcopy(host)
    request_body = build_openai_compat_body(request, model="gpt-4o-mini", provider=Provider.OPENAI)
    response_format = request_body["response_format"]["json_schema"]
    assert response_format["strict"] is True
    assert response_format["name"] == expected_name
    wire = response_format["schema"]
    Draft202012Validator.check_schema(wire)
    assert wire["type"] == "object" and "anyOf" not in wire
    for node in _nodes(wire):
        assert not node.keys() & {"allOf", "oneOf", "uniqueItems", "$id", "const"}
        if node.get("type") == "object":
            assert node["additionalProperties"] is False
            assert set(node["required"]) == set(node["properties"])
    source, sent = Draft202012Validator(_candidate_schema(host)), Draft202012Validator(
        _candidate_schema(wire)
    )
    fixed = expected_name == "wf5_miner"
    colour = "IntegerList" if fixed else "integer"
    for arity in (-1, *range(10), 128, 129, True, "1", 1.5):
        for length in (*range(10), 128, 129):
            candidate = _candidate(arity, [colour] * length, fixed=fixed)
            expected = type(arity) is int and 0 <= arity <= 8 and arity == length
            if fixed:
                expected = expected and arity == 1
            assert source.is_valid(candidate) == sent.is_valid(candidate) == expected
    valid_candidate = _candidate(1, [colour], fixed=fixed)
    assert source.is_valid(valid_candidate) and sent.is_valid(valid_candidate)
    for changes in (
        {"id": "not a valid id"},
        {"operation": ""},
        {"source_colours": [""]},
        {"source": {"kind": "input_json", "quote": "sum"}},
        {"target_colour": ""},
        {"witness_refs": [""]},
        {"extra": 1},
    ):
        invalid = valid_candidate | changes
        assert not source.is_valid(invalid) and not sent.is_valid(invalid)
    for field in valid_candidate:
        missing = dict(valid_candidate)
        del missing[field]
        assert not source.is_valid(missing) and not sent.is_valid(missing)
    if fixed:
        for changes in ({"source_colours": ["Integer"]}, {"witness_refs": ["other"]}):
            invalid = valid_candidate | changes
            assert not source.is_valid(invalid) and not sent.is_valid(invalid)
    original_slots = Draft202012Validator(_answer_fields(host)["focus_slots"])
    projected_slots = Draft202012Validator(_answer_fields(wire)["focus_slots"])
    duplicate_slots = ["operands", "operands"]
    assert not original_slots.is_valid(duplicate_slots) and projected_slots.is_valid(duplicate_slots)
    openrouter = build_openai_compat_body(request, model="unused", provider=Provider.OPENROUTER)
    assert "allOf" in _candidate_schema(openrouter["response_format"]["json_schema"]["schema"])
    assert host == original


def test_openai_refuses_overlapping_oneof_branches(mining_request):
    _, host, _ = mining_request
    arms = _candidate_schema(host)["allOf"][0]["oneOf"]
    arms.append(deepcopy(arms[0]))
    with pytest.raises(ProviderConfigError, match="OPENAI_MINING_ARITY_SCHEMA_UNSUPPORTED"):
        _openai_mining_response_schema(host)


@pytest.fixture
def loopback():
    received = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            received.append(self.rfile.read(int(self.headers["Content-Length"])))
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b'{"received":true}')

        def log_message(self, *_args):
            pass

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as peer:
        thread = threading.Thread(target=peer.serve_forever, daemon=True)
        thread.start()
        try:
            yield f"http://127.0.0.1:{peer.server_port}/test", received
        finally:
            peer.shutdown()
            thread.join(5)


def _wire_schema(body):
    return body["response_format"]["json_schema"]["schema"]


def test_native_relay_sends_exact_projection_and_refuses_drift(mining_request, loopback):
    request, _, name = mining_request
    body = build_openai_compat_body(request, model="gpt-4o-mini", provider=Provider.OPENAI)
    declared = declared_answer_schema(request)
    url, received = loopback

    changed_arity = deepcopy(body)
    candidates = _candidate_schema(_wire_schema(changed_arity))
    arm = candidates["anyOf"][0] if name == "wf4_miner" else candidates
    arm["properties"]["source_colours"]["maxItems"] += 1

    changed_binding = deepcopy(body)
    _wire_schema(changed_binding)["properties"]["attempt_id"]["enum"] = ["wrong-attempt"]

    changed_route = deepcopy(body)
    changed_route["provider"] = {"require_parameters": True}

    assert json.loads(post_json(url, {}, body, 5, answer_schema=declared)) == {"received": True}
    for invalid in (changed_arity, changed_binding, changed_route):
        with pytest.raises(TransportFailure) as refusal:
            post_json(url, {}, invalid, 5, answer_schema=declared)
        assert refusal.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert received == [json.dumps(body).encode("utf-8")]


@pytest.mark.parametrize(
    "runner,factory,runtime_for",
    [(wf4, scripted_factory, wf4._runtime), (wf5, factory_for, wf5.runtime)],
    ids=["wf4", "wf5"],
)
def test_all_solver_requests_use_a_typed_bound_schema(runner, factory, runtime_for, loopback, tmp_path):
    root = tmp_path / "solver"
    calls = []
    result = runner.run(SPEC, root, gateway_factory=factory(calls))
    assert result["status"] == "HOST_ACCEPTED"
    assert len(calls) == 6
    assert runner.replay_run(root)["replay_verified"] is True

    url, received = loopback
    expected = []
    for agent in range(1, 6):
        runtime = runtime_for(root, agent)
        phase = root / f"agent-{agent}"
        request = runner.request(runtime, phase)
        declared = declared_answer_schema(request)
        body = build_openai_compat_body(
            request, model="gpt-4o-mini", max_tokens=runner.SOLVER_TOKENS, provider=Provider.OPENAI
        )
        fmt = body["response_format"]["json_schema"]
        assert fmt["strict"] is True
        wire = _wire_schema(body)
        Draft202012Validator.check_schema(wire)
        for node in _nodes(wire):
            assert "type" in node
            assert not node.keys() & {"allOf", "oneOf", "uniqueItems", "$id", "not"}
            if node.get("type") == "object":
                assert node["additionalProperties"] is False
                assert set(node["required"]) == set(node["properties"])

        fields = _answer_fields(wire)
        answer = json.loads((phase / "response.raw").read_bytes())
        profile_ref = answer["answer"]["profile_ref"]
        operad_id = answer["answer"]["operad_ids"][0]
        assert fields["profile_ref"] == {"type": "string", "const": profile_ref}
        assert fields["operad_ids"]["items"]["type"] == "string"
        assert fields["ddc_moves"]["items"]["properties"]["op"]["type"] == "string"
        validator = Draft202012Validator(wire)
        assert validator.is_valid(answer)

        invalid = deepcopy(answer)
        invalid["answer"]["profile_ref"] = "other-profile"
        assert not validator.is_valid(invalid)
        invalid["answer"]["profile_ref"] = profile_ref
        invalid["answer"]["operad_ids"] = [operad_id, operad_id]
        assert declared["properties"]["operad_ids"]["uniqueItems"] is True
        assert not runtime.workflow.check_reply(SPEC, json.dumps(invalid).encode())["schema_valid"]

        assert json.loads(post_json(url, {}, body, 5, answer_schema=declared)) == {"received": True}
        expected.append(json.dumps(body).encode("utf-8"))
        if agent == 1:
            changed = deepcopy(body)
            _answer_fields(_wire_schema(changed))["profile_ref"]["const"] = "other-profile"
            untyped = deepcopy(body)
            del _answer_fields(_wire_schema(untyped))["profile_ref"]["type"]
            for invalid_body in (changed, untyped):
                with pytest.raises(TransportFailure) as refusal:
                    post_json(url, {}, invalid_body, 5, answer_schema=declared)
                assert refusal.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert received == expected

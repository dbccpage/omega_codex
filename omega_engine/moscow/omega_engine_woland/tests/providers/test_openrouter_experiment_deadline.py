"""Network-free custody and deadline checks for the experiment worker."""

from __future__ import annotations

import copy
import io
import json
import subprocess
from dataclasses import fields
from fractions import Fraction
from types import SimpleNamespace

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ChatMessage,
    DecodingParamsV1,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers import openrouter_experiment_deadline as worker
from omega_engine_woland.infrastructure.providers.openai_compat import build_openai_compat_body


def _request(*, conversation=True):
    decoding = DecodingParamsV1(
        seed=47,
        temperature=Fraction(1, 3),
        top_p=Fraction(9, 10),
        response_format={
            "type": "json_schema",
            "json_schema": {"name": "proof", "schema": {"type": "object"}},
        },
        logit_bias={"12": -7, "34": 5},
        grammar='root ::= "{ }"',
        allow_fallbacks=False,
        require_parameters=True,
        thinking="disabled",
    )
    if conversation:
        return CandidateRequest(
            messages=(
                ChatMessage("system", "Exact arithmetic only."),
                ChatMessage("user", "Check ψ and café."),
                ChatMessage("assistant", '{"work_product":"candidate"}'),
                ChatMessage("user", "Repair the stated defect."),
            ),
            decoding=decoding,
        )
    return CandidateRequest(
        system="Exact arithmetic only.", user="Check ψ and café.", decoding=decoding
    )


@pytest.mark.parametrize("conversation", [False, True])
def test_dispatch_preserves_every_field_and_canonical_wire(monkeypatch, conversation):
    original = _request(conversation=conversation)
    calls = []

    def run(command, **kwargs):
        calls.append((command, kwargs))
        document = json.loads(kwargs["input"])
        restored = worker._deserialize_request(document["request"])
        assert restored == original
        assert set(document["request"]["decoding"]) == {
            field.name for field in fields(DecodingParamsV1)
        }
        assert type(restored.decoding.temperature) is Fraction
        assert type(restored.decoding.top_p) is Fraction
        assert build_openai_compat_body(
            restored, model=document["model"], max_tokens=document["max_tokens"]
        ) == build_openai_compat_body(original, model="fixture/model", max_tokens=321)
        assert command == [worker.sys.executable, "-m", worker.__name__]
        assert 0 < kwargs["timeout"] <= 12
        assert kwargs["capture_output"] is True
        return SimpleNamespace(returncode=0, stdout=b"raw fixture reply")

    monkeypatch.setattr(worker.subprocess, "run", run)
    assert worker.dispatch_deadline("fixture/model", original, 321, 12) == b"raw fixture reply"
    assert len(calls) == 1


@pytest.mark.parametrize(
    "decoding", [None, DecodingParamsV1(), DecodingParamsV1(temperature=0.7, top_p=1)]
)
def test_optional_and_default_decoding_round_trip(decoding):
    original = CandidateRequest(system="system", user="user", decoding=decoding)
    assert (
        worker._deserialize_request(json.loads(json.dumps(worker._serialize_request(original))))
        == original
    )


def test_worker_invokes_canonical_transport_once(monkeypatch):
    original = _request()
    document = dict(
        schema=worker._SCHEMA,
        model="fixture/model",
        request=worker._serialize_request(original),
        max_tokens=321,
        timeout=4,
    )
    output = io.BytesIO()
    calls = []

    def transport(*, timeout):
        assert timeout == 4

        def send(model, request, max_tokens):
            calls.append((model, request, max_tokens))
            return b"unmodified raw bytes"

        return Ok(send)

    monkeypatch.setattr(worker.sys, "stdin", io.StringIO(json.dumps(document)))
    monkeypatch.setattr(worker.sys, "stdout", SimpleNamespace(buffer=output))
    monkeypatch.setattr(worker, "openrouter_transport", transport)
    worker.main()
    assert calls == [("fixture/model", original, 321)]
    assert output.getvalue() == b"unmodified raw bytes"


@pytest.mark.parametrize(
    "mutation",
    [
        "extra_request",
        "extra_decoding",
        "missing_decoding",
        "extra_message",
        "bool_fraction",
        "zero_denominator",
        "non_list_messages",
    ],
)
def test_malformed_worker_requests_are_rejected(mutation):
    document = copy.deepcopy(worker._serialize_request(_request()))
    if mutation == "extra_request":
        document["attention_weights"] = [1]
    elif mutation == "extra_decoding":
        document["decoding"]["attention_weights"] = [1]
    elif mutation == "missing_decoding":
        del document["decoding"]["logit_bias"]
    elif mutation == "extra_message":
        document["messages"][0]["hidden"] = "ignored"
    elif mutation == "bool_fraction":
        document["decoding"]["temperature"]["fraction"] = [True, 3]
    elif mutation == "zero_denominator":
        document["decoding"]["temperature"]["fraction"] = [1, 0]
    else:
        document["messages"] = {}
    with pytest.raises(ProviderConfigError):
        worker._deserialize_request(document)


@pytest.mark.parametrize("timeout", [0, -1, True, "3", float("nan"), float("inf")])
def test_invalid_deadline_never_starts_worker(monkeypatch, timeout):
    monkeypatch.setattr(
        worker.subprocess, "run", lambda *args, **kwargs: pytest.fail("invalid dispatch")
    )
    with pytest.raises(ProviderConfigError):
        worker.dispatch_deadline("fixture/model", CandidateRequest(user="task"), 5, timeout)


def test_expired_serialization_budget_never_starts_worker(monkeypatch):
    readings = iter((10.0, 13.0))
    monkeypatch.setattr(worker.time, "monotonic", lambda: next(readings))
    monkeypatch.setattr(
        worker.subprocess, "run", lambda *args, **kwargs: pytest.fail("expired dispatch")
    )
    with pytest.raises(subprocess.TimeoutExpired):
        worker.dispatch_deadline("fixture/model", CandidateRequest(user="task"), 5, 2)


def test_worker_timeout_propagates_without_retry(monkeypatch):
    calls = []

    def run(*args, **kwargs):
        calls.append(kwargs)
        raise subprocess.TimeoutExpired(args[0], kwargs["timeout"])

    monkeypatch.setattr(worker.subprocess, "run", run)
    with pytest.raises(subprocess.TimeoutExpired):
        worker.dispatch_deadline("fixture/model", _request(), 321, 1)
    assert len(calls) == 1


def test_failed_worker_error_does_not_expose_stderr(monkeypatch):
    monkeypatch.setattr(
        worker.subprocess,
        "run",
        lambda *args, **kwargs: SimpleNamespace(
            returncode=1, stdout=b"", stderr=b"private diagnostic"
        ),
    )
    with pytest.raises(ValueError, match="^PROVIDER_WORKER_FAILED$"):
        worker.dispatch_deadline("fixture/model", _request(), 321, 1)


def test_unsupported_request_type_never_starts_worker(monkeypatch):
    monkeypatch.setattr(
        worker.subprocess, "run", lambda *args, **kwargs: pytest.fail("unsupported dispatch")
    )
    with pytest.raises(ProviderConfigError):
        worker.dispatch_deadline("fixture/model", SimpleNamespace(user="task"), 321, 1)

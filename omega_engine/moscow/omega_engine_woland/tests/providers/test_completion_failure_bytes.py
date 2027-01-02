"""Returned transport failures retain bounded octets without inventing HTTP status."""

import base64
from hashlib import sha256

import pytest

from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.attempt import RetryClass, TransportFailure
from omega_engine_woland.domain.providers.types import CandidateRequest, MAX_PROVIDER_REPLY_BYTES, Provider
from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway


def invoke(transport, *, actual_model="fixture/model"):
    gateway = unbudgeted_gateway(provider=Provider.OPENROUTER, model="fixture/model",
        transport=transport, max_output_tokens=256)
    return gateway.complete_result(CandidateRequest("system", "user"),
        provider=Provider.OPENROUTER, model=actual_model)


@pytest.mark.parametrize("raw", [b"invalid JSON", b'{"choices":[]}'])
def test_returned_decoder_and_parser_failures_keep_wire_without_status(raw):
    result = invoke(lambda *args: raw)
    assert isinstance(result, Err)
    metadata = result.error.response_metadata()
    assert base64.b64decode(metadata["raw_reply_base64"]) == raw
    assert metadata["raw_reply_sha256"] == sha256(raw).hexdigest()
    assert metadata["raw_reply_bytes"] == len(raw) and not metadata["raw_reply_truncated"]
    assert "http_status" not in metadata
    assert result.error.attempt_id and result.error.cause is not None


def test_oversized_returned_body_retains_only_bounded_prefix():
    raw = b" " * (MAX_PROVIDER_REPLY_BYTES + 100)
    result = invoke(lambda *args: raw)
    assert isinstance(result, Err)
    metadata = result.error.response_metadata()
    retained = raw[:MAX_PROVIDER_REPLY_BYTES + 1]
    assert base64.b64decode(metadata["raw_reply_base64"]) == retained
    assert metadata["raw_reply_sha256"] == sha256(retained).hexdigest()
    assert metadata["raw_reply_bytes"] == MAX_PROVIDER_REPLY_BYTES + 1
    assert metadata["raw_reply_truncated"] and "http_status" not in metadata


def test_pre_dispatch_refusal_does_not_invent_a_reply():
    sent = []
    result = invoke(lambda *args: sent.append(args), actual_model="unadmitted/model")
    assert isinstance(result, Err) and result.error.response_metadata() == {} and not sent


def test_transport_http_failure_keeps_original_response_and_retry_class():
    failure = TransportFailure("HTTP_ERROR", reply_bytes=b"limited error body", http_status=429,
        retry=RetryClass.OUTCOME_UNKNOWN)
    def transport(*args):
        raise failure
    result = invoke(transport)
    assert isinstance(result, Err) and result.error.cause is failure
    assert result.error.retry == RetryClass.OUTCOME_UNKNOWN
    metadata = result.error.response_metadata()
    assert metadata["http_status"] == 429
    assert base64.b64decode(metadata["raw_reply_base64"]) == b"limited error body"

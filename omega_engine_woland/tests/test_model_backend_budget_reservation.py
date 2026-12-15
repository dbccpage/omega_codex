import base64
import json

import pytest

from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers.adapters.model_backends import get_backend


def test_facade_does_not_turn_absent_token_usage_into_zero():
    backend = get_backend("openrouter")
    raw = json.dumps(
        dict(model="m", choices=[dict(message=dict(content="answer"))], usage={})
    ).encode()
    receipt = backend._retain_receipt(
        dict(
            attempt_state="CompletedCostUnknown",
            provider_wire=dict(raw_reply_base64=base64.b64encode(raw).decode()),
            usage={},
            ok=False,
        ),
        "m",
    )
    assert receipt.prompt_tokens is None and receipt.completion_tokens is None
    assert receipt.total_tokens is None and backend.total_tokens is None


def test_existing_accounted_gateway_reserves_before_actual_facade_call(tmp_path):
    gateway, provider = make_gateway(tmp_path, answer="value", max_output_tokens=256)
    backend = get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    assert backend.complete("task") == "value"
    assert len(provider.calls) == 1
    with gateway.ledger.transaction(gateway.limit) as state:
        assert state["spent"] > 0 and len(state["attempts"]) == 1


@pytest.mark.parametrize("choices", [None, [], [{}], [dict(message={})]])
def test_malformed_reply_keeps_turn_custody_and_raises_provider_error(choices):
    backend = get_backend("openrouter")
    body = dict(model="m", usage=dict(prompt_tokens=3, completion_tokens=4))
    if choices is not None:
        body["choices"] = choices
    raw = json.dumps(body).encode()
    turn = dict(
        attempt_state="CompletedAccountingUnavailable",
        provider_wire=dict(raw_reply_base64=base64.b64encode(raw).decode()),
        usage=dict(cost=0.01),
        ok=False,
    )
    before = json.dumps(turn, sort_keys=True)
    with pytest.raises(ProviderError):
        backend._retain_receipt(turn, "m")
    assert json.dumps(turn, sort_keys=True) == before

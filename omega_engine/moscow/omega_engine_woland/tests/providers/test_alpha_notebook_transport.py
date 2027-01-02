"""The Alpha proposal fixture delegates credential and HTTP ownership."""

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.tests.fixtures.alpha_proposal_device import call_openrouter


@pytest.fixture
def proposal_device():
    """Keep the removed E4 notebook's proposal boundary as a local fixture."""
    return call_openrouter


@pytest.mark.parametrize(
    "environ, env_file",
    [({}, "../engine/.env"), ({"OPENROUTER_API_KEY": "synthetic-key"}, None)],
)
def test_notebook_uses_owned_transport_and_bounded_reply(proposal_device, environ, env_file):
    calls = []

    def send(model, request, max_tokens):
        calls.append((model, request, max_tokens))
        return b'{"choices":[{"message":{"content":"  a proposal  "}}]}'

    def transport(**kwargs):
        assert kwargs == {"env_file": env_file, "environ": environ, "timeout": 60}
        assert kwargs["environ"] is environ
        return Ok(send)

    assert proposal_device("suggest a form", "test-model", transport=transport, environ=environ) == "a proposal"
    assert len(calls) == 1
    model, request, max_tokens = calls[0]
    assert model == "test-model" and request.user == "suggest a form"
    assert "cannot change any state" in request.system
    assert max_tokens == 256


def test_notebook_refuses_unavailable_credentials(proposal_device):
    with pytest.raises(RuntimeError, match="credential unavailable"):
        proposal_device("suggest a form", "test-model", transport=lambda **kwargs: Err("missing"), environ={})

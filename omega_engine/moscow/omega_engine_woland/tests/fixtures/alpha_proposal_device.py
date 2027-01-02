"""E4 proposal-device fixture, reconstructed from the retired Alpha notebook.

The transport and environment are injected so the boundary can be checked
without credentials or a network call.
"""

import json

from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.types import CandidateRequest


def call_openrouter(prompt, model, *, transport, environ):
    env_file = None if environ.get("OPENROUTER_API_KEY") else "../engine/.env"
    resolved = transport(env_file=env_file, environ=environ, timeout=60)
    if isinstance(resolved, Err):
        raise RuntimeError("OpenRouter credential unavailable; configure OPENROUTER_API_KEY")
    system = (
        "You are a proposal device for an auditable engine that separates "
        "proposal, evaluation, and authorization. You cannot change any state. "
        "Reply with ONE short suggestion, one or two plain sentences, nothing else."
    )
    raw = resolved.value(model, CandidateRequest(system=system, user=prompt), 256)
    return json.loads(raw.decode())["choices"][0]["message"]["content"].strip()

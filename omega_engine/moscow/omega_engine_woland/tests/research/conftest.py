"""Explicit typed-prose fixtures and default research domain port wiring."""

import json
import pytest
from omega_engine_woland.runtime import wire_research_protocols

wire_research_protocols()


@pytest.fixture
def pfp_prose_fixture(monkeypatch):
    import omega_engine_woland.infrastructure.providers.gateway as gateway

    original = gateway.fixture_openai_compat_payload

    def payload(request, *, provider, model):
        result = original(request, provider=provider, model=model)
        try:
            task = json.loads(request.user)
        except (TypeError, ValueError):
            return result
        if type(task) is not dict or "input_sha256" not in task:
            return result
        answer = f"[FIXTURE {provider.value}] sys_len={len(task['objective'])} user_len={len(task['input']['prompt'])}"
        reply = {key: task[key] for key in ("task_id", "attempt_id", "input_sha256")}
        reply["answer"] = answer
        result["choices"][0]["message"]["content"] = json.dumps(reply)
        return result

    monkeypatch.setattr(gateway, "fixture_openai_compat_payload", payload)


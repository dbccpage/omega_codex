"""The public research gateway must check actual PFP replies before storage."""

import base64
import json
from types import SimpleNamespace

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.entrypoints.research.http_api import configure_oears, create_research_router


def _unbudgeted_sender(*, wrong_task=False, cost=0.000007):
    from omega_engine_woland.domain.providers.types import Provider
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway

    calls = []

    def send(provider, model, request):
        calls.append(request)
        public = json.loads(request.user)
        envelope = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        if wrong_task:
            envelope["task_id"] = "another-task"
        envelope["answer"] = "A scoped research proposal."
        return json.dumps({"id": "synthetic-research", "model": model,
            "choices": [{"message": {"content": json.dumps(envelope)}, "finish_reason": "stop"}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 20, "cost": cost}}).encode()

    return unbudgeted_gateway(provider=Provider.OPENROUTER, model="vendor/model",
        transport=send, max_output_tokens=256), calls


def test_stage_unbudgeted_sender_refuses_before_dispatch(monkeypatch):
    from omega_engine_woland.domain.providers.types import CandidateRequest, ProviderConfigError
    from omega_engine_woland.infrastructure.research.stage_routes import (
        code_rust_propose_default_route, run_propose_for_route,
    )

    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "vendor/model")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "openrouter")
    gateway, calls = _unbudgeted_sender()
    with pytest.raises(ProviderConfigError, match="ACCOUNTED_GATEWAY_REQUIRED"):
        run_propose_for_route(gateway, code_rust_propose_default_route(), CandidateRequest("s", "u"))
    assert calls == []


@pytest.mark.parametrize("endpoint", ["candidate", "propose"])
def test_http_unbudgeted_sender_refuses_before_dispatch_or_job_transition(tmp_path, endpoint):
    gateway, calls = _unbudgeted_sender()
    store = configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)
    job_id = None
    if endpoint == "candidate":
        path = "/api/woland/research/candidate"
        body = {"user": "Improve this claim.", "provider": "openrouter", "model": "vendor/model"}
    else:
        paper = tmp_path / "paper"
        paper.mkdir()
        (paper / "demo.md").write_text("# Demo\n", encoding="utf-8")
        created = client.post("/api/woland/research/jobs", json={
            "operator_id": "ooutwire", "paper_stem": "demo", "paper_root": str(paper)})
        assert created.status_code == 200, created.text
        job_id = created.json()["job"]["job_id"]
        path = f"/api/woland/research/jobs/{job_id}/propose"
        body = {"proposal_text": "Improve this claim.", "use_gateway": True,
            "provider": "openrouter", "model": "vendor/model"}
    before = {path.relative_to(store.root): path.read_bytes() for path in store.root.rglob("*") if path.is_file()}
    response = client.post(path, json=body)
    assert response.status_code == 400, response.text
    assert "ACCOUNTED_GATEWAY_REQUIRED" in str(response.json()["detail"])
    assert calls == []
    assert {path.relative_to(store.root): path.read_bytes() for path in store.root.rglob("*") if path.is_file()} == before
    if job_id:
        assert store.load_job(job_id).state.value == "DRAFT"


def _bound_gateway(tmp_path, monkeypatch, *, wrong_task=False, receipt_available=True):
    if not receipt_available:
        underlying, calls = _unbudgeted_sender(wrong_task=wrong_task)
        gateway = EstimatedBudgetGateway(underlying, model="vendor/model",
            price={"catalog_sha256": "synthetic-price", "row": {"id": "vendor/model",
                "pricing": {"prompt": "0.0000001", "completion": "0.0000001"}}},
            limit_microusd=50000, max_calls=4, accounting_path=tmp_path / "budget.sqlite3")
        return gateway, SimpleNamespace(calls=calls, provider="openrouter", model="vendor/model")

    import omega_engine_woland.infrastructure.providers.gateway as gateway_module
    original = gateway_module.fixture_openai_compat_payload
    observed = SimpleNamespace(calls=[], raw="", provider="fixture", model="fixture-model")

    def payload(request, *, provider, model):
        public = json.loads(request.user)
        observed.calls.append(request)
        envelope = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        if wrong_task:
            envelope["task_id"] = "another-task"
        observed.raw = json.dumps({**envelope, "answer": "A scoped research proposal."})
        result = original(request, provider=provider, model=model)
        result["choices"][0]["message"]["content"] = observed.raw
        return result

    monkeypatch.setattr(gateway_module, "fixture_openai_compat_payload", payload)
    return OearsLlmGateway.builtin(), observed


@pytest.mark.parametrize("endpoint", ["candidate", "propose"])
@pytest.mark.parametrize("wrong_task", [False, True])
@pytest.mark.parametrize("receipt_available", [False, True])
def test_research_http_pfp_binding_and_charged_refusal(tmp_path, monkeypatch, endpoint, wrong_task, receipt_available):
    gateway, observed = _bound_gateway(tmp_path, monkeypatch,
        wrong_task=wrong_task, receipt_available=receipt_available)
    configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)
    if endpoint == "candidate":
        path = "/api/woland/research/candidate"
        body = {"system": "Offer a research proposal.", "user": "Improve this claim.",
            "provider": observed.provider, "model": observed.model}
    else:
        paper = tmp_path / "paper"
        paper.mkdir()
        (paper / "demo.md").write_text("# Demo\n", encoding="utf-8")
        created = client.post("/api/woland/research/jobs", json={
            "operator_id": "ooutwire", "paper_stem": "demo", "paper_root": str(paper)})
        assert created.status_code == 200, created.text
        path = f"/api/woland/research/jobs/{created.json()['job']['job_id']}/propose"
        body = {"proposal_text": "Improve this claim.", "use_gateway": True,
            "provider": observed.provider, "model": observed.model}
    response = client.post(path, json=body)
    assert len(observed.calls) == 1
    if wrong_task:
        assert response.status_code == 400
        detail = response.json()["detail"]
        if receipt_available:
            assert detail["budget_receipt"]["cost_microusd"] == gateway.policy.budget.spent_microusd > 0
        else:
            assert detail["budget_receipt"] is None
        raw = base64.b64decode(detail["pfp"]["raw_reply_base64"]).decode()
        assert json.loads(raw)["task_id"] == "another-task"
        if receipt_available:
            assert raw == observed.raw
        else:
            wire = gateway.raw_reply(detail["pfp"]["binding"]["attempt_id"])
            assert json.loads(wire)["choices"][0]["message"]["content"] == raw
            with gateway.ledger.transaction(gateway.limit) as state:
                assert state["spent"] == 7
    else:
        assert response.status_code == 200, response.text
        data = response.json()
        output = data["candidate"]["content"] if endpoint == "candidate" else data["proposal_text"]
        assert output == "A scoped research proposal."
        pfp = data["pfp"] if endpoint == "candidate" else data["gateway"]["pfp"]
        assert pfp["evidence_grade"] == "UNVERIFIED"
        assert pfp["schema_valid"] is True


@pytest.mark.parametrize("endpoint", ["candidate", "propose"])
@pytest.mark.parametrize("provider", ["anthropic", "gemini", "local"])
def test_retired_http_executor_refuses_before_gateway_or_job_transition(tmp_path, endpoint, provider):
    gateway, calls = _unbudgeted_sender()
    store = configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)
    job_id = None
    if endpoint == "candidate":
        path = "/api/woland/research/candidate"
        body = {"user": "Improve this claim.", "provider": provider}
    else:
        paper = tmp_path / "paper"
        paper.mkdir()
        (paper / "demo.md").write_text("# Demo\n", encoding="utf-8")
        created = client.post("/api/woland/research/jobs", json={
            "operator_id": "ooutwire", "paper_stem": "demo", "paper_root": str(paper)})
        assert created.status_code == 200, created.text
        job_id = created.json()["job"]["job_id"]
        path = f"/api/woland/research/jobs/{job_id}/propose"
        body = {"proposal_text": "Improve this claim.", "use_gateway": True, "provider": provider}
    response = client.post(path, json=body)
    assert response.status_code == 400, response.text
    assert "WOLAND_EXECUTOR_RETIRED" in str(response.json()["detail"])
    assert "OpenRouter" in str(response.json()["detail"])
    assert calls == []
    if job_id:
        assert store.load_job(job_id).state.value == "DRAFT"


def test_http_openrouter_uses_same_pfp_gateway_without_substitution(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway

    gateway, provider = make_gateway(tmp_path, model="chosen-model", answer="A scoped research proposal.")
    configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    response = TestClient(app).post("/api/woland/research/candidate", json={
        "user": "Improve this claim.", "provider": "openrouter", "model": "chosen-model"})
    assert response.status_code == 200, response.text
    assert len(provider.calls) == 1
    assert response.json()["candidate"]["provider"] == "openrouter"
    assert response.json()["candidate"]["model"] == "chosen-model"
    assert response.json()["pfp"]["schema_valid"] is True


@pytest.mark.parametrize("first_route", ["stage", "http"])
@pytest.mark.parametrize("cost", [0.000001, None])
def test_stage_and_http_share_call_allowance_unknown_cost_and_restart(tmp_path, monkeypatch, first_route, cost):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
    from omega_engine_woland.domain.providers.types import CandidateRequest
    from omega_engine_woland.infrastructure.research.stage_routes import (
        code_rust_propose_default_route, run_propose_for_route,
    )

    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "vendor/model")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "openrouter")
    gateway, provider = make_gateway(tmp_path, max_calls=1, cost=cost, answer="A scoped research proposal.")
    store = configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)

    def invoke(route):
        if route == "http":
            response = client.post("/api/woland/research/candidate", json={
                "user": "Improve this claim.", "provider": "openrouter", "model": "vendor/model"})
            return response.status_code == 200, response.json()
        try:
            candidate, receipt = run_propose_for_route(gateway, code_rust_propose_default_route(),
                CandidateRequest("s", "Improve this claim."))
            return True, {"candidate": candidate, "pfp": receipt["pfp"]}
        except ValueError as error:
            return False, {"error": str(error), "pfp": getattr(error, "checked", None)}

    succeeded, result = invoke(first_route)
    assert succeeded is (cost is not None)
    checked = result["pfp"] if first_route == "stage" or succeeded else result["detail"]["pfp"]
    assert checked["raw_reply_base64"]
    if cost is None:
        assert checked["attempt_state"] == "CompletedCostUnknown"
        assert base64.b64decode(checked["provider_wire"]["raw_reply_base64"]) == provider.raw
    second_succeeded, second = invoke("http" if first_route == "stage" else "stage")
    assert second_succeeded is False
    reason = "UNRECONCILED_ATTEMPT" if cost is None else "CALL_ALLOWANCE_EXHAUSTED"
    assert reason in str(second)
    assert len(provider.calls) == 1

    gateway, reopened_provider = make_gateway(tmp_path, max_calls=1, cost=cost, answer="Unsent proposal.")
    configure_oears(store_root=store.root, gateway=gateway)
    succeeded, reopened = invoke("http")
    assert succeeded is False and reason in str(reopened)
    assert reopened_provider.calls == []


def test_durable_gateway_http_and_stage_share_the_same_allowance(tmp_path, monkeypatch):
    from omega_engine_pfp.tests.test_durable_run_budget import MODEL, SyntheticTransport, bind
    from omega_engine_woland.domain.providers.types import CandidateRequest
    from omega_engine_woland.infrastructure.research.stage_routes import (
        code_rust_propose_default_route, run_propose_for_route,
    )

    class ResearchTransport(SyntheticTransport):
        def dispatch(self, admitted):
            raw = json.loads(super().dispatch(admitted))
            public = json.loads(admitted.request.user)
            answer = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
            raw["choices"][0]["message"]["content"] = json.dumps({**answer, "answer": "A scoped research proposal."})
            return json.dumps(raw).encode()

    gateway, provider = bind(tmp_path, ResearchTransport(), max_calls=1)
    configure_oears(store_root=tmp_path / "store", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    response = TestClient(app).post("/api/woland/research/candidate", json={
        "user": "Improve this claim.", "provider": "openrouter", "model": MODEL})
    assert response.status_code == 200, response.text
    assert response.json()["candidate"]["content"] == "A scoped research proposal."
    binding = response.json()["pfp"]["binding"]
    assert json.loads(gateway.raw_reply(binding["attempt_id"]))["choices"][0]["message"]["content"] == (
        base64.b64decode(response.json()["pfp"]["raw_reply_base64"]).decode())
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", MODEL)
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "openrouter")
    with pytest.raises(ValueError, match="CALL_ALLOWANCE_EXHAUSTED"):
        run_propose_for_route(gateway, code_rust_propose_default_route(), CandidateRequest("s", "u"))
    assert len(provider.calls) == 1


def test_manual_ide_proposal_does_not_require_or_replace_a_provider(tmp_path):
    configure_oears(store_root=tmp_path / "store", gateway=None)
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)
    paper = tmp_path / "paper"
    paper.mkdir()
    (paper / "demo.md").write_text("# Demo\n", encoding="utf-8")
    created = client.post("/api/woland/research/jobs", json={
        "operator_id": "ooutwire", "paper_stem": "demo", "paper_root": str(paper)})
    job_id = created.json()["job"]["job_id"]
    response = client.post(f"/api/woland/research/jobs/{job_id}/propose", json={
        "proposal_text": "Current-IDE candidate text.", "use_gateway": False, "provider": "local"})
    assert response.status_code == 200, response.text
    assert response.json()["proposal_text"] == "Current-IDE candidate text."
    assert response.json()["gateway"] == {}

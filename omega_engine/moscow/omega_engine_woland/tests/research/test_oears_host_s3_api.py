"""EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s3 — FastAPI OEARS shell (TestClient)."""

from __future__ import annotations

from pathlib import Path

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.entrypoints.research.http_api import (
    configure_oears,
    create_research_router,
)


@pytest.fixture()
def client(tmp_path: Path):
    configure_oears(
        store_root=tmp_path / "store",
        gateway=OearsLlmGateway.builtin(budget_microusd=1_000_000),
    )
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app)


def test_health_authority_none(client: TestClient):
    r = client.get("/api/woland/research/health")
    assert r.status_code == 200
    body = r.json()
    assert body["ok"] is True
    assert body["service"] == "woland-research"
    assert body["authority_effect"] == "None"
    assert body["claims_global_green"] is False
    assert str(body["sprint"]).startswith("sprint-ort-oears-v1-s")


def test_retired_api_prefix_is_not_registered(client: TestClient):
    response = client.get("/api/oears/health")
    assert response.status_code == 404
    assert response.json() == {"detail": "Not Found"}


def test_full_job_flow_via_api_is_refusal_only(client: TestClient):
    r = client.post(
        "/api/woland/research/jobs",
        json={"operator_id": "ooutwire", "paper_stem": "demo_paper"},
    )
    assert r.status_code == 200
    job = r.json()["job"]
    jid = job["job_id"]
    assert job["state"] == "DRAFT"

    # apply without auth refused
    bad = client.post(
        f"/api/woland/research/jobs/{jid}/apply",
        json={"relative_path": "demo_paper.md", "new_content": "x"},
    )
    assert bad.status_code == 400

    prop = client.post(
        f"/api/woland/research/jobs/{jid}/propose",
        json={"proposal_text": "fix claim C1", "use_gateway": False},
    )
    assert prop.status_code == 200
    assert prop.json()["job"]["state"] == "AWAITING_HUMAN"

    auth = client.post(
        f"/api/woland/research/jobs/{jid}/authorize",
        json={"operator_id": "ooutwire", "decision": "ACCEPT", "note": "ok"},
    )
    assert auth.status_code == 403

    applied = client.post(
        f"/api/woland/research/jobs/{jid}/apply",
        json={
            "relative_path": "demo_paper.md",
            "new_content": "# Demo paper\n\npatched\n",
        },
    )
    assert applied.status_code == 400
    state = client.get(f"/api/woland/research/jobs/{jid}").json()["job"]
    assert state["state"] == "AWAITING_HUMAN"


def test_agent_operator_authorize_refused(client: TestClient):
    jid = client.post(
        "/api/woland/research/jobs",
        json={"operator_id": "ooutwire", "paper_stem": "p"},
    ).json()["job"]["job_id"]
    client.post(
        f"/api/woland/research/jobs/{jid}/propose",
        json={"proposal_text": "x"},
    )
    r = client.post(
        f"/api/woland/research/jobs/{jid}/authorize",
        json={"operator_id": "agent", "decision": "ACCEPT"},
    )
    assert r.status_code == 403


def test_gateway_candidate_fixture(client: TestClient):
    r = client.post(
        "/api/woland/research/candidate",
        json={"user": "propose an edit", "provider": "fixture"},
    )
    assert r.status_code == 200
    body = r.json()
    assert body["authority_effect"] == "None"
    assert body["candidate"]["claims_global_green"] is False
    assert "FIXTURE" in body["candidate"]["content"] or body["candidate"]["content"]
    assert body["budget_receipt"]["cost_microusd"] >= 0


def test_gateway_unallowlisted_refused(client: TestClient):
    r = client.post(
        "/api/woland/research/candidate",
        json={"user": "x", "provider": "openai", "model": "gpt-4o"},
    )
    assert r.status_code == 400


def test_propose_with_gateway(client: TestClient):
    jid = client.post(
        "/api/woland/research/jobs",
        json={"operator_id": "ooutwire", "paper_stem": "g"},
    ).json()["job"]["job_id"]
    r = client.post(
        f"/api/woland/research/jobs/{jid}/propose",
        json={
            "proposal_text": "improve lead sentence",
            "use_gateway": True,
            "provider": "fixture",
        },
    )
    assert r.status_code == 200
    body = r.json()
    assert body["job"]["state"] == "AWAITING_HUMAN"
    assert body["gateway"]["provider"] == "fixture"
    assert body["gateway"]["budget_receipt"]["authority_effect"] == "None"

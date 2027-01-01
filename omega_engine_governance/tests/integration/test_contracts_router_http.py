"""Integration test for governance contracts HTTP endpoints."""

from __future__ import annotations

from fastapi.testclient import TestClient
from pathlib import Path

from omega_engine_governance.frontend.api.main import app

client = TestClient(app)


def test_import_boundary_status_endpoint() -> None:
    response = client.get("/api/contracts/import-boundary/status")
    assert response.status_code == 200
    data = response.json()
    assert data["status"] == "ACTIVE"
    assert data["service"] == "contract_import_boundary_enforcement"


def test_import_boundary_audit_endpoint_with_explicit_paths(tmp_path: Path) -> None:
    test_file = tmp_path / "valid_sample.py"
    test_file.write_text("import json\n", encoding="utf-8")

    response = client.post(
        "/api/contracts/import-boundary/audit",
        json={"repo_root": str(tmp_path), "paths": [str(test_file)]},
    )
    assert response.status_code == 200
    data = response.json()
    assert data["status"] == "CLEAN"
    assert data["scanned_files"] == 1
    assert data["violations"] == []


def test_import_boundary_audit_endpoint_nonexistent_root() -> None:
    response = client.post(
        "/api/contracts/import-boundary/audit",
        json={"repo_root": "C:/nonexistent/invalid/repo/path/12345"},
    )
    assert response.status_code == 400

"""EPIC-ORT-OEARS-V1 S6 — stage pipeline driver + package ZIP export."""

from __future__ import annotations

import hashlib
import io
import json
import zipfile
from pathlib import Path

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_woland.entrypoints.research.http_api import (
    configure_oears,
    create_research_router,
)
from omega_engine_woland.infrastructure.research.store import JobStore
from omega_engine_woland.use_cases.research.package_export import (
    PackageExportError,
    export_package_zip,
)
from omega_engine_woland.use_cases.research.stage_driver import (
    RIP_PAPERS_STAGE_PIPELINE,
    StageDriver,
    StageDriverError,
    StageReceipt,
    catalog,
    get_stage,
)


@pytest.fixture(autouse=True)
def composed_research_ports():
    from omega_engine_woland.runtime import wire_research_protocols

    wire_research_protocols()


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "pkg"
    root.mkdir()
    (root / "paper.md").write_text(
        "# S6 paper\n\nBody for zip export.\n\n$$x=1$$\n", encoding="utf-8"
    )
    (root / "README.md").write_text("readme\n", encoding="utf-8")
    (root / "_support").mkdir()
    (root / "_support" / "note.md").write_text("support\n", encoding="utf-8")
    # secrets/cache must not export
    (root / ".env").write_text("SECRET=1\n", encoding="utf-8")
    (root / "__pycache__").mkdir()
    (root / "__pycache__" / "x.pyc").write_bytes(b"\0\0")
    # charter: agent receipts off public face
    for agent_dir in ("dev_rips", "rt", "scratchpad"):
        d = root / "docs" / agent_dir
        d.mkdir(parents=True)
        (d / "secret_receipt.yaml").write_text("agent_only: true\n", encoding="utf-8")
    return root


def test_stage_catalog_core_graph_ordered():
    cats = catalog()
    assert len(cats) == 7
    assert len(RIP_PAPERS_STAGE_PIPELINE) == 7
    assert cats[0]["stage_id"] == "stage_0_redteam"
    assert cats[4]["stage_id"] == "stage_4_release_preflight"
    assert cats[5]["stage_id"] == "stage_5_build_public_object"
    assert cats[-1]["stage_id"] == "stage_omega_omc"
    assert cats[1]["skill_id"] == "paper-improver"
    assert cats[5]["skill_id"] == "paper-build"
    assert cats[6]["skill_id"] == "omega-old-man-chatgpt-red-team"
    for c in cats:
        assert c["authority_effect"] == "None"
        assert c["execution"] == "receipts_only"
    with pytest.raises(StageDriverError, match="unknown stage"):
        get_stage("stage_99_fake")


def test_stage_receipt_refuses_global_green(tmp_path: Path):
    with pytest.raises(StageDriverError, match="GlobalGreen"):
        StageReceipt(
            receipt_id="r1",
            job_id="j",
            stage_id="stage_1_improver",
            skill_id="paper-improver",
            result_token="x",
            status="COMPLETED",
            claims_global_green=True,
        )
    driver = StageDriver(tmp_path / "job")
    rec = StageReceipt.issue(
        job_id="j",
        stage_id="stage_0_redteam",
        status="COMPLETED",
        result_token="REDTEAM_DONE",
        residual_open_ids=["R1"],
    )
    driver.append_receipt(rec)
    rows = driver.list_receipts()
    assert len(rows) == 1
    assert rows[0]["status"] == "COMPLETED"
    assert "stage_0_redteam" in driver.completed_stage_ids()
    st = driver.pipeline_status(current_stage_id="stage_1_improver")
    assert st["completed_count"] == 1
    assert st["stages"][0]["state"] == "DONE"
    assert st["stages"][1]["state"] == "ACTIVE"
    assert st["authority_effect"] == "None"


def test_store_pipeline_begin_complete_advance(tmp_path: Path, paper_pkg: Path):
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="s6p", paper_root=paper_pkg
    )
    job, rec, status = store.begin_pipeline_stage(job.job_id)
    assert rec.status == "STARTED"
    assert job.stage_id == "stage_0_redteam"
    assert status["stages"][0]["state"] == "ACTIVE"
    job, rec2, status2 = store.complete_pipeline_stage(
        job.job_id,
        residual_open_ids=["PL-OE036-1"],
        note="redteam closed dialog",
    )
    assert rec2.status == "COMPLETED"
    assert "PL-OE036-1" in job.residual_open_ids
    assert status2["completed_count"] == 1

    job, status3 = store.advance_pipeline(job.job_id, complete_current=False)
    assert job.stage_id == "stage_1_improver"
    assert status3["advanced_to"] == "stage_1_improver"

    # Drain remaining stages
    for _ in range(10):
        job, st = store.advance_pipeline(job.job_id)
        if st.get("pipeline_exhausted"):
            break
    assert st["all_stages_done"] is True
    assert job.state.value in ("COMPLETE", "RUNNING", "SNAPSHOTTED")


def test_export_package_zip_manifest_and_skips(tmp_path: Path, paper_pkg: Path):
    dest = tmp_path / "out" / "pkg.zip"
    receipt = export_package_zip(
        paper_root=paper_pkg,
        dest_zip=dest,
        package_id="pkg1",
        paper_stem="paper",
        job_id="job1",
    )
    assert dest.is_file()
    assert receipt.authority_effect == "None"
    assert receipt.claims_global_green is False
    assert receipt.file_count >= 2
    assert len(receipt.tree_sha256) == 64
    assert len(receipt.zip_sha256) == 64

    with zipfile.ZipFile(dest, "r") as zf:
        names = set(zf.namelist())
        assert "paper.md" in names
        assert "_support/note.md" not in names
        assert ".env" not in names
        assert not any(n.endswith(".pyc") for n in names)
        assert not any(
            "dev_rips" in n or "/rt/" in n.replace("\\", "/") or "scratchpad" in n
            for n in names
        )
        assert "oears_export_manifest.json" in names
        man = json.loads(zf.read("oears_export_manifest.json"))
        assert man["tree_sha256"] == receipt.tree_sha256
        assert man["authority_effect"] == "None"
        assert man["claims_global_green"] is False

    # Deterministic tree hash across re-export
    dest2 = tmp_path / "out" / "pkg2.zip"
    r2 = export_package_zip(
        paper_root=paper_pkg, dest_zip=dest2, package_id="pkg1", paper_stem="paper"
    )
    assert r2.tree_sha256 == receipt.tree_sha256


def test_export_refuses_oversize(tmp_path: Path, paper_pkg: Path):
    with pytest.raises(PackageExportError, match="too large"):
        export_package_zip(
            paper_root=paper_pkg,
            dest_zip=tmp_path / "big.zip",
            max_total_bytes=10,
        )


def test_export_uses_injected_hash_and_maps_carrier_failure_without_zip_writes(tmp_path, paper_pkg):
    from omega_engine_woland.domain.research.paper_run_graph import PaperRunGraphError

    calls = []

    class Carrier:
        def compute_tree_hash(self, root):
            calls.append(root)
            return "b" * 64

    dest = tmp_path / "injected.zip"
    receipt = export_package_zip(paper_root=paper_pkg, dest_zip=dest, carrier_port=Carrier())
    assert receipt.tree_sha256 == "b" * 64
    assert calls == [paper_pkg.resolve()]
    with zipfile.ZipFile(dest) as package:
        manifest = json.loads(package.read("oears_export_manifest.json"))
    assert manifest["tree_sha256"] == "b" * 64

    class RefusingCarrier:
        def compute_tree_hash(self, root):
            raise PaperRunGraphError("pinned carrier unavailable")

    retained = dest.read_bytes()
    with pytest.raises(PackageExportError, match="pinned carrier unavailable"):
        export_package_zip(paper_root=paper_pkg, dest_zip=dest, carrier_port=RefusingCarrier())
    assert dest.read_bytes() == retained


def test_store_export_job_zip(tmp_path: Path, paper_pkg: Path):
    store = JobStore(tmp_path / "store")
    job = store.create_job(
        operator_id="ooutwire", paper_stem="s6zip", paper_root=paper_pkg
    )
    job, exp = store.export_job_zip(job.job_id)
    assert Path(exp.zip_path).is_file()
    assert exp.job_id == job.job_id
    meta = list((store.job_dir(job.job_id) / "exports").glob("*.json"))
    assert len(meta) == 1


def test_api_pipeline_and_zip(tmp_path: Path, paper_pkg: Path):
    configure_oears(store_root=tmp_path / "api_store")
    app = FastAPI()
    app.include_router(create_research_router())
    client = TestClient(app)

    health = client.get("/api/woland/research/health")
    assert health.status_code == 200
    body = health.json()
    assert body["ok"] is True
    assert body["authority_effect"] == "None"
    assert body["sprint"].startswith("sprint-ort-oears-v1-s")
    assert "stage_pipeline" in body["features"]
    assert "package_zip_export" in body["features"]

    cat = client.get("/api/woland/research/stages/catalog")
    assert cat.status_code == 200
    assert cat.json()["count"] == 7

    created = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "api_s6",
            "paper_root": str(paper_pkg),
        },
    )
    assert created.status_code == 200
    jid = created.json()["job"]["job_id"]

    begin = client.post(
        f"/api/woland/research/jobs/{jid}/pipeline/begin",
        json={"stage_id": "", "note": "start pipeline"},
    )
    assert begin.status_code == 200
    assert begin.json()["receipt"]["status"] == "STARTED"
    assert begin.json()["job"]["stage_id"] == "stage_0_redteam"

    done = client.post(
        f"/api/woland/research/jobs/{jid}/pipeline/complete_stage",
        json={
            "result_token": "REDTEAM_OK",
            "residual_open_ids": ["R-OPEN"],
            "note": "dialog closed",
        },
    )
    assert done.status_code == 200
    assert done.json()["pipeline"]["completed_count"] == 1

    pipe = client.get(f"/api/woland/research/jobs/{jid}/pipeline")
    assert pipe.status_code == 200
    assert pipe.json()["pipeline"]["total_count"] == 7

    adv = client.post(
        f"/api/woland/research/jobs/{jid}/pipeline/advance",
        json={"complete_current": False},
    )
    assert adv.status_code == 200
    assert adv.json()["job"]["stage_id"] == "stage_1_improver"

    z = client.post(f"/api/woland/research/jobs/{jid}/export/zip")
    assert z.status_code == 200
    exp = z.json()["export"]
    assert exp["authority_effect"] == "None"
    assert Path(exp["zip_path"]).is_file()

    meta = client.get(f"/api/woland/research/jobs/{jid}/export/meta")
    assert meta.status_code == 200
    dashboard = client.get(f"/api/woland/research/jobs/{jid}/dashboard")
    assert dashboard.status_code == 200
    download_links = (
        ("export response", z.json()["download_path"]),
        ("export metadata", meta.json()["download_path"]),
        ("dashboard", dashboard.json()["export"]["download_path"]),
    )
    for source, download_path in download_links:
        assert download_path == (f"/api/woland/research/jobs/{jid}/export/download"), (
            source
        )
        # Follow the producer's link, not a separately reconstructed URL.
        dl = client.get(download_path)
        assert dl.status_code == 200, source
        assert dl.headers["content-type"].startswith("application/zip")
        assert len(dl.content) > 20
        assert hashlib.sha256(dl.content).hexdigest() == exp["zip_sha256"]
        with zipfile.ZipFile(io.BytesIO(dl.content)) as archive:
            assert archive.read("paper.md") == (paper_pkg / "paper.md").read_bytes()
            assert ".env" not in archive.namelist()
            manifest = json.loads(archive.read("oears_export_manifest.json"))
            assert manifest["authority_effect"] == "None"
            assert manifest["tree_sha256"] == exp["tree_sha256"]

    retired = client.get(f"/api/oears/jobs/{jid}/export/download")
    assert retired.status_code == 404
    assert retired.json() == {"detail": "Not Found"}

    free = client.post(
        "/api/woland/research/export/zip",
        json={
            "paper_root": str(paper_pkg),
            "package_id": "free1",
            "paper_stem": "paper",
        },
    )
    assert free.status_code == 200
    assert free.json()["export"]["file_count"] >= 2

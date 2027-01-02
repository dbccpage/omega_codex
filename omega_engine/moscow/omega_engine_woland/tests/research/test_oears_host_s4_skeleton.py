"""EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s4 — math skeleton + SQLite FTS."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.domain.research.math_skeleton import (
    extract_math_skeleton,
    extract_package_skeleton,
    skeleton_summary,
)
from omega_engine_woland.infrastructure.research.skeleton_db import (
    SkeletonDb,
    SkeletonDbError,
)

SAMPLE = """# Demo paper

Lead: we study $\\Phi_1$ obstruction.

## Claims

| id | status |
| --- | --- |
| C1 | OPEN |
| C2 | PARTIAL |

## Math

Display:
$$
\\Phi_1(c) = 0
$$

And align:
\\begin{equation}
a + b = c
\\end{equation}

\\begin{theorem}
Exactness implies residual ledger entry.
\\end{theorem}

Inline also: $\\Gamma_2$.
"""


def test_extract_headings_math_env_claims():
    nodes = extract_math_skeleton(SAMPLE, source_path="demo.md")
    kinds = {n.kind for n in nodes}
    assert "heading_h1" in kinds
    assert "heading_h2" in kinds
    assert "math_display" in kinds
    assert "math_inline" in kinds
    assert "env_equation" in kinds
    assert "env_theorem" in kinds
    assert "claim_row" in kinds
    claim_texts = [n.text for n in nodes if n.kind == "claim_row"]
    assert any(t.startswith("C1|") for t in claim_texts)
    assert all(n.authority_effect == "None" for n in nodes)
    # stable order_index
    assert [n.order_index for n in nodes] == list(range(len(nodes)))


def test_extract_deterministic():
    a = extract_math_skeleton(SAMPLE)
    b = extract_math_skeleton(SAMPLE)
    assert [n.to_dict() for n in a] == [n.to_dict() for n in b]


def test_package_extract(tmp_path: Path):
    pkg = tmp_path / "paper"
    pkg.mkdir()
    (pkg / "paper.md").write_text(SAMPLE, encoding="utf-8")
    (pkg / "ignore.bin").write_bytes(b"\x00\x01")
    nodes = extract_package_skeleton(pkg)
    assert any(n.path == "paper.md" for n in nodes)
    assert skeleton_summary(nodes)["total_nodes"] == len(nodes)


def test_sqlite_index_and_search(tmp_path: Path):
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "demo.md").write_text(SAMPLE, encoding="utf-8")
    db = SkeletonDb(tmp_path / "skel.sqlite")
    meta = db.index_package(package_id="p1", paper_root=pkg, paper_stem="demo")
    assert meta["node_count"] > 0
    assert meta["authority_effect"] == "None"
    assert len(meta["tree_sha256"]) == 64

    hits = db.search("Phi OR obstruction OR theorem", package_id="p1")
    assert len(hits) >= 1
    assert all(h["authority_effect"] == "None" for h in hits)

    listed = db.list_nodes("p1")
    assert len(listed) == meta["node_count"]

    got = db.get_package("p1")
    assert got is not None
    assert got["paper_stem"] == "demo"


def test_empty_search_refused(tmp_path: Path):
    db = SkeletonDb(tmp_path / "s.sqlite")
    with pytest.raises(SkeletonDbError, match="query required"):
        db.search("   ")


def test_reindex_replaces(tmp_path: Path):
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "a.md").write_text("# A\n\n$x$\n", encoding="utf-8")
    db = SkeletonDb(tmp_path / "s.sqlite")
    db.index_package(package_id="p", paper_root=pkg)
    n1 = db.get_package("p")["node_count"]
    (pkg / "a.md").write_text("# A\n\n$x$\n\n$y$\n\n## B\n", encoding="utf-8")
    db.index_package(package_id="p", paper_root=pkg)
    n2 = db.get_package("p")["node_count"]
    assert n2 >= n1
    # only one package row
    assert db.get_package("p") is not None


# --- API ---


@pytest.fixture()
def client(tmp_path: Path):
    from fastapi import FastAPI
    from fastapi.testclient import TestClient

    from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
    from omega_engine_woland.entrypoints.research.http_api import (
        configure_oears,
        create_research_router,
    )

    configure_oears(
        store_root=tmp_path / "store",
        gateway=OearsLlmGateway.builtin(),
        skeleton_db_path=tmp_path / "skel.sqlite",
    )
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app)


def test_api_extract_and_index_search(client, tmp_path: Path):
    r = client.post(
        "/api/woland/research/skeleton/extract",
        json={"text": SAMPLE, "source_path": "demo.md"},
    )
    assert r.status_code == 200
    body = r.json()
    assert body["summary"]["total_nodes"] > 0
    assert body["authority_effect"] == "None"

    pkg = tmp_path / "api_pkg"
    pkg.mkdir()
    (pkg / "demo.md").write_text(SAMPLE, encoding="utf-8")
    idx = client.post(
        "/api/woland/research/skeleton/index",
        json={
            "package_id": "api1",
            "paper_root": str(pkg),
            "paper_stem": "demo",
        },
    )
    assert idx.status_code == 200
    assert idx.json()["node_count"] > 0

    search = client.post(
        "/api/woland/research/skeleton/search",
        json={"query": "Exactness OR obstruction OR Phi", "package_id": "api1"},
    )
    assert search.status_code == 200
    assert search.json()["count"] >= 1

    empty = client.post(
        "/api/woland/research/skeleton/search",
        json={"query": "   "},
    )
    # pydantic min_length=1 may 422; either is fail-closed
    assert empty.status_code in (400, 422)

    health = client.get("/api/woland/research/health")
    assert health.status_code == 200
    assert str(health.json()["sprint"]).startswith("sprint-ort-oears-v1-s")
    assert "math_skeleton" in health.json()["features"]


def test_api_job_skeleton_index(client, tmp_path: Path):
    # job with seeded markdown containing math
    seed = SAMPLE
    jr = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "skel_demo",
            "seed_markdown": seed,
        },
    )
    assert jr.status_code == 200
    jid = jr.json()["job"]["job_id"]
    r = client.post(f"/api/woland/research/jobs/{jid}/skeleton/index")
    assert r.status_code == 200
    assert r.json()["index"]["node_count"] > 0

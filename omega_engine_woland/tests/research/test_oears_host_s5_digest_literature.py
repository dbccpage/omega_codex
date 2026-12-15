"""EPIC-ORT-OEARS-V1 S5 — digests + literature receipts."""

from __future__ import annotations

import ast
import importlib
import json
import sqlite3
from dataclasses import asdict
from pathlib import Path

import pytest

from omega_engine_woland.domain.research.literature_receipt import (
    LiteratureError,
    LiteratureReceipt,
)
from omega_engine_woland.infrastructure.research.digest_store import DigestStore
from omega_engine_woland.infrastructure.research.literature_store import LiteratureStore
from omega_engine_woland.use_cases.research.package_digest import build_package_digest

PAPER = """# Longer digest paper

This lead paragraph discusses obstruction calculus and residual honesty
at length so digests capture more than skeleton nodes alone.

## Related work

Prior work on discrete path integrals appears in several places.

## Main result

We claim residual mass is ledgered, not erased.

$$
\\Phi_1 = 0
$$

| id | status |
| --- | --- |
| C1 | OPEN |
"""


@pytest.fixture(autouse=True)
def composed_research_ports():
    from omega_engine_woland.runtime import wire_research_protocols

    wire_research_protocols()


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "pkg"
    root.mkdir()
    (root / "paper.md").write_text(PAPER, encoding="utf-8")
    return root


def test_package_digest_budget_and_hash(paper_pkg: Path):
    dig = build_package_digest(
        package_id="d1",
        paper_root=paper_pkg,
        paper_stem="paper",
        max_total_chars=12_000,
    )
    assert dig.authority_effect == "None"
    assert dig.claims_global_green is False
    assert dig.total_chars > 0
    assert dig.total_chars <= dig.max_total_chars
    assert len(dig.digest_sha256) == 64
    kinds = {c.kind for c in dig.chunks}
    assert "lead" in kinds and "section" in kinds
    dig2 = build_package_digest(
        package_id="d1", paper_root=paper_pkg, paper_stem="paper"
    )
    assert dig.digest_sha256 == dig2.digest_sha256


def test_package_digest_truncates(paper_pkg: Path):
    dig = build_package_digest(
        package_id="d2",
        paper_root=paper_pkg,
        paper_stem="paper",
        max_total_chars=400,
        section_chars=300,
        lead_chars=300,
    )
    assert dig.total_chars <= 400
    assert dig.truncated is True


def test_package_digest_uses_injected_carrier_and_unwired_default_refuses(paper_pkg, monkeypatch):
    from omega_engine_woland.domain.research import protocols

    calls = []

    class Carrier:
        def compute_tree_hash(self, root):
            calls.append(root)
            return "a" * 64

    monkeypatch.setattr(protocols, "_DEFAULT_PAPER_CARRIER_PORT", None)
    with pytest.raises(RuntimeError, match="PAPER_CARRIER_PORT_UNREGISTERED"):
        build_package_digest(package_id="unwired", paper_root=paper_pkg)
    injected = build_package_digest(
        package_id="injected", paper_root=paper_pkg, carrier_port=Carrier(),
    )
    assert injected.tree_sha256 == "a" * 64
    assert calls == [paper_pkg.resolve()]


def test_digest_store_roundtrip(tmp_path: Path, paper_pkg: Path):
    store = DigestStore(tmp_path / "d.sqlite")
    payload = store.index_package(
        package_id="p1", paper_root=paper_pkg, paper_stem="paper"
    )
    got = store.get("p1")
    assert got is not None
    assert got["digest_sha256"] == payload["digest_sha256"]


def test_literature_receipt_validation():
    rec = LiteratureReceipt.issue(
        package_id="p1",
        cite_key="feynman1948",
        title="Space-Time Approach",
        year="1948",
        doi="10.1103/RevModPhys.20.367",
        source_kind="manual",
    )
    assert rec.authority_effect == "None"
    assert len(rec.content_fingerprint) == 64
    with pytest.raises(LiteratureError, match="GlobalGreen"):
        LiteratureReceipt(
            receipt_id="x",
            package_id="p",
            cite_key="k",
            title="t",
            claims_global_green=True,
        )
    with pytest.raises(LiteratureError, match="malformed arxiv"):
        LiteratureReceipt.issue(package_id="p", cite_key="k", title="t", arxiv_id="!!!")
    with pytest.raises(LiteratureError, match="malformed doi"):
        LiteratureReceipt.issue(package_id="p", cite_key="k", title="t", doi="bad")


def test_literature_store(tmp_path: Path):
    store = LiteratureStore(tmp_path / "lit.sqlite")
    store.put(
        LiteratureReceipt.issue(
            package_id="p1",
            cite_key="demo2024",
            title="Demo Paper",
            year="2024",
            arxiv_id="2401.12345",
            source_kind="fixture",
        )
    )
    assert len(store.list_for_package("p1")) == 1
    store.put(
        LiteratureReceipt.issue(
            package_id="p1",
            cite_key="demo2024",
            title="Demo Paper Revised",
            year="2024",
            arxiv_id="2401.12345",
            source_kind="manual",
        )
    )
    rows = store.list_for_package("p1")
    assert len(rows) == 1
    assert rows[0]["title"] == "Demo Paper Revised"


def test_literature_store_preserves_existing_v0_database(tmp_path: Path):
    """Open predecessor-schema bytes without replacing rows or migrating schema.

    The DDL is the persisted schema at fd33ebef, not obtained from the new
    adapter. The stored fingerprint is opaque custody data, not re-certified.
    """
    database = tmp_path / "existing-literature.sqlite"
    legacy = {
        "receipt_id": "retained-receipt",
        "package_id": "retained-package",
        "cite_key": "zeta",
        "title": "Retained binding",
        "authors": "An Author",
        "year": "2020",
        "venue": "Original Journal",
        "arxiv_id": "2001.12345",
        "doi": "10.1234/legacy",
        "url": "https://example.invalid/paper",
        "binding_note": "Original custody note",
        "source_kind": "manual",
        "bound_at_utc": "2020-01-01T00:00:00+00:00",
        "content_fingerprint": "a" * 64,
        "authority_effect": "None",
        "claims_global_green": False,
        "schema_version": "omega.oears.literature_receipt.v0",
    }
    with sqlite3.connect(database) as conn:
        conn.executescript(
            """
            CREATE TABLE literature_receipts (
              receipt_id TEXT PRIMARY KEY,
              package_id TEXT NOT NULL,
              cite_key TEXT NOT NULL,
              title TEXT NOT NULL,
              authors TEXT NOT NULL DEFAULT '',
              year TEXT NOT NULL DEFAULT '',
              venue TEXT NOT NULL DEFAULT '',
              arxiv_id TEXT NOT NULL DEFAULT '',
              doi TEXT NOT NULL DEFAULT '',
              url TEXT NOT NULL DEFAULT '',
              binding_note TEXT NOT NULL DEFAULT '',
              source_kind TEXT NOT NULL,
              bound_at_utc TEXT NOT NULL,
              content_fingerprint TEXT NOT NULL,
              authority_effect TEXT NOT NULL DEFAULT 'None',
              claims_global_green INTEGER NOT NULL DEFAULT 0,
              schema_version TEXT NOT NULL,
              UNIQUE(package_id, cite_key)
            );
            CREATE INDEX idx_lit_pkg ON literature_receipts(package_id);
            """
        )
        conn.execute(
            "INSERT INTO literature_receipts VALUES "
            "(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            tuple(legacy.values()),
        )
        schema_before = conn.execute(
            "SELECT name, sql FROM sqlite_master ORDER BY name"
        ).fetchall()

    store = LiteratureStore(database)
    assert store.list_for_package("retained-package") == [legacy]
    added = LiteratureReceipt.issue(
        package_id="retained-package",
        cite_key="alpha",
        title="New binding",
        receipt_id="new-receipt",
    )
    assert store.put(added) is added
    reopened = LiteratureStore(database)
    assert reopened.list_for_package("retained-package") == [asdict(added), legacy]
    with sqlite3.connect(database) as conn:
        assert (
            conn.execute("SELECT name, sql FROM sqlite_master ORDER BY name").fetchall()
            == schema_before
        )


def test_literature_upsert_preserves_package_isolation_and_complete_payload(
    tmp_path: Path,
):
    """Same citation keys replace only their own package, across store reopen."""
    database = tmp_path / "upsert.sqlite"
    store = LiteratureStore(database)
    original = LiteratureReceipt.issue(
        package_id="selected", cite_key="same", title="Old", receipt_id="old"
    )
    other = LiteratureReceipt.issue(
        package_id="other", cite_key="same", title="Keep", receipt_id="other"
    )
    store.put(original)
    store.put(other)
    assert store.list_for_package("selected") == [asdict(original)]
    revised = LiteratureReceipt.issue(
        package_id="selected",
        cite_key="same",
        title="Revised",
        authors="New Author",
        year="2024",
        venue="New Journal",
        arxiv_id="2401.12345",
        doi="10.1234/revised",
        url="https://example.invalid/revised",
        binding_note="Replacement note",
        source_kind="fixture",
        receipt_id="replacement",
    )
    assert revised.receipt_id != original.receipt_id
    assert store.put(revised) is revised
    reopened = LiteratureStore(database)
    assert reopened.list_for_package("selected") == [asdict(revised)]
    assert reopened.list_for_package("other") == [asdict(other)]


def test_literature_jsonl_exports_sorted_requested_package_only(tmp_path: Path):
    store = LiteratureStore(tmp_path / "export.sqlite")
    later = LiteratureReceipt.issue(
        package_id="selected", cite_key="zeta", title="Zeta", receipt_id="zeta"
    )
    earlier = LiteratureReceipt.issue(
        package_id="selected", cite_key="alpha", title="Alpha", receipt_id="alpha"
    )
    other = LiteratureReceipt.issue(
        package_id="other", cite_key="alpha", title="Private", receipt_id="other"
    )
    for receipt in (later, earlier, other):
        store.put(receipt)
    database_before = store.path.read_bytes()
    destination = tmp_path / "nested" / "literature.jsonl"
    assert store.write_jsonl("selected", destination) == destination
    expected = [asdict(earlier), asdict(later)]
    assert [
        json.loads(line)
        for line in destination.read_text(encoding="utf-8").splitlines()
    ] == expected
    assert destination.read_text(encoding="utf-8") == "".join(
        json.dumps(row, sort_keys=True) + "\n" for row in expected
    )
    previous = destination.read_bytes()
    store.write_jsonl("selected", destination)
    assert destination.read_bytes() == previous
    store.write_jsonl("absent", destination)
    assert destination.read_bytes() == b""
    assert store.path.read_bytes() == database_before
    reopened = LiteratureStore(store.path)
    assert reopened.list_for_package("selected") == expected
    assert reopened.list_for_package("other") == [asdict(other)]


@pytest.mark.parametrize("alias", ["same_path", "normalized_path", "hard_link"])
def test_literature_export_refuses_database_alias_without_losing_custody(
    tmp_path, alias
):
    """Exercise actual SQLite and a real hard link, never a mocked identity.

    Mutation: remove either resolved equality or samefile protection. The
    matching witness would overwrite SQLite and return a successful export.
    """
    database = tmp_path / "custody.sqlite"
    store = LiteratureStore(database)
    selected = LiteratureReceipt.issue(
        package_id="selected",
        cite_key="selected",
        title="Selected",
        receipt_id="selected",
    )
    other = LiteratureReceipt.issue(
        package_id="other", cite_key="other", title="Retained", receipt_id="other"
    )
    for receipt in (selected, other):
        store.put(receipt)
    expected_rows = [
        ("other", "other", "Retained"),
        ("selected", "selected", "Selected"),
    ]
    query = "SELECT receipt_id, package_id, title FROM literature_receipts ORDER BY package_id"
    with sqlite3.connect(database) as conn:
        assert conn.execute("PRAGMA integrity_check").fetchone() == ("ok",)
        assert conn.execute(query).fetchall() == expected_rows
    database_before = database.read_bytes()
    unused_parent = tmp_path / "must-not-be-created"
    if alias == "same_path":
        destination = database
    elif alias == "normalized_path":
        destination = unused_parent / ".." / database.name
        assert destination.resolve() == database.resolve()
        assert not unused_parent.exists()
    else:
        destination = tmp_path / "database-hardlink.jsonl"
        destination.hardlink_to(database)
        assert destination.resolve() != database.resolve()
        assert destination.samefile(database)

    with pytest.raises(
        LiteratureError, match="^literature export destination aliases its database$"
    ) as caught:
        store.write_jsonl("selected", destination)

    assert type(caught.value) is LiteratureError
    assert not unused_parent.exists()
    assert database.read_bytes() == database_before
    if alias == "hard_link":
        assert destination.read_bytes() == database_before
    with sqlite3.connect(database) as conn:
        assert conn.execute("PRAGMA integrity_check").fetchone() == ("ok",)
        assert conn.execute(query).fetchall() == expected_rows
    reopened = LiteratureStore(database)
    assert reopened.list_for_package("selected") == [asdict(selected)]
    assert reopened.list_for_package("other") == [asdict(other)]


def test_literature_package_queries_refuse_empty_ids_and_bind_sql_values(
    tmp_path: Path,
):
    store = LiteratureStore(tmp_path / "query.sqlite")
    private = LiteratureReceipt.issue(
        package_id="private", cite_key="hidden", title="Private", receipt_id="private"
    )
    store.put(private)
    for empty in ("", " ", "\t\n"):
        with pytest.raises(LiteratureError, match="^package_id required$") as error:
            store.list_for_package(empty)
        assert type(error.value) is LiteratureError
    sql_shaped_id = "absent' OR 1=1 --"
    assert store.list_for_package(sql_shaped_id) == []
    literal = LiteratureReceipt.issue(
        package_id=sql_shaped_id,
        cite_key="literal",
        title="Literal package name",
        receipt_id="literal",
    )
    store.put(literal)
    assert store.list_for_package(sql_shaped_id) == [asdict(literal)]
    assert store.list_for_package("private") == [asdict(private)]


@pytest.mark.parametrize("package_id", ["", " ", "\t\n"])
def test_invalid_literature_export_preserves_existing_destination(tmp_path, package_id):
    store = LiteratureStore(tmp_path / "existing.sqlite")
    destination = tmp_path / "existing.jsonl"
    original = b"previous custody bytes\r\n"
    destination.write_bytes(original)
    with pytest.raises(LiteratureError, match="^package_id required$"):
        store.write_jsonl(package_id, destination)
    assert destination.read_bytes() == original


def test_invalid_literature_export_creates_no_output_directory(tmp_path):
    store = LiteratureStore(tmp_path / "existing.sqlite")
    destination = tmp_path / "never-created" / "receipt.jsonl"
    assert not destination.parent.exists()
    with pytest.raises(LiteratureError, match="^package_id required$"):
        store.write_jsonl("", destination)
    assert not destination.parent.exists()


def _literature_domain_boundary_findings(source: str) -> list[str]:
    """Architecture assertion for this receipt module, not a whole-domain audit."""
    allowed = {
        "__future__",
        "hashlib",
        "re",
        "uuid",
        "dataclasses",
        "datetime",
        "typing",
    }
    findings = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            findings.extend(
                f"import:{alias.name}"
                for alias in node.names
                if alias.name not in allowed
            )
        elif isinstance(node, ast.ImportFrom):
            module = "." * node.level + (node.module or "")
            if module not in allowed:
                findings.append(f"import:{module}")
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in {"__import__", "open"}
        ):
            findings.append(f"call:{node.func.id}")
    return findings


def test_literature_receipt_domain_has_no_persistence_dependency_or_store_alias():
    module = importlib.import_module(
        "omega_engine_woland.domain.research.literature_receipt"
    )
    source = Path(module.__file__).read_text(encoding="utf-8")
    classes = {
        node.name
        for node in ast.walk(ast.parse(source))
        if isinstance(node, ast.ClassDef)
    }
    assert classes == {"LiteratureError", "LiteratureReceipt"}, "receipt corpus reach"
    assert _literature_domain_boundary_findings(source) == []
    assert not hasattr(module, "LiteratureStore")
    assert LiteratureStore.__module__ == (
        "omega_engine_woland.infrastructure.research.literature_store"
    )


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("import sqlite3", "import:sqlite3"),
        ("from pathlib import Path", "import:pathlib"),
        (
            (
                "from omega_engine_woland.infrastructure.research.literature_store "
                "import LiteratureStore"
            ),
            "import:omega_engine_woland.infrastructure.research.literature_store",
        ),
        ("__import__('sqlite3')", "call:__import__"),
        ("open('receipt.json')", "call:open"),
    ],
)
def test_literature_domain_boundary_detects_forbidden_constructs(source, expected):
    assert _literature_domain_boundary_findings(source) == [expected]
    assert _literature_domain_boundary_findings(f"# {source}\n") == []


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
        digest_db_path=tmp_path / "dig.sqlite",
        literature_db_path=tmp_path / "lit.sqlite",
    )
    app = FastAPI()
    app.include_router(create_research_router())
    return TestClient(app)


def test_api_digest_and_literature(client, paper_pkg: Path):
    health = client.get("/api/woland/research/health")
    assert health.status_code == 200
    body = health.json()
    assert body["sprint"].startswith("sprint-ort-oears-v1-s")
    assert "package_digest" in body["features"]

    d = client.post(
        "/api/woland/research/digest/build",
        json={
            "package_id": "api_d1",
            "paper_root": str(paper_pkg),
            "paper_stem": "paper",
            "max_total_chars": 8000,
        },
    )
    assert d.status_code == 200
    assert d.json()["total_chars"] > 0

    g = client.get("/api/woland/research/digest/packages/api_d1")
    assert g.status_code == 200

    lit = client.post(
        "/api/woland/research/literature/receipts",
        json={
            "package_id": "api_d1",
            "cite_key": "feyn48",
            "title": "Space-Time Approach",
            "year": "1948",
            "doi": "10.1103/RevModPhys.20.367",
            "source_kind": "manual",
        },
    )
    assert lit.status_code == 200
    assert lit.json()["receipt"]["authority_effect"] == "None"

    bad = client.post(
        "/api/woland/research/literature/receipts",
        json={"package_id": "api_d1", "cite_key": "x", "title": "t", "arxiv_id": "!!!"},
    )
    assert bad.status_code == 400

    listed = client.get("/api/woland/research/literature/packages/api_d1")
    assert listed.status_code == 200
    assert listed.json()["count"] == 1


def test_api_job_digest_build(client):
    jr = client.post(
        "/api/woland/research/jobs",
        json={
            "operator_id": "ooutwire",
            "paper_stem": "digest_demo",
            "seed_markdown": PAPER,
        },
    )
    jid = jr.json()["job"]["job_id"]
    r = client.post(f"/api/woland/research/jobs/{jid}/digest/build")
    assert r.status_code == 200
    assert r.json()["digest"]["total_chars"] > 0

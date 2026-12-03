"""Tier 1 E2E tests for F9: First-Class Edge Inspector, Gap Finder & Human Curation Workbench."""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
import copy
import hashlib
from http.server import BaseHTTPRequestHandler
import inspect
import json
import mimetypes
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import make_edge_terms_doc, make_valid_dag_v2_graph, poison_e5_missing_or_stale_locator, poison_e9_stale_statement_sha
from harness import (
    CodexApiClient,
    DAG_V2_SCHEMA_VERSION,
    auth_gate_login,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    probe_playwright_page,
    probe_web_static,
    resolve_playwright_chromium,
    validate_gap_report,
    validate_gate_receipt,
)

pytestmark = pytest.mark.tier1


def _require_v2_api_mounted(client: CodexApiClient) -> None:
    try:
        overview = client.graph_overview()
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on GET /api/v2/graph/overview pre-flight check: {exc}"
        ) from exc
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Any, *args: Any, **kwargs: Any) -> Any:
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on unimplemented /api/v2/* POST endpoint: {exc}"
        ) from exc


def _shard_prefix(identifier: str) -> str:
    return hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:2]


def _fs_stem(identifier: str) -> str:
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = "".join(
        ch if (ch.isalnum() and ch.isascii()) or ch in "-_" else "_"
        for ch in lowered
    ).strip("_") or "id"
    if len(cleaned) > 80:
        digest = hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:12]
        cleaned = f"{cleaned[:64].rstrip('_')}_{digest}"
    return cleaned


def _strip_rust_bound_sha(locators: list[dict[str, Any]]) -> None:
    for loc in locators:
        if isinstance(loc, dict) and loc.get("kind") == "rust_check" and loc.get("receipt_path"):
            loc.pop("bound_sha256", None)


def _seed_dag_v2_workspace(workspace: Path, graph: dict[str, Any] | None = None) -> dict[str, Any]:
    repo_root = Path(__file__).resolve().parents[4]
    is_custom_graph = graph is not None
    data = copy.deepcopy(graph) if graph is not None else make_valid_dag_v2_graph(workspace)
    dag_dir = workspace / "dag" / "v2"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "indexes", "schemas"):
        (dag_dir / sub).mkdir(parents=True, exist_ok=True)

    # Seed taxonomy registries expected by Rust dag_v2_gate
    tax_dir = workspace / "dag" / "taxonomy"
    tax_dir.mkdir(parents=True, exist_ok=True)
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        src = repo_root / rel
        if src.is_file():
            (workspace / rel).write_bytes(src.read_bytes())

    # Seed valid Lean & Rust verification receipts matching materialized witnesses
    lean_file = workspace / "lean" / "OmegaCodex" / "RetentionState.lean"
    if lean_file.is_file():
        lean_sha = compute_sha256_bytes(lean_file.read_bytes())
        (dag_dir / "receipts" / "lean_der52.json").write_text(
            json.dumps(
                {
                    "verified": True,
                    "source": "lean/OmegaCodex/RetentionState.lean",
                    "source_sha256": lean_sha,
                    "direct_imports": {},
                    "import_closure": {},
                    "allowed_axioms": ["propext", "Quot.sound"],
                    "dependencies": {"retention_bit_sound": ["propext", "Quot.sound"]},
                },
                indent=2,
            ),
            encoding="utf-8",
        )
    rust_file = workspace / "code" / "rust" / "src" / "checks" / "checks_g03" / "src" / "retention.rs"
    if rust_file.is_file():
        rust_sha = compute_sha256_bytes(rust_file.read_bytes())
        (dag_dir / "receipts" / "rust_der52.json").write_text(
            json.dumps(
                {
                    "schema": "omega_codex.gated_execution_receipt/2",
                    "exit_code": 0,
                    "result": "PASS",
                    "tests_run": 1,
                    "failures": 0,
                    "errors": 0,
                    "skipped": 0,
                    "bound_sha256": {"code/rust/src/checks/checks_g03/src/retention.rs": rust_sha},
                },
                indent=2,
            ),
            encoding="utf-8",
        )

    if not is_custom_graph:
        node_map = {n["id"]: n for n in data["nodes"]}
        for n in data["nodes"]:
            _strip_rust_bound_sha(n.get("artifacts") or [])
        for e in data["edges"]:
            for d in e.get("edge_terms_docs") or []:
                if isinstance(d, dict):
                    _strip_rust_bound_sha(d.get("witness_locators") or [])
                    payload = {
                        "doc_id": d["doc_id"],
                        "title": d["title"],
                        "rule_ids": d["rule_ids"],
                        "terms_applied": d["terms_applied"],
                        "rationale": d["rationale"],
                        "countermodels_and_excluded_scope": d["countermodels_and_excluded_scope"],
                        "witness_locators": d["witness_locators"],
                    }
                    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
                    d["doc_sha256"] = hashlib.sha256(raw).hexdigest()

        if "OWE-01" in node_map and node_map["OWE-01"].get("bucket") == "OWED":
            node_map["OWE-01"]["gate_status"] = "OWED"

        # Ensure every non-provider holds_on dependency has a corresponding supplies_terms edge for Rust gate
        existing_edges = {e["edge_id"] for e in data["edges"]}
        lean_rust = copy.deepcopy(node_map["DER-52"]["artifacts"][2:4]) if "DER-52" in node_map else []
        for target_id, terms in (("DER-102", ["S0_lean_core_host", "S4_retention_state_bit"]), ("IMG-01", ["S0_lean_core_host"])):
            if "OWE-01" in node_map and target_id in node_map:
                sup_eid = make_edge_id("OWE-01", "supplies_terms", target_id)
                if sup_eid not in existing_edges:
                    node_map["OWE-01"]["outgoing_edge_ids"].append(sup_eid)
                    node_map[target_id]["incoming_edge_ids"].append(sup_eid)
                    data["edges"].append(
                        {
                            "schema_version": DAG_V2_SCHEMA_VERSION,
                            "edge_id": sup_eid,
                            "from_id": "OWE-01",
                            "to_id": target_id,
                            "kind": "supplies_terms",
                            "is_deductive": True,
                            "terms_applied": terms,
                            "edge_terms_docs": [
                                make_edge_terms_doc(
                                    f"DOC-OWE01-{target_id}-SUP",
                                    terms,
                                    lean_rust,
                                )
                            ],
                            "gate_status": "APPROVED",
                            "gate_receipt_sha256": compute_sha256_text(sup_eid),
                            "note": f"Supplies declared host terms from OWE-01 to {target_id}.",
                        }
                    )

    terms_catalog: dict[str, str] = {}
    for node in data["nodes"]:
        for term in node.get("defines_terms") or []:
            terms_catalog[str(term)] = str(node["id"])
    (dag_dir / "indexes" / "terms_catalog.json").write_text(
        json.dumps(terms_catalog, indent=2), encoding="utf-8"
    )
    (dag_dir / "indexes" / "source_graphs_tfqm.json").write_text("{}", encoding="utf-8")

    (dag_dir / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": data["schema_version"],
                "snapshot_revision": data["snapshot_revision"],
                "snapshot_seq": 1,
                "title": "E2E F9 Test DAG v2 Store",
                "description": "Isolated sharded DAG v2 store for F9 workbench verification.",
                "migrated_from_v1_sha256": "0" * 64,
                "sharding_spec": {
                    "algorithm": "sha256_prefix",
                    "prefix_hex_chars": 2,
                    "max_stem_chars": 80,
                    "colon_replacement": "__",
                },
                "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
                "claim_hygiene_scope": {
                    "supports": "Bounded synthetic F9 test graph",
                    "does_not_support": "External empirical generalization",
                    "narrowest_defensible_claim": "F9 edge/gap/proposal contract behavior",
                    "next_test_needed": "Tier 2 boundary checks",
                },
                "review_checkpoints": [],
                "subject_systems_ref": "dag/taxonomy/subject_systems.json",
                "source_graphs_ref": "indexes/source_graphs_tfqm.json",
                "terms_catalog_ref": "indexes/terms_catalog.json",
                "counts": {
                    "nodes": len(data["nodes"]),
                    "edges": len(data["edges"]),
                    "terms_docs": 0,
                    "terms_catalog": len(terms_catalog),
                    "lean_modules": 1,
                    "lean_theorems": 1,
                },
                "node_count": len(data["nodes"]),
                "edge_count": len(data["edges"]),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in data["nodes"]:
        nid = str(node["id"])
        npath = dag_dir / "nodes" / _shard_prefix(nid) / f"{_fs_stem(nid)}.json"
        npath.parent.mkdir(parents=True, exist_ok=True)
        npath.write_text(json.dumps(node, indent=2), encoding="utf-8")
    for edge in data["edges"]:
        eid = str(edge["edge_id"])
        epath = dag_dir / "edges" / _shard_prefix(eid) / f"{_fs_stem(eid)}.json"
        epath.parent.mkdir(parents=True, exist_ok=True)
        epath.write_text(json.dumps(edge, indent=2), encoding="utf-8")
    return data


@contextmanager
def _running_chat_api(workspace: Path, port: int) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        (preview_dir / "manifest.json").write_text(
            json.dumps(
                {"git_revision": "rev-0001", "node_count": 1, "open_obligation_count": 0}
            ),
            encoding="utf-8",
        )
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
        (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv_path = workspace / ".env"
    dotenv_path.write_text("", encoding="utf-8")

    sig = inspect.signature(create_server)
    kwargs: dict[str, Any] = {}
    if "workspace_root" in sig.parameters:
        kwargs["workspace_root"] = workspace
    srv = create_server("127.0.0.1", port, preview_dir, dotenv_path, **kwargs)
    actual_port = srv.server_address[1]
    thread = threading.Thread(target=srv.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{actual_port}"
    finally:
        srv.shutdown()
        srv.server_close()
        thread.join(timeout=2.0)


def _make_dist_spa_handler(dist_dir: Path, api_base_url: str) -> type[BaseHTTPRequestHandler]:
    class DistSpaHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:
            return

        def _proxy_api(self, method: str) -> None:
            length = int(self.headers.get("Content-Length", "0") or "0")
            body = self.rfile.read(length) if length > 0 else None
            headers = {
                k: v
                for k, v in self.headers.items()
                if k.lower() not in {"host", "content-length", "connection"}
            }
            with httpx.Client(base_url=api_base_url, timeout=15.0) as client:
                resp = client.request(method, self.path, content=body, headers=headers)
            self.send_response(resp.status_code)
            for k, v in resp.headers.items():
                if k.lower() in {"content-type", "cache-control", "access-control-allow-origin"}:
                    self.send_header(k, v)
            self.send_header("Content-Length", str(len(resp.content)))
            self.end_headers()
            self.wfile.write(resp.content)

        def do_GET(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("GET")
                return
            rel = self.path.split("?", 1)[0].lstrip("/")
            candidate = (dist_dir / rel).resolve() if rel else (dist_dir / "index.html").resolve()
            if not candidate.is_file() or not candidate.is_relative_to(dist_dir.resolve()):
                candidate = (dist_dir / "index.html").resolve()
            data = candidate.read_bytes()
            ctype, _ = mimetypes.guess_type(str(candidate))
            self.send_response(200)
            self.send_header("Content-Type", ctype or "application/octet-stream")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_POST(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("POST")
                return
            self.send_response(404)
            self.end_headers()

    return DistSpaHandler


def test_t1_f09_01_edge_terms_evidence_drawer_and_api(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Edge-Terms-Evidence drawer & GET /api/v2/edges/:id expose doc_id, rule_ids, terms_applied, rationale, countermodels, witnesses."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    _seed_dag_v2_workspace(isolated_workspace)
    edge_id = "EDGE::OWE-01::supplies_terms::DER-52"

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            edge = CodexApiClient.require_json(client.get_edge(edge_id), expected_status=200)

        docs = edge.get("edge_terms_docs", [])
        assert len(docs) >= 1
        doc = docs[0]
        for key in (
            "doc_id",
            "rule_ids",
            "terms_applied",
            "rationale",
            "countermodels_and_excluded_scope",
            "witness_locators",
        ):
            assert doc.get(key), f"EdgeTermsDoc missing non-empty {key!r}"

        probe_web_static(web_dir, require_dist=True)
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        launch_kwargs = resolve_playwright_chromium()
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/explore?edge={edge_id}", wait_until="networkidle")
                auth_gate_login(page)
                page.locator(f"text={doc['doc_id']}").first.wait_for(state="visible", timeout=10000)
                text = page.locator("body").inner_text()
                assert doc["doc_id"] in text and "OWE-01" in text and "DER-52" in text
            finally:
                browser.close()
        assert page_errors == []


def test_t1_f09_02_gap_finder_api_and_ui_highlights_owed_and_stale_gaps(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: GET /api/v2/gaps passes validate_gap_report and Gap Finder UI surfaces OWED, MISSING/HASH_MISMATCH, and stale SHAs."""
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    graph = make_valid_dag_v2_graph(isolated_workspace)
    graph = poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="hash_mismatch")
    graph = poison_e9_stale_statement_sha(graph)
    _seed_dag_v2_workspace(isolated_workspace, graph)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            report = CodexApiClient.require_json(client.get_gaps(), expected_status=200)
        validate_gap_report(report).raise_if_failed("F9 GapReport")
        kinds = {item["gap_kind"] for item in report["gaps"]}
        assert "OWED" in kinds
        assert "HASH_MISMATCH" in kinds
        assert "STALE_STATEMENT_SHA" in kinds

        probe_web_static(web_dir, require_dist=True)
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        res = probe_playwright_page(f"{ui_url}/gaps", auto_login=True, wait_selector="text=IMG-01")
        assert res.page_errors == ()
        assert "IMG-01" in res.text_content


def test_t1_f09_03_curator_node_and_edge_proposals_stage_quarantined(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Curator proposals via POST /api/v2/proposals/node & /edge stage strictly as QUARANTINED_UNVERIFIED / OWED."""
    graph = _seed_dag_v2_workspace(isolated_workspace)
    doc = make_edge_terms_doc(
        "DOC-PROP-01",
        ["S0_lean_core_host"],
        graph["nodes"][1]["artifacts"][2:4],
    )

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            node_resp = _post_or_assert(
                client.propose_node,
                {
                    "id": "OWE-777",
                    "code": "O7.777",
                    "title": "Curator Staged Node",
                    "statement": "Candidate extension awaiting F3 verification.",
                    "holds_on": ["S0_lean_core_host"],
                    "defines_terms": [],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "snapshot_revision": "rev-0001",
                },
            )
            assert node_resp.status_code in (200, 201), (
                f"POST /api/v2/proposals/node failed: {node_resp.status_code} {node_resp.text[:300]}"
            )
            node_payload = node_resp.json()
            assert node_payload.get("gate_status") == "QUARANTINED_UNVERIFIED"
            assert node_payload.get("bucket") == "OWED"

            edge_resp = _post_or_assert(
                client.propose_edge,
                {
                    "from_id": "DER-102",
                    "to_id": "IMG-01",
                    "kind": "derives",
                    "terms_applied": ["S0_lean_core_host"],
                    "edge_terms_docs": [doc],
                    "note": "Proposed derives transition for curator workbench verification.",
                    "snapshot_revision": "rev-0001",
                },
            )
            assert edge_resp.status_code in (200, 201), (
                f"POST /api/v2/proposals/edge failed: {edge_resp.status_code} {edge_resp.text[:300]}"
            )
            edge_payload = edge_resp.json()
            assert edge_payload.get("gate_status") == "QUARANTINED_UNVERIFIED"


def test_t1_f09_04_paper_from_dag_and_external_ingest_studios_render(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Paper-from-DAG Studio and External Ingest Studio tabs/controls render in UI without errors."""
    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        paper_res = probe_playwright_page(f"{ui_url}/studio/paper", auto_login=True)
        ingest_res = probe_playwright_page(f"{ui_url}/studio/ingest", auto_login=True)

    assert paper_res.console_errors == () and paper_res.page_errors == ()
    assert ingest_res.console_errors == () and ingest_res.page_errors == ()
    assert "Paper" in paper_res.text_content
    assert "Ingest" in ingest_res.text_content


def test_t1_f09_05_verify_proposal_executes_sovereign_gate_receipt(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/proposals/:id/verify executes sovereign gate and returns valid GateReceipt."""
    graph = _seed_dag_v2_workspace(isolated_workspace)
    doc = make_edge_terms_doc(
        "DOC-VERIFY-01",
        ["S0_lean_core_host"],
        graph["nodes"][1]["artifacts"][2:4],
    )

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_api_mounted(client)
            prop_resp = _post_or_assert(
                client.propose_edge,
                {
                    "from_id": "DER-52",
                    "to_id": "DER-102",
                    "kind": "extends_to",
                    "terms_applied": ["S0_lean_core_host"],
                    "edge_terms_docs": [doc],
                    "note": "Proposed extends_to transition verified by sovereign gate.",
                    "snapshot_revision": "rev-0001",
                },
            )
            assert prop_resp.status_code in (200, 201), (
                f"POST /api/v2/proposals/edge failed: {prop_resp.status_code} {prop_resp.text[:300]}"
            )
            proposal_id = prop_resp.json()["proposal_id"]
            verify_resp = _post_or_assert(client.verify_proposal, proposal_id)
            verify_payload = CodexApiClient.require_json(verify_resp, expected_status=200)
            assert verify_payload.get("gate_status") == "APPROVED"
            receipt = verify_payload["gate_receipt"]

    validate_gate_receipt(receipt).raise_if_failed("F9 verify proposal GateReceipt")
    assert receipt["status"] == "PASS"


def test_t1_f09_06_gap_finder_ui_drilldown_to_fix_missing_gap_workbench(
    repo_root: Path,
    isolated_workspace: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
) -> None:
    """Invariant: Gap Finder UI allows clicking an OWED item to open the Fix / Fill Missing Gap workbench."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)
    _seed_dag_v2_workspace(isolated_workspace)
    launch_kwargs = resolve_playwright_chromium()

    with _running_chat_api(isolated_workspace, free_tcp_port) as api_url:
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("pageerror", lambda e: page_errors.append(str(e)))
                page.goto(f"{ui_url}/gaps", wait_until="networkidle")
                auth_gate_login(page)

                fix_btn = page.locator("button:has-text('Fix'), button:has-text('Fill Missing Gap')")
                fix_btn.first.wait_for(state="visible", timeout=10000)
                assert fix_btn.count() >= 1, "Missing Fix / Fill Missing Gap action button in Gap Finder"
                fix_btn.first.click()
                page.wait_for_timeout(200)
                assert page.locator("form").count() >= 1
            finally:
                browser.close()

    assert page_errors == []

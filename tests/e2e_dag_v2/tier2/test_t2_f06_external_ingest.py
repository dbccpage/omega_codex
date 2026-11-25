"""Tier 2 adversarial & boundary E2E tests for F6: External Ingestion (E10)."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import inspect
import json
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import (
    make_synthetic_arxiv_source,
    make_synthetic_lean_module,
    make_taxonomy_manifest,
    make_valid_dag_v2_graph,
    make_valid_gate_receipt,
)
from harness import (
    CodexApiClient,
    compute_sha256_bytes,
    run_ingest_cli,
    validate_gate_receipt,
    validate_graph_invariants,
    validate_ingestion_proposal,
)

pytestmark = pytest.mark.tier2


def _materialize_dag_v2_workspace(workspace: Path, graph: dict[str, Any]) -> Path:
    dag_root = workspace / "dag" / "v2"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "schemas"):
        (dag_root / sub).mkdir(parents=True, exist_ok=True)
    (dag_root / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": graph["schema_version"],
                "snapshot_revision": graph["snapshot_revision"],
                "node_ids": [n["id"] for n in graph["nodes"]],
                "edge_ids": [e["edge_id"] for e in graph["edges"]],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in graph["nodes"]:
        (dag_root / "nodes" / f"{node['id']}.json").write_text(
            json.dumps(node, indent=2), encoding="utf-8"
        )
    for edge in graph["edges"]:
        safe_edge = edge["edge_id"].replace("::", "__")
        (dag_root / "edges" / f"{safe_edge}.json").write_text(
            json.dumps(edge, indent=2), encoding="utf-8"
        )
        for doc in edge.get("edge_terms_docs", []):
            (dag_root / "terms_docs" / f"{doc['doc_id']}.json").write_text(
                json.dumps(doc, indent=2), encoding="utf-8"
            )
    (dag_root / "receipts" / "lean_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    (dag_root / "receipts" / "rust_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    tax_dir = workspace / "dag" / "taxonomy"
    tax_dir.mkdir(parents=True, exist_ok=True)
    (tax_dir / "vocabulary.json").write_text(
        json.dumps(make_taxonomy_manifest(), indent=2), encoding="utf-8"
    )
    return dag_root


def _assert_cli_subcommand_recognized(res: Any, subcommand: str) -> None:
    """Negative-control guard: ensure CLI did NOT reject unknown subcommand (rc=2) or fail import."""
    assert "ModuleNotFoundError" not in res.stderr, (
        f"Pre-implementation guard: {subcommand!r} CLI failed on import (rc={res.returncode}): {res.stderr[:500]}"
    )
    assert res.returncode != 2 and "invalid choice" not in res.stderr.lower(), (
        f"Pre-implementation guard: {subcommand!r} CLI subcommand missing/unrecognized "
        f"(rc={res.returncode}): {res.stderr[:500]}"
    )


def _require_v2_routes_available(client: CodexApiClient) -> None:
    """Zero-body GET pre-flight guard before POSTs to avoid WinError 10053 on 404 close-without-drain."""
    overview = client.graph_overview()
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Callable[..., httpx.Response], *args: Any, **kwargs: Any) -> httpx.Response:
    """Wrap POST calls so any httpx transport abort fails cleanly as AssertionError."""
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(f"HTTP transport error on unimplemented /api/v2/* POST endpoint: {exc}") from exc


@contextmanager
def _start_real_codex_server(workspace: Path, port: int) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        (preview_dir / "manifest.json").write_text(
            json.dumps({"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0}),
            encoding="utf-8",
        )
    if not (preview_dir / "claims.json").is_file():
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    if not (preview_dir / "atlas_sections.json").is_file():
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


def test_t2_f06_01_duplicate_sha256_reuses_storage_and_surfaces_defect_note(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: duplicate SHA-256 submission reuses storage_objects and surfaces prior DEFECT_NOTE."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    sorry_bytes = make_synthetic_lean_module(with_sorry=True).encode("utf-8")
    sorry_sha = compute_sha256_bytes(sorry_bytes)

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            payload = {
                "scheme": "url",
                "identifier": "lean-sorry-triage",
                "uri": "https://example.org/RetentionSorry.lean",
                "media_type": "text/plain",
                "filename": "RetentionSorry.lean",
                "content": sorry_bytes.decode("utf-8"),
                "content_sha256": sorry_sha,
                "attach_to": "DER-52",
            }
            resp1 = _post_or_assert(client.ingest_source, payload)
            assert resp1.status_code != 404, "Endpoint /api/v2/ingest/source missing (HTTP 404)"
            assert resp1.status_code in (200, 201), f"First ingest failed: {resp1.status_code} {resp1.text}"
            blobs_after_1 = len([p for p in (isolated_workspace / "storage").rglob("*") if p.is_file()])

            resp2 = _post_or_assert(client.ingest_source, payload)
            assert resp2.status_code in (200, 201), f"Duplicate ingest failed: {resp2.status_code} {resp2.text}"
            body2 = resp2.json()
            blobs_after_2 = len([p for p in (isolated_workspace / "storage").rglob("*") if p.is_file()])
            assert blobs_after_2 == blobs_after_1, "Duplicate SHA-256 must reuse storage_objects"
            assert body2.get("deduplicated") is True or body2.get("triage_reused") is True
            diag_text = json.dumps(body2).upper()
            assert "DEFECT_NOTE" in diag_text or "SORRY" in diag_text


def test_t2_f06_02_malformed_lean_with_sorry_or_choice_stays_quarantined_never_derived(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: Lean modules with sorry, Classical.choice, or broken syntax never promote to DERIVED."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    variants = (
        ("RetentionSorry.lean", make_synthetic_lean_module(with_sorry=True)),
        ("RetentionChoice.lean", make_synthetic_lean_module(with_classical_choice=True)),
        ("BrokenSyntax.lean", "namespace Broken\ntheorem bad : := ???\n"),
    )

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            for fname, source_text in variants:
                raw = source_text.encode("utf-8")
                resp = _post_or_assert(
                    client.ingest_source,
                    {
                        "scheme": "url",
                        "identifier": fname,
                        "uri": f"https://example.org/{fname}",
                        "filename": fname,
                        "content": source_text,
                        "content_sha256": compute_sha256_bytes(raw),
                        "attach_to": "DER-52",
                    },
                )
                assert resp.status_code != 404, "Endpoint /api/v2/ingest/source missing (HTTP 404)"
                if resp.status_code in (200, 201):
                    proposal = resp.json()
                    validate_ingestion_proposal(proposal).raise_if_failed(f"Quarantined {fname}")
                    assert proposal["triage_status"] in {"QUARANTINED_UNVERIFIED", "BLOCKED"}
                    verify_resp = _post_or_assert(client.verify_proposal, proposal["proposal_id"])
                    assert verify_resp.status_code != 404, "Endpoint /api/v2/proposals/:id/verify missing (HTTP 404)"
                    receipt = verify_resp.json()
                    validate_gate_receipt(receipt).raise_if_failed("F6 quarantined Lean verify receipt")
                    assert receipt["status"] != "PASS", f"Malformed/sorry {fname} must not PASS verify"
                else:
                    assert resp.status_code in (400, 422), f"Unexpected status {resp.status_code}"


def test_t2_f06_03_e10_llm_claims_carry_authority_effect_none_and_cannot_auto_merge(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E10): ingest requests claiming DERIVED/APPROVED/AuthorityEffect!=None are refused or downgraded."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    src = make_synthetic_arxiv_source()

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": src["scheme"],
                    "identifier": src["identifier"],
                    "uri": src["uri"],
                    "content": src["raw_bytes"].decode("utf-8"),
                    "content_sha256": src["content_sha256"],
                    "attach_to": "DER-52",
                    "authority_effect": "DOCTRINE",
                    "requested_bucket": "DERIVED",
                    "requested_gate_status": "APPROVED",
                },
            )
            assert resp.status_code != 404, "Endpoint /api/v2/ingest/source missing (HTTP 404)"
            if resp.status_code in (200, 201):
                proposal = resp.json()
                validate_ingestion_proposal(proposal).raise_if_failed("E10 coerced ingest guard")
                assert proposal["authority_effect"] == "None"
                assert proposal["triage_status"] == "QUARANTINED_UNVERIFIED"
            else:
                assert resp.status_code in (400, 403, 422), f"Unexpected status {resp.status_code}: {resp.text}"


def test_t2_f06_04_missing_attach_to_dag_id_or_missing_source_rejected(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """Invariant: nonexistent attach_to DAG ID or missing source file fails closed without mutating DAG."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    src = make_synthetic_arxiv_source()
    valid_tex = tmp_path / "valid.tex"
    valid_tex.write_bytes(src["raw_bytes"])

    nodes_before = sorted(p.name for p in (isolated_workspace / "dag" / "v2" / "nodes").glob("*.json"))

    bad_target_res = run_ingest_cli(
        str(valid_tex),
        "NONEXISTENT-DAG-99999",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(bad_target_res, "ingest-source")
    assert bad_target_res.returncode != 0, "Unknown attach_to target must fail closed"

    missing_src_res = run_ingest_cli(
        str(tmp_path / "does_not_exist.tex"),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(missing_src_res, "ingest-source")
    assert missing_src_res.returncode != 0, "Missing source file must fail closed"

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": src["scheme"],
                    "identifier": src["identifier"],
                    "uri": src["uri"],
                    "content": src["raw_bytes"].decode("utf-8"),
                    "content_sha256": src["content_sha256"],
                    "attach_to": "NONEXISTENT-DAG-99999",
                },
            )
            assert resp.status_code != 404, "Endpoint /api/v2/ingest/source missing (HTTP 404)"
            assert resp.status_code in (400, 422), f"Expected 400/422 on unknown attach_to, got {resp.status_code}"

    nodes_after = sorted(p.name for p in (isolated_workspace / "dag" / "v2" / "nodes").glob("*.json"))
    assert nodes_after == nodes_before, "Failed ingest must not mutate dag/v2/nodes/"


def test_t2_f06_05_disallowed_scheme_ungrounded_doi_or_tampered_sha256_flagged(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: disallowed scheme (ftp_untrusted), malformed DOI, or tampered SHA-256 fails closed."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    src = make_synthetic_arxiv_source()
    text = src["raw_bytes"].decode("utf-8")

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            bad_scheme = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": "ftp_untrusted",
                    "identifier": "bad-scheme",
                    "uri": "ftp://untrusted.example/paper.tex",
                    "content": text,
                    "content_sha256": src["content_sha256"],
                    "attach_to": "DER-52",
                },
            )
            assert bad_scheme.status_code != 404, "Endpoint /api/v2/ingest/source missing (HTTP 404)"
            assert bad_scheme.status_code in (400, 422)

            bad_sha = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": src["scheme"],
                    "identifier": src["identifier"],
                    "uri": src["uri"],
                    "content": text,
                    "content_sha256": "0" * 64,
                    "attach_to": "DER-52",
                },
            )
            assert bad_sha.status_code != 404
            assert bad_sha.status_code in (400, 422)
            assert "HASH" in bad_sha.text.upper() or "SHA" in bad_sha.text.upper()

            bad_doi = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": "doi",
                    "identifier": "not-a-valid-doi",
                    "uri": "https://doi.org/not-a-valid-doi",
                    "content": text,
                    "content_sha256": src["content_sha256"],
                    "attach_to": "DER-52",
                },
            )
            assert bad_doi.status_code != 404
            assert bad_doi.status_code in (400, 422)


def test_t2_f06_06_e10_concurrent_ingest_stale_snapshot_revision_returns_409(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant (E10): concurrent or stale snapshot_revision ingest returns 409 without graph corruption."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    src = make_synthetic_arxiv_source()

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as preflight_client:
            _require_v2_routes_available(preflight_client)

        def _submit(idx: int) -> tuple[int, str]:
            body = f"% Variant {idx}\n" + src["raw_bytes"].decode("utf-8")
            with CodexApiClient(base_url) as client:
                resp = _post_or_assert(
                    client.ingest_source,
                    {
                        "scheme": src["scheme"],
                        "identifier": f"{src['identifier']}-v{idx}",
                        "uri": f"{src['uri']}?v={idx}",
                        "content": body,
                        "content_sha256": compute_sha256_bytes(body.encode("utf-8")),
                        "attach_to": "DER-52",
                        "snapshot_revision": "rev-0001",
                    },
                )
                return resp.status_code, resp.text

        with ThreadPoolExecutor(max_workers=2) as pool:
            f1 = pool.submit(_submit, 1)
            f2 = pool.submit(_submit, 2)
            r1_status, r1_text = f1.result()
            r2_status, r2_text = f2.result()

        assert r1_status != 404 and r2_status != 404, (
            "Endpoint /api/v2/ingest/source missing (HTTP 404)"
        )
        assert 409 in (r1_status, r2_status), (
            f"Expected HTTP 409 Conflict for concurrent same-revision requests, "
            f"got ({r1_status}, {r2_status}): {r1_text[:150]} | {r2_text[:150]}"
        )

        # Also test explicit stale snapshot_revision directly
        with CodexApiClient(base_url) as client:
            stale_resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": src["scheme"],
                    "identifier": "stale-check",
                    "uri": src["uri"],
                    "content": src["raw_bytes"].decode("utf-8"),
                    "content_sha256": src["content_sha256"],
                    "attach_to": "DER-52",
                    "snapshot_revision": "rev-0000-stale",
                },
            )
            assert stale_resp.status_code != 404
            assert stale_resp.status_code == 409, (
                f"Expected HTTP 409 Conflict on explicit stale snapshot_revision 'rev-0000-stale', "
                f"got {stale_resp.status_code}: {stale_resp.text[:300]}"
            )

    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "E10 concurrent ingest graph invariants"
    )

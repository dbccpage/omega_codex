"""Tier 1 opaque-box E2E tests for F5: Paper-from-DAG Compiler & Deposit Synthesizer."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
import inspect
import json
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import make_taxonomy_manifest, make_valid_dag_v2_graph, make_valid_gate_receipt
from harness import (
    CORE_ALLOWED_LEAN_AXIOMS,
    FORBIDDEN_CORE_LEAN_AXIOMS,
    CodexApiClient,
    compute_sha256_bytes,
    is_sha256_hex,
    is_strict_int,
    run_paper_compiler_cli,
    run_python_module,
    validate_paper_compile_output,
)

pytestmark = pytest.mark.tier1


def _materialize_dag_v2_workspace(workspace: Path, graph: dict[str, Any]) -> Path:
    """Write a complete sharded DAG v2 workspace, taxonomy, and Lean/Rust receipts."""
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


def _load_compile_output(stdout_text: str, out_dir: Path) -> dict[str, Any]:
    """Load PaperCompileOutput JSON from compile_output.json or CLI stdout."""
    manifest_file = out_dir / "compile_output.json"
    if manifest_file.is_file():
        return json.loads(manifest_file.read_text(encoding="utf-8"))
    try:
        data = json.loads(stdout_text)
    except json.JSONDecodeError as exc:
        raise AssertionError(
            f"Expected compile_output.json in {out_dir} or JSON stdout, got: {stdout_text[:500]}"
        ) from exc
    if not isinstance(data, dict):
        raise AssertionError(f"Expected JSON object from compile-from-dag, got {type(data).__name__}")
    return data


def _assert_nonempty_6_sections(output: dict[str, Any]) -> None:
    """Run PaperCompileOutput validator and explicitly enforce non-empty section title & content."""
    validate_paper_compile_output(output).raise_if_failed("F5 PaperCompileOutput")
    sections = output["sections"]
    assert len(sections) >= 6, f"Expected >= 6 manuscript sections, got {len(sections)}"
    for idx, sec in enumerate(sections):
        assert isinstance(sec, dict), f"sections[{idx}] must be dict, got {type(sec).__name__}"
        title = sec.get("title")
        body = sec.get("markdown") if "markdown" in sec else sec.get("content")
        assert isinstance(title, str) and title.strip(), (
            f"sections[{idx}].title must be a non-empty non-whitespace string, got {title!r}"
        )
        assert isinstance(body, str) and body.strip(), (
            f"sections[{idx}] markdown/content must be a non-empty non-whitespace string, got {body!r}"
        )


@contextmanager
def _start_real_codex_server(
    workspace: Path,
    port: int,
    *,
    scratch_dir: Path | None = None,
) -> Iterator[str]:
    """Start real apps.codex_reader.chat_api server bound to isolated workspace."""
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
    if "scratch_dir" in sig.parameters and scratch_dir is not None:
        kwargs["scratch_dir"] = scratch_dir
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


def test_t1_f05_01_compile_from_dag_cli_six_sections_and_five_field_cards(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: compile-from-dag emits >=6 non-empty sections and 5-field ESTABLISHED claim cards."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "compiled_paper_01"

    res = run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 compile-from-dag CLI")

    output = _load_compile_output(res.stdout, out_dir)
    _assert_nonempty_6_sections(output)

    cards_by_id = {c.get("claim_id"): c for c in output["claim_cards"]}
    for cid in ("DER-52", "DER-102"):
        assert cid in cards_by_id, f"Expected claim card for {cid}, got {sorted(cards_by_id)}"
        card = cards_by_id[cid]
        assert card.get("claim_strength") == "ESTABLISHED"
        assert card.get("has_owed_dependency") is False
        holds_on = card.get("holds_on")
        assert isinstance(holds_on, list) and len(holds_on) >= 1
        countermodel = card.get("countermodel")
        assert isinstance(countermodel, str) and countermodel.strip()


def test_t1_f05_02_compiled_artifacts_claim_ledger_references_and_52_gate(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: compiled package includes claim_ledger.yaml, references.md, and passes 52-point gate."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "compiled_paper_02"

    run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 compile-from-dag CLI")

    ledger_candidates = [out_dir / "claim_ledger.yaml", *out_dir.glob("*_claim_ledger.md")]
    assert any(p.is_file() and p.stat().st_size > 0 for p in ledger_candidates), (
        f"Missing non-empty claim_ledger.yaml or *_claim_ledger.md in {out_dir}"
    )
    refs_candidates = [out_dir / "references.md", out_dir / "docs" / "references.md"]
    assert any(p.is_file() and p.stat().st_size > 0 for p in refs_candidates), (
        f"Missing non-empty references.md in {out_dir}"
    )
    assert (out_dir / "SHA256SUMS").is_file() and (out_dir / "SHA256SUMS").stat().st_size > 0
    assert (out_dir / "zenodo_metadata.json").is_file()

    gate_res = run_python_module(
        "apps.codex_papers.controllers.cli",
        ("republication-gate", "--paper-path", str(out_dir)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 52-point republication-gate")
    gate_json = gate_res.json()
    assert gate_json.get("passed") is True or gate_json.get("status") == "PASS", (
        f"Expected 52-point gate pass, got {gate_json!r}"
    )


def test_t1_f05_03_distributed_all_9_locator_provenance_and_bibtex(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: references.md resolves line-span provenance across all 9 ArtifactLocator kinds + BibTeX."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "compiled_paper_03"

    res = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 9-locator compile")

    output = _load_compile_output(res.stdout, out_dir)
    _assert_nonempty_6_sections(output)

    refs_md = output["references_md"]
    for expected_token in (
        "der52_note.md",
        "1-3",
        "OmegaCodex.RetentionState",
        "retention_bit_sound",
        "checks_g03",
        "test_retention_state_bit",
        "anomalon_vec_store_001",
        "claim_versions",
        "neo4j://omega-codex/nodes/DER-52",
        "der52_bundle.bin",
        "10.5281/zenodo.1234567",
    ):
        assert expected_token in refs_md, f"Missing locator provenance token {expected_token!r} in references_md"

    bib_file = out_dir / "references.bib"
    bib_alt = out_dir / "docs" / "references.bib"
    has_bib = (
        (bib_file.is_file() and "@" in bib_file.read_text(encoding="utf-8"))
        or (bib_alt.is_file() and "@" in bib_alt.read_text(encoding="utf-8"))
        or ("bibtex" in output and bool(output["bibtex"]))
        or ("@" in refs_md)
    )
    assert has_bib, "Expected BibTeX output in references.bib, references_md, or output['bibtex']"


def test_t1_f05_04_lean_totality_census_zero_sorry_and_core_axioms_only(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: Lean totality census reports zero sorry and only core axioms (propext, Quot.sound)."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "compiled_paper_04"

    res = run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 Lean census compile")

    output = _load_compile_output(res.stdout, out_dir)
    validate_paper_compile_output(output).raise_if_failed("F5 Lean census output")

    census = output["lean_census"]
    assert is_strict_int(census.get("sorry_count")) and census["sorry_count"] == 0
    assert is_strict_int(census.get("theorems_checked")) and census["theorems_checked"] >= 1

    lean_ver = output["gate_52_receipt"].get("lean_verification", {})
    axioms = set(lean_ver.get("axioms", []))
    assert axioms <= CORE_ALLOWED_LEAN_AXIOMS, f"Unexpected non-core axioms: {axioms}"
    assert not (axioms & FORBIDDEN_CORE_LEAN_AXIOMS), f"Forbidden axioms present: {axioms}"
    assert lean_ver.get("uses_sorry") is False


def test_t1_f05_05_deterministic_zenodo_zip_and_two_way_sha256sums(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: repeated compilation emits identical SHA256SUMS and deterministic Zenodo ZIP bytes."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_a = tmp_path / "compiled_a"
    out_b = tmp_path / "compiled_b"

    run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_a,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 deterministic compile A")
    run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_b,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 deterministic compile B")

    sums_a = (out_a / "SHA256SUMS").read_text(encoding="utf-8")
    sums_b = (out_b / "SHA256SUMS").read_text(encoding="utf-8")
    assert sums_a == sums_b and sums_a.strip(), "SHA256SUMS must be non-empty and deterministic"

    for line in sums_a.splitlines():
        if not line.strip():
            continue
        digest, rel = line.split(None, 1)
        assert is_sha256_hex(digest), f"Invalid SHA256 entry in SHA256SUMS: {line!r}"
        rel_clean = rel.lstrip("*").strip()
        target = out_a / rel_clean
        assert target.is_file(), f"SHA256SUMS references missing file {rel_clean}"
        assert compute_sha256_bytes(target.read_bytes()) == digest, f"Checksum mismatch for {rel_clean}"

    zips_a = sorted(out_a.glob("*.zip"))
    zips_b = sorted(out_b.glob("*.zip"))
    assert len(zips_a) >= 1 and len(zips_b) == len(zips_a), "Expected deterministic Zenodo ZIP output"
    assert compute_sha256_bytes(zips_a[0].read_bytes()) == compute_sha256_bytes(zips_b[0].read_bytes())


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


def test_t1_f05_06_http_api_papers_compile_contract(
    isolated_workspace: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """Invariant: POST /api/v2/papers/compile returns valid 6-section PaperCompileOutput over HTTP."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "http_compiled"

    with _start_real_codex_server(isolated_workspace, free_tcp_port, scratch_dir=tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.compile_paper,
                {
                    "dag_ids": ["OWE-01", "DER-52", "DER-102"],
                    "out_dir": str(out_dir),
                },
            )
            payload = CodexApiClient.require_json(resp, expected_status=200)
            _assert_nonempty_6_sections(payload)
            assert payload["gate_52_receipt"]["status"] == "PASS"

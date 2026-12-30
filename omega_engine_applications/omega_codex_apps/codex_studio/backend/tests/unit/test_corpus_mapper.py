"""Unit tests for pure corpus_mapper validation and live repo mapping parity."""

from __future__ import annotations

import hashlib
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import ATLAS_MAINTENANCE_FILES
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    AtlasFileDescriptor,
    DagId,
    Sha256Digest,
    StageKey,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import StudioErrorCode
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services import build_corpus_snapshot
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.filesystem import LocalRepoCorpusSource

REPO_ROOT = Path(__file__).resolve().parents[6]
TOOLCHAIN_SHA = hashlib.sha256(b"slice2-unit-toolchain").hexdigest()


def _minimal_valid_raw() -> dict[str, object]:
    return {
        "terms_catalog": {"T_CORE": "N-1"},
        "nodes": [
            {
                "id": "N-1",
                "code": "CODE-1",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "6_WDP_CANONICAL_CHAPTER",
                "title": "Root Quantum Node",
                "statement": "Finite Hilbert reconstruction core.",
                "holds_on": ["T_CORE"],
                "defines_terms": ["T_CORE"],
                "artifacts": {"lean_module": "OmegaCodex.Root", "doc_refs": ["docs/root.md"]},
                "lean_module": "OmegaCodex.Root",
                "rust_module": "omega_root",
            },
            {
                "id": "N-2",
                "code": "CODE-2",
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "6_OWED_BRIDGES",
                "title": "Bridge Obligation",
                "statement": "Awaiting completion.",
                "holds_on": ["T_CORE"],
                "defines_terms": [],
                "artifacts": {},
            },
        ],
        "edges": [
            {"from": "N-1", "to": "N-2", "kind": "derives", "note": "derives"},
        ],
    }


def test_corpus_mapper_validates_negative_controls() -> None:
    atlas = (
        AtlasFileDescriptor(
            rel_path="atlas/000-ATLAS-DAG/external_lean_sources.md",
            media_kind="markdown",
            byte_size=12,
            content_sha256=Sha256Digest(hashlib.sha256(b"# test").hexdigest()),
        ),
    )

    ok_res = build_corpus_snapshot(_minimal_valid_raw(), atlas, TOOLCHAIN_SHA)
    assert ok_res.is_ok
    snap = ok_res.unwrap()
    assert snap.nodes[0].stage_key is StageKey.S09_FINITE_PHYSICS_QUANTUM
    assert len(snap.obligations) == 1
    assert len(snap.proof_anchors) == 2

    # 1. Dangling edge fails closed
    bad_edge = _minimal_valid_raw()
    bad_edge["edges"] = [{"from": "N-1", "to": "GHOST", "kind": "derives"}]
    assert build_corpus_snapshot(bad_edge, atlas, TOOLCHAIN_SHA).unwrap_err().code is StudioErrorCode.DANGLING_EDGE

    # 2. Unknown holds_on term fails closed
    bad_term = _minimal_valid_raw()
    nodes = bad_term["nodes"]
    assert isinstance(nodes, list)
    nodes[1]["holds_on"] = ["UNDECLARED_TERM"]
    assert (
        build_corpus_snapshot(bad_term, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.UNKNOWN_TERM_REFERENCE
    )

    # 3. Unknown status_detail fails closed
    bad_status = _minimal_valid_raw()
    bad_status["nodes"][0]["status_detail"] = "MADE_UP_STATUS"  # type: ignore[index]
    assert (
        build_corpus_snapshot(bad_status, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.UNKNOWN_STATUS_DETAIL
    )

    # 4. Cycle in derives fails closed via compute_transitive_closures
    cyclic = _minimal_valid_raw()
    cyclic["edges"] = [
        {"from": "N-1", "to": "N-2", "kind": "derives"},
        {"from": "N-2", "to": "N-1", "kind": "supplies_terms"},
    ]
    assert (
        build_corpus_snapshot(cyclic, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.CYCLE_DETECTED
    )


def test_live_repo_corpus_mapping_determinism_and_counts() -> None:
    source = LocalRepoCorpusSource(REPO_ROOT)
    raw = source.load_raw_dag().unwrap()
    atlas = source.list_atlas_files().unwrap()

    home = "atlas/000-ATLAS-DAG"
    expected_atlas = sorted(
        p.name for p in (REPO_ROOT / home).iterdir() if p.is_file() and p.name not in ATLAS_MAINTENANCE_FILES
    )
    assert sorted(doc.rel_path.removeprefix(home + "/") for doc in atlas) == expected_atlas
    assert any(doc.rel_path == "atlas/000-ATLAS-DAG/external_lean_sources.md" for doc in atlas)

    raw_nodes = raw["nodes"]
    raw_edges = raw["edges"]
    raw_terms = raw["terms_catalog"]
    assert isinstance(raw_nodes, list) and isinstance(raw_edges, list) and isinstance(raw_terms, dict)
    expected_edge_keys = {(e["from"], e["to"], e["kind"]) for e in raw_edges}

    snap1 = build_corpus_snapshot(raw, atlas, TOOLCHAIN_SHA).unwrap()
    snap2 = build_corpus_snapshot(raw, atlas, TOOLCHAIN_SHA).unwrap()

    assert snap1.snapshot_sha256 == snap2.snapshot_sha256
    assert {n.dag_id for n in snap1.nodes} == {n["id"] for n in raw_nodes}
    assert {(e.parent_dag_id, e.child_dag_id, e.edge_kind.value) for e in snap1.edges} == expected_edge_keys
    assert {t.term_id for t in snap1.terms} == set(raw_terms)
    assert len(snap1.atlas_documents) == len(expected_atlas)


@pytest.mark.parametrize(
    ("field", "value"),
    [
        *[("holds_on", v) for v in (None, False, 0, "", {}, [1])],
        *[("defines_terms", v) for v in (False, 0, "", {}, [1])],
        ("title", 1), ("statement", "bad\0text"), ("code", {}), ("layer", False),
        ("artifacts", []), ("artifacts", {"doc_refs": [1]}),
    ],
)
def test_mapper_refuses_malformed_fields(field: str, value: object) -> None:
    raw = _minimal_valid_raw()
    raw["nodes"][0][field] = value
    refusal = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap_err()
    assert refusal.code is StudioErrorCode.INVALID_CORPUS_PAYLOAD
    assert refusal.subject == "N-1"


def test_mapper_accepts_null_defines_terms() -> None:
    raw = _minimal_valid_raw()
    raw["nodes"][1]["defines_terms"] = None
    snapshot = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    assert snapshot.snapshot_sha256 == build_corpus_snapshot(
        _minimal_valid_raw(), (), TOOLCHAIN_SHA
    ).unwrap().snapshot_sha256


@pytest.mark.parametrize(
    ("factory", "raw"), [(DagId, "N-1\n"), (Sha256Digest, "0" * 64 + "\n")],
)
def test_identifier_parses_the_entire_string(factory, raw: str) -> None:
    assert factory.parse(raw).is_err
    with pytest.raises(ValueError):
        factory(raw)


def test_source_refuses_invalid_utf8(tmp_path: Path) -> None:
    dag_dir = tmp_path / "dag"
    dag_dir.mkdir()
    (dag_dir / "derivation_dag.json").write_bytes(b"\xff")
    assert LocalRepoCorpusSource(tmp_path).load_raw_dag().unwrap_err().code is (
        StudioErrorCode.INVALID_CORPUS_PAYLOAD
    )


def test_live_artifacts_and_snapshot_digest_cover_projection() -> None:
    source = LocalRepoCorpusSource(REPO_ROOT)
    raw = source.load_raw_dag().unwrap()
    base = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    nodes = {n["id"]: n for n in raw["nodes"]}
    der05 = nodes["DER-05"]
    assert {a.target_ref for a in base.proof_anchors if a.dag_id == "DER-05"} >= {
        der05["artifacts"]["lean_module"], der05["artifacts"]["lean_file"]
    }

    der05["artifacts"]["doc_refs"].append("test/changed.md")
    changed = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    expected = {"DER-05"}
    frontier = ["DER-05"]
    while frontier:
        parent = frontier.pop()
        for edge in raw["edges"]:
            if edge["kind"] in {"derives", "proves", "supplies_terms"} and edge["from"] == parent:
                child = edge["to"]
                if child not in expected:
                    expected.add(child)
                    frontier.append(child)
    assert {a.dag_id for a, b in zip(base.artifacts, changed.artifacts, strict=True)
            if a.closure_sha256 != b.closure_sha256} == expected
    assert changed.snapshot_sha256 != base.snapshot_sha256

    raw = source.load_raw_dag().unwrap()
    owe01 = next(n for n in raw["nodes"] if n["id"] == "OWE-01")
    # These source layers map to the same stage, so the layer is the only changed record field.
    assert owe01["layer"] == "0_HOST_AND_ADMISSIONS"
    owe01["layer"] = "1_MINIMAL_CHAIN_CORE"
    changed = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    before = next(n for n in base.nodes if n.dag_id == "OWE-01")
    after = next(n for n in changed.nodes if n.dag_id == "OWE-01")
    assert after == replace(before, source_layer="1_MINIMAL_CHAIN_CORE")
    assert changed.artifacts == base.artifacts
    assert changed.snapshot_sha256 != base.snapshot_sha256

    raw = source.load_raw_dag().unwrap()
    tfq = next(n for n in raw["nodes"] if n["id"] == "TFQ-0537")
    tfq["lean_module"] = "Tests.ChangedModule"
    changed = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    assert changed.snapshot_sha256 != base.snapshot_sha256
    assert any(a.target_ref == "Tests.ChangedModule" for a in changed.proof_anchors)


def _term_binding_raw(
    *,
    core_definer: str = "N-1",
    aux_definer: str = "N-2",
    n1_statement: str = "Statement for N-1",
) -> dict[str, object]:
    defines = {"N-1": [], "N-2": [], "N-3": [], "N-H": [], "N-4": [], "N-S": ["T_SELF"]}
    defines[core_definer].append("T_CORE")
    defines[aux_definer].append("T_AUX")
    holds = {
        "N-1": [],
        "N-2": [],
        "N-3": ["T_CORE", "T_AUX"],
        "N-H": ["T_CORE"],
        "N-4": [],
        "N-S": ["T_SELF"],
    }
    return {
        "nodes": [
            {
                "id": dag_id,
                "code": dag_id,
                "title": dag_id,
                "statement": n1_statement if dag_id == "N-1" else f"Statement for {dag_id}",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "holds_on": holds[dag_id],
                "defines_terms": defines[dag_id],
                "layer": "1_MINIMAL_CHAIN_CORE",
                "artifacts": {},
            }
            for dag_id in ("N-1", "N-2", "N-3", "N-H", "N-4", "N-S")
        ],
        "edges": [
            {"from": "N-1", "to": "N-3", "kind": "supplies_terms"},
            {"from": "N-2", "to": "N-3", "kind": "supplies_terms"},
        ],
        "terms_catalog": {
            "T_CORE": core_definer,
            "T_AUX": aux_definer,
            "T_SELF": "N-S",
        },
    }


def _artifact_digests(raw: dict[str, object]) -> dict[str, tuple[str, str]]:
    snapshot = build_corpus_snapshot(raw, (), TOOLCHAIN_SHA).unwrap()
    return {
        artifact.dag_id: (artifact.content_sha256.value, artifact.closure_sha256.value)
        for artifact in snapshot.artifacts
    }


def test_term_ownership_swap_changes_only_affected_artifact_digests() -> None:
    base = build_corpus_snapshot(_term_binding_raw(), (), TOOLCHAIN_SHA).unwrap()
    assert all(edge.parent_dag_id != edge.child_dag_id for edge in base.edges)
    original = _artifact_digests(_term_binding_raw())
    swapped = _artifact_digests(_term_binding_raw(core_definer="N-2", aux_definer="N-1"))
    stated = _artifact_digests(_term_binding_raw(n1_statement="Statement for N-1 changed"))

    assert original["N-4"] == swapped["N-4"] == stated["N-4"]
    assert original["N-S"] == swapped["N-S"] == stated["N-S"]
    assert original["N-1"] != swapped["N-1"]
    assert original["N-2"] != swapped["N-2"]
    assert original["N-3"] != swapped["N-3"]
    assert original["N-H"] != swapped["N-H"]
    assert original["N-3"] != stated["N-3"]
    assert original["N-H"] == stated["N-H"]
    assert original["N-2"] == stated["N-2"]
    assert build_corpus_snapshot(
        _term_binding_raw(), (), TOOLCHAIN_SHA
    ).unwrap().snapshot_sha256 != build_corpus_snapshot(
        _term_binding_raw(core_definer="N-2", aux_definer="N-1"), (), TOOLCHAIN_SHA
    ).unwrap().snapshot_sha256

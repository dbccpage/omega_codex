"""Unit tests for DAG v2 sharded ingestion, locator health, >256 KB truncation, and 0005/0006 SQL."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from ingest.domain.errors import ErrorCode, ReaderIngestError
from ingest.domain.ports import GitTreeEntry
from ingest.domain.result import Err, Ok, Result
from ingest.domain.value_objects import (
    HEAD_EXCERPT_MAX_BYTES,
    MAX_INLINE_BLOB_BYTES,
    GitRevision,
    LocatorHealthStatus,
    build_bounded_excerpt,
)
from ingest.infrastructure.snapshot_parser_adapter import GitAtlasSnapshotParser

CODEX_READER_ROOT = Path(__file__).resolve().parents[3]
MIGRATIONS_DIR = CODEX_READER_ROOT / "sql" / "migrations"


class _MemoryGitSource:
    def __init__(self, files: dict[str, bytes]) -> None:
        self._files = files
        self._entries: dict[str, GitTreeEntry] = {}
        self._blobs: dict[str, bytes] = {}
        for path, raw in files.items():
            blob_sha = hashlib.sha1(f"blob {len(raw)}\0".encode("ascii") + raw).hexdigest()
            self._entries[path] = GitTreeEntry(
                path=path,
                git_mode="100644",
                git_blob=blob_sha,
                byte_size=len(raw),
            )
            self._blobs[blob_sha] = raw

    def list_tree(self, revision: GitRevision) -> Result[dict[str, GitTreeEntry], ReaderIngestError]:
        del revision
        return Ok(self._entries)

    def read_file(self, revision: GitRevision, path: str) -> Result[bytes, ReaderIngestError]:
        del revision
        if path not in self._files:
            return Err(ReaderIngestError(ErrorCode.MISSING_REQUIRED_FILE, f"Missing {path}"))
        return Ok(self._files[path])

    def read_blob(self, blob_sha: str) -> Result[bytes, ReaderIngestError]:
        if blob_sha not in self._blobs:
            return Err(ReaderIngestError(ErrorCode.MISSING_REQUIRED_FILE, f"Missing blob {blob_sha}"))
        return Ok(self._blobs[blob_sha])


def test_git_atlas_parser_auto_detects_dag_v2_and_truncates_oversized_locators() -> None:
    oversized = b"B" * (MAX_INLINE_BLOB_BYTES + 200)
    oversized_sha = hashlib.sha256(oversized).hexdigest()
    small = b"theorem foo : True := trivial\n"
    small_sha = hashlib.sha256(small).hexdigest()
    doc_sha = "c" * 64

    files = {
        "dag/v2/manifest.json": json.dumps({"schema_version": "2.0.0", "snapshot_seq": 7}).encode("utf-8"),
        "dag/taxonomy/subject_systems.json": json.dumps(
            [{"system": "MeSH", "domain": "Medicine", "label": "MeSH", "cross_domain_default_edge": "motivates_bridge"}]
        ).encode("utf-8"),
        "dag/v2/indexes/terms_catalog.json": json.dumps({"T_CLIN": "MED-01"}).encode("utf-8"),
        "dag/v2/nodes/00/med-01.json": json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "MED-01",
                "code": "MED-01",
                "title": "Clinical Protocol",
                "statement": "Baseline terms.",
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "1_MED",
                "holds_on": [],
                "defines_terms": ["T_CLIN"],
                "subjects": [{"system": "MeSH", "code": "D004813", "key": "epidemiology", "label": "Epidemiology", "role": "primary"}],
                "outgoing_edge_ids": ["EDGE::MED-01::supplies_terms::MED-02"],
                "incoming_edge_ids": [],
                "artifacts": [
                    {"kind": "local_disk", "role": "oversized_data", "path": "dag/data/huge.txt", "content_sha256": oversized_sha},
                    {"kind": "external_uri", "role": "preprint", "scheme": "arxiv", "uri": "https://arxiv.org/abs/2501.00001", "identifier": "2501.00001"},
                ],
                "revision": 1,
                "gate_status": "OWED",
            }
        ).encode("utf-8"),
        "dag/v2/nodes/00/med-02.json": json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "MED-02",
                "code": "MED-02",
                "title": "Derived Outcome",
                "statement": "Follows from MED-01.",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "1_MED",
                "holds_on": ["T_CLIN"],
                "defines_terms": [],
                "subjects": [],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": ["EDGE::MED-01::supplies_terms::MED-02"],
                "artifacts": [
                    {"kind": "lean_decl", "role": "proof", "module": "Med.Core", "file": "lean4/Med.lean", "theorems": ["foo"], "source_sha256": small_sha},
                    {"kind": "local_disk", "role": "missing_ref", "path": "does/not/exist.md"},
                ],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ).encode("utf-8"),
        "dag/v2/edges/00/e1.json": json.dumps(
            {
                "schema_version": "2.0.0",
                "edge_id": "EDGE::MED-01::supplies_terms::MED-02",
                "from_id": "MED-01",
                "to_id": "MED-02",
                "kind": "supplies_terms",
                "is_deductive": True,
                "terms_applied": ["T_CLIN"],
                "edge_terms_docs": ["TDOC-1"],
                "gate_status": "APPROVED",
                "note": "supplies terms",
            }
        ).encode("utf-8"),
        "dag/v2/terms_docs/00/tdoc-1.json": json.dumps(
            {
                "doc_id": "TDOC-1",
                "title": "Terms approval",
                "rule_ids": ["R1"],
                "terms_applied": ["T_CLIN"],
                "rationale": "Verified binding.",
                "countermodels_and_excluded_scope": [],
                "witness_locators": [],
                "approval_status": "APPROVED",
                "doc_sha256": doc_sha,
            }
        ).encode("utf-8"),
        "dag/v2/receipts/gates/med-02.json": json.dumps(
            {
                "schema_version": "omega_codex.dag_v2_gate_receipt/1",
                "target_id": "MED-02",
                "target_kind": "node",
                "status": "PASS",
                "mode": "strict",
                "checks": [],
                "receipt_sha256": "f" * 64,
                "evaluated_at_utc": "2026-11-25T00:00:00Z",
            }
        ).encode("utf-8"),
        "dag/data/huge.txt": oversized,
        "lean4/Med.lean": small,
    }

    rev = GitRevision.parse("a" * 40).value
    bundle_res = GitAtlasSnapshotParser().build_bundle(rev, _MemoryGitSource(files))
    assert bundle_res.is_ok(), bundle_res
    bundle = bundle_res.value

    assert bundle.dag_schema_version == "2.0.0"
    assert bundle.snapshot_seq == 7
    assert len(bundle.claims) == 2
    assert len(bundle.edges_v2) == 1
    assert len(bundle.edge_terms_docs) == 1
    assert len(bundle.subject_systems) == 1
    assert len(bundle.claim_subjects) == 1
    assert len(bundle.gate_receipts) == 1

    health_by_ref = {loc.target_ref: loc for loc in bundle.artifact_locators}
    assert health_by_ref["dag/data/huge.txt"].health_status == LocatorHealthStatus.TRUNCATED
    assert health_by_ref["dag/data/huge.txt"].is_truncated is True
    assert health_by_ref["dag/data/huge.txt"].body_omitted is True
    assert health_by_ref["lean4/Med.lean"].health_status == LocatorHealthStatus.PRESENT
    assert health_by_ref["does/not/exist.md"].health_status == LocatorHealthStatus.MISSING
    assert health_by_ref["https://arxiv.org/abs/2501.00001"].health_status == LocatorHealthStatus.UNVERIFIED_EXTERNAL


def test_sql_migrations_0005_and_0006_enforce_rls_and_search_path() -> None:
    sql5 = (MIGRATIONS_DIR / "0005_dag_v2_persistence.sql").read_text(encoding="utf-8")
    sql6 = (MIGRATIONS_DIR / "0006_dag_v2_rpcs_and_rls.sql").read_text(encoding="utf-8")

    for tbl in (
        "subject_systems",
        "claim_subjects",
        "edge_transitions",
        "edge_terms_docs",
        "artifact_locators",
        "gate_receipts",
        "proposals",
        "work_queue_leases",
    ):
        assert f"codex_reader.{tbl}" in sql5
        assert f"'{tbl}'" in sql6

    assert "SET search_path = ''" in sql6
    assert "((SELECT auth.uid()) IS NOT NULL)" in sql6
    assert "eligible_claims AS" in sql6
    assert "codex_reader.claim_work_lease" in sql6
    assert "GRANT EXECUTE ON FUNCTION codex_reader.search_claims_v2" in sql6
    assert "GRANT EXECUTE ON FUNCTION codex_reader.claim_work_lease" not in sql6


def test_build_bounded_excerpt_multibyte_utf8_boundary_safe() -> None:
    payload = (b"x" * 8190) + "🚀".encode("utf-8") + (b"y" * (MAX_INLINE_BLOB_BYTES + 1 - 8194))
    excerpt, line_count = build_bounded_excerpt(payload)
    assert "\ufffd" not in excerpt
    assert len(excerpt.encode("utf-8")) == 8190
    assert len(excerpt.encode("utf-8")) <= HEAD_EXCERPT_MAX_BYTES
    assert line_count == 1


def test_parse_dag_v2_bundle_fails_closed_on_malformed_terms_catalog() -> None:
    files = {
        "dag/v2/manifest.json": json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1}).encode("utf-8"),
        "dag/v2/indexes/terms_catalog.json": b"{invalid json",
    }
    rev = GitRevision.parse("b" * 40).value
    res = GitAtlasSnapshotParser().build_bundle(rev, _MemoryGitSource(files))
    assert res.is_err()
    assert res.error.code == ErrorCode.MALFORMED_SOURCE_DATA

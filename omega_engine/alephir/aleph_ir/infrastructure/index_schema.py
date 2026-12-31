"""Corpus index schema (infrastructure). Layer: infrastructure. Owns the SQLite schema, connect/init_db and the index error types for the index_* family. Storage only; confers no verification.

AuthorityEffect: None.
"""
from __future__ import annotations
import argparse, hashlib, json, sqlite3, sys
from ..domain.ir import (DeclRecord, Interner, exact_key, type_key, skeleton_key,
                 head_constant, node_content_key, read_jsonl)
from ..domain.schemas import evidence_completeness

# Schema history.  No production DB exists, so there is no in-place
# migration at any step: init_db refuses a non-current database instead
# of silently keeping old identity semantics; recreate and re-ingest.
# v1 -> v2 (MUSE-IR-002 slice A): content-key node identity, build/
# declaration/derived-evidence identity columns, stale flags.
# v2 -> v3 (MUSE-IR-003 slice C): checked_edge gains the proposition-
# bearing evidence columns + evidence_key (a v2 row has no proposition
# to migrate, so it cannot be upgraded authoritatively), FKs on derived
# evidence, and module_build attempt_seq.  Refusal, not migration, is
# the explicit story, consistent with v1 -> v2.
# v4 also binds the axiom audit into checked-edge identity.
# v5 (review 1872 F3, shared with the Rust store): ingest_generation and
# declaration.pending_generation. A row with a pending generation belongs
# to an unpublished (interrupted or running) ingest and no reader sees it.
SCHEMA_VERSION = 5


SCHEMA = """
CREATE TABLE IF NOT EXISTS inventory(
  id INTEGER PRIMARY KEY, path TEXT, sha256 TEXT, git_blob TEXT,
  repo_revision TEXT, package TEXT, module TEXT,
  pinned_toolchain TEXT, checked_toolchain TEXT,
  classification TEXT, record_json TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(path, sha256, evidence_version));
CREATE TABLE IF NOT EXISTS module_build(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, package TEXT NOT NULL DEFAULT '',
  source_sha256 TEXT NOT NULL DEFAULT '',
  import_closure_digest TEXT NOT NULL DEFAULT '',
  pinned_toolchain TEXT, checked_toolchain TEXT NOT NULL DEFAULT '',
  compile_status TEXT NOT NULL DEFAULT 'not_attempted',
  extraction_status TEXT NOT NULL DEFAULT 'not_attempted',
  attempt_seq INTEGER NOT NULL DEFAULT 1,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(module, package, source_sha256, import_closure_digest,
         checked_toolchain, evidence_version, attempt_seq));
CREATE TABLE IF NOT EXISTS expr_node(
  id INTEGER PRIMARY KEY, node_key TEXT NOT NULL UNIQUE,
  tag TEXT, scalars_json TEXT, child_ids_json TEXT,
  child_keys_json TEXT, child_pos_json TEXT);
CREATE TABLE IF NOT EXISTS ingest_generation(
  id INTEGER PRIMARY KEY,
  status TEXT NOT NULL CHECK(status IN ('open','published')),
  snapshot_digest TEXT);
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  pending_generation INTEGER REFERENCES ingest_generation(id));
CREATE INDEX IF NOT EXISTS decl_pending ON declaration(pending_generation)
  WHERE pending_generation IS NOT NULL;
-- Identity qualified by build; COALESCE keeps NULL build (no build) in the
-- identity instead of SQLite's NULLs-are-distinct escape.  Partial over
-- active rows: a stale row does not block an active replacement.
CREATE UNIQUE INDEX IF NOT EXISTS decl_identity_active ON declaration(
  module, name, owner, exact_key, COALESCE(module_build_id, 0),
  evidence_version) WHERE stale=0 AND superseded_by IS NULL;
CREATE INDEX IF NOT EXISTS decl_type_key ON declaration(type_key, id);
CREATE INDEX IF NOT EXISTS decl_skel ON declaration(skeleton_key, id);
CREATE INDEX IF NOT EXISTS decl_module ON declaration(module, id);
CREATE TABLE IF NOT EXISTS law_candidate(
  id INTEGER PRIMARY KEY,
  decl_id INTEGER NOT NULL REFERENCES declaration(id),
  law_kind TEXT, detail_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(decl_id, law_kind, detail_json, owner, evidence_version));
CREATE TABLE IF NOT EXISTS checked_edge(
  id INTEGER PRIMARY KEY,
  src_decl INTEGER NOT NULL REFERENCES declaration(id),
  dst_decl INTEGER NOT NULL REFERENCES declaration(id),
  relation TEXT, theorem_name TEXT NOT NULL DEFAULT '',
  environment TEXT NOT NULL DEFAULT '',
  proposition_json TEXT, contract_json TEXT, scope_json TEXT,
  hypotheses_json TEXT, substitution_json TEXT, proof_artifact_json TEXT,
  env_manifest_json TEXT, environment_kind TEXT,
  evidence_key TEXT NOT NULL UNIQUE,
  evidence_complete INTEGER NOT NULL DEFAULT 0,
  incomplete_reasons_json TEXT NOT NULL DEFAULT '[]',
  axiom_audit_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0);
CREATE INDEX IF NOT EXISTS checked_edge_pair
  ON checked_edge(src_decl, dst_decl, id);
CREATE TABLE IF NOT EXISTS counterexample(
  id INTEGER PRIMARY KEY,
  src_decl INTEGER NOT NULL REFERENCES declaration(id),
  dst_decl INTEGER NOT NULL REFERENCES declaration(id),
  witness_json TEXT, scope TEXT NOT NULL DEFAULT '',
  owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(src_decl, dst_decl, witness_json, scope, owner, evidence_version));
"""


class NodeKeyCollision(RuntimeError):
    """A stored expr_node row matches a content key but not the structure.

    Raised instead of overwriting: hashes index, they never prove
    equivalence, so a key match with different structure is corruption or
    a hash collision and must surface, not alias silently.
    """


class EvidenceReferenceError(ValueError):
    """Derived evidence referenced a nonexistent or stale declaration.

    Insertion is rejected (nothing is written) rather than recording
    active evidence against a declaration that is not active:
    Active(e) => Active(src) and Active(dst).
    """


def _canon_json(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def connect(path: str) -> sqlite3.Connection:
    conn = sqlite3.connect(path)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA foreign_keys=ON")
    return conn


def init_db(conn) -> None:
    existing = {r[0] for r in conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table'")}
    version = conn.execute("PRAGMA user_version").fetchone()[0]
    if existing & {"expr_node", "declaration", "module_build"} \
            and version != SCHEMA_VERSION:
        raise RuntimeError(
            f"index DB schema version {version} != {SCHEMA_VERSION}: "
            "older identity semantics are not migrated in place (a v2 "
            "checked_edge carries no proposition to upgrade); "
            "recreate the database and re-ingest")
    conn.executescript(SCHEMA)
    conn.execute(f"PRAGMA user_version={SCHEMA_VERSION}")
    conn.commit()


_BUILD_COLS = ["id", "module", "package", "source_sha256",
               "import_closure_digest", "pinned_toolchain",
               "checked_toolchain", "compile_status", "extraction_status",
               "attempt_seq", "evidence_version", "superseded_by"]


def _begin_immediate(conn) -> None:
    """Open a write transaction unless the caller already holds one, so
    check-then-insert invariants are transactional, not racy."""
    if not conn.in_transaction:
        conn.execute("BEGIN IMMEDIATE")


_EDGE_COLS = ["id", "src_decl", "dst_decl", "relation", "theorem_name",
              "environment", "proposition_json", "contract_json",
              "scope_json", "hypotheses_json", "substitution_json",
              "proof_artifact_json", "env_manifest_json",
              "environment_kind", "evidence_key", "evidence_complete",
              "incomplete_reasons_json", "axiom_audit_json", "owner",
              "evidence_version", "superseded_by", "stale"]

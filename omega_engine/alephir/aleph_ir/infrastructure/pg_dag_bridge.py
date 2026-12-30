"""Read-only staging projection from Aleph IR SQLite into omega_codex PG/DAG schemas.

AuthorityEffect: None.

Aligned with `dag/documentation/05_postgresql_architecture_and_sync.md`
(`codex_studio`, `omega_memory`, `codex_derivations`):
- Zero NULL fields in emitted staging records.
- SHA-256 content keys and full provenance preserved.
- Vector similarity is strictly tagged `vector_similarity_is_lead_only=True`
  (never proof of mathematical equivalence).
- Never connects to or modifies the live PostgreSQL database.
"""
from __future__ import annotations

import hashlib
import json
import sqlite3
from pathlib import Path
from typing import Any

STAGING_SCHEMA = "aleph_ir.pg_dag_staging/v1"


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _nonnull_str(value: Any, default: str = "") -> str:
    if value is None:
        return default
    return str(value)


def positional_refusal(substitution_json: Any) -> str | None:
    """Why an edge cannot be projected as a name-to-name morphism, or None.

    A staging morphism records only ``src_name -> dst_name``: it can carry
    no universe correspondence, so a reader takes it as positional
    (``A.{u,v}`` against ``B.{u,v}``).  An edge proved at a universe
    permutation (``A.{u,v}`` against ``B.{v,u}``), or at different level
    arguments on the two heads, is refused rather than projected (review F02).
    """
    if substitution_json is None:
        return None
    try:
        sub = json.loads(substitution_json)
    except (TypeError, ValueError):
        return "substitution_json is not valid JSON"
    if not isinstance(sub, dict):
        return None
    corr = sub.get("universe_correspondence")
    if isinstance(corr, dict) and corr.get("kind") not in (None, "identity"):
        return ("universe correspondence is "
                f"{corr.get('kind')} {corr.get('positions')}; a name-to-name "
                "morphism would read it as positional")
    if sub.get("left_universes") != sub.get("right_universes"):
        return ("heads are instantiated at different universe arguments; a "
                "name-to-name morphism would read them as positional")
    return None


def export_staging_bundle(db_path: Path | str, *, limit: int = 5000) -> dict[str, Any]:
    """Project active declarations, edges, and snapshots into zero-NULL staging dicts."""
    conn = sqlite3.connect(str(db_path))
    try:
        tables = {
            r[0] for r in conn.execute(
                "SELECT name FROM sqlite_master WHERE type='table'"
            ).fetchall()
        }
        snapshots = []
        if "corpus_snapshot" in tables:
            for row in conn.execute(
                "SELECT snapshot_digest, compiler_identity, exporter_identity, "
                "representation_version, corpus_contract_version, proof_body_policy, "
                "records_seen, records_inserted, status FROM corpus_snapshot ORDER BY id ASC"
            ).fetchall():
                snapshots.append({
                    "snapshot_digest": _nonnull_str(row[0]),
                    "compiler_identity": _nonnull_str(row[1]),
                    "exporter_identity": _nonnull_str(row[2]),
                    "representation_version": _nonnull_str(row[3], "expr-node-v2"),
                    "corpus_contract_version": _nonnull_str(row[4], "export-ir-v1"),
                    "proof_body_policy": _nonnull_str(row[5], "unknown"),
                    "records_seen": int(row[6] or 0),
                    "records_inserted": int(row[7] or 0),
                    "status": _nonnull_str(row[8], "unknown"),
                })

        decl_objects = []
        for row in conn.execute(
            "SELECT d.id, d.module, d.name, d.kind, d.owner, d.universe_count, "
            "d.exact_key, d.type_key, d.skeleton_key, d.head_constant, "
            "m.checked_toolchain, m.package, m.source_sha256 "
            "FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id "
            "WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL "
            "ORDER BY d.id ASC LIMIT ?",
            (int(limit),),
        ).fetchall():
            identity_payload = json.dumps(
                [row[1], row[2], row[6], row[10] or ""],
                separators=(",", ":"),
                ensure_ascii=False,
            )
            decl_objects.append({
                "object_id": f"decl:{_sha256_text(identity_payload)[:24]}",
                "target_schema": "omega_memory.claim_versions",
                "module": _nonnull_str(row[1]),
                "name": _nonnull_str(row[2]),
                "kind": _nonnull_str(row[3], "unknown"),
                "owner": _nonnull_str(row[4]),
                "universe_count": int(row[5] or 0),
                "exact_key": _nonnull_str(row[6]),
                "type_key": _nonnull_str(row[7]),
                "skeleton_key": _nonnull_str(row[8]),
                "head_constant": _nonnull_str(row[9]),
                "checked_toolchain": _nonnull_str(row[10]),
                "package": _nonnull_str(row[11]),
                "source_sha256": _nonnull_str(row[12]),
                "epistemic_role": "extracted_declaration",
                "vector_similarity_is_lead_only": True,
                "authority_effect": "None",
            })

        edges = []
        refused = []
        if "checked_edge" in tables:
            for row in conn.execute(
                "SELECT e.evidence_key, e.relation, e.theorem_name, e.environment, "
                "e.evidence_complete, s.name, d.name, e.substitution_json "
                "FROM checked_edge e "
                "JOIN declaration s ON s.id=e.src_decl "
                "JOIN declaration d ON d.id=e.dst_decl "
                "WHERE e.stale=0 AND e.superseded_by IS NULL "
                "ORDER BY e.id ASC LIMIT ?",
                (int(limit),),
            ).fetchall():
                reason = positional_refusal(row[7])
                if reason is not None:
                    refused.append({
                        "evidence_key": _nonnull_str(row[0]),
                        "src_name": _nonnull_str(row[5]),
                        "dst_name": _nonnull_str(row[6]),
                        "relation": _nonnull_str(row[1], "unresolved"),
                        "reason": reason,
                        "authority_effect": "None",
                    })
                    continue
                edges.append({
                    "evidence_key": _nonnull_str(row[0]),
                    "target_schema": "codex_derivations.dag_morphism",
                    "morphism_kind": _nonnull_str(row[1], "unresolved"),
                    "theorem_name": _nonnull_str(row[2]),
                    "environment": _nonnull_str(row[3]),
                    "evidence_complete": bool(row[4]),
                    "src_name": _nonnull_str(row[5]),
                    "dst_name": _nonnull_str(row[6]),
                    "vector_similarity_is_lead_only": True,
                    "authority_effect": "None",
                })

        return {
            "schema": STAGING_SCHEMA,
            "authority_effect": "None",
            "source_sqlite_db": str(db_path),
            "target_pg_database": "omega_codex (read-only staging projection; live DB untouched)",
            "target_library_schema": "omega_library",
            "vector_similarity_is_lead_only": True,
            "snapshots": snapshots,
            "declarations": decl_objects,
            "morphisms": edges,
            "refused_morphisms": refused,
        }
    finally:
        conn.close()


def assert_zero_nulls(bundle: dict[str, Any]) -> None:
    """Verify zero None values exist inside emitted staging records."""
    for section in ("snapshots", "declarations", "morphisms"):
        for idx, rec in enumerate(bundle.get(section, [])):
            for k, v in rec.items():
                if v is None:
                    raise ValueError(f"NULL value in {section}[{idx}].{k}")


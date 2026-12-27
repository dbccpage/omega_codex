"""Evidence rows for the corpus index (infrastructure). Layer: infrastructure. Owns law-candidate, checked-edge and counterexample rows. A stored checked edge records that a checker ran elsewhere; storage confers no verification.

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

from .index_builds import ingest_records, query_declarations
from .index_schema import EvidenceReferenceError, SCHEMA_VERSION, _EDGE_COLS, _begin_immediate, _canon_json, connect, init_db


def _row_id(conn, table: str, where: str, args) -> int:
    row = conn.execute(
        f"SELECT id,stale,superseded_by FROM {table} WHERE {where}", args).fetchone()
    if row[1] or row[2] is not None:
        raise EvidenceReferenceError(
            f"{table} {row[0]} is historical; use a new evidence version")
    return row[0]


def _active_decl(conn, decl_id, role: str) -> tuple:
    """Identity tuple of an active declaration, else reject.

    Caller holds a write transaction (``_begin_immediate``), so the
    check and the subsequent insert are atomic: Active(e) =>
    Active(src) and Active(dst).  Stale/superseded and nonexistent
    declarations are both rejected; nothing is inserted explicitly
    stale.  Historical rows already stored stay queryable as stale.
    """
    if decl_id is None:
        raise EvidenceReferenceError(f"{role} declaration is None")
    row = conn.execute(
        "SELECT id,module,name,owner,exact_key,module_build_id,"
        "evidence_version,stale,superseded_by FROM declaration WHERE id=?",
        (decl_id,)).fetchone()
    if row is None:
        raise EvidenceReferenceError(
            f"{role} declaration id {decl_id} does not exist")
    if row[7] or row[8] is not None:
        raise EvidenceReferenceError(
            f"{role} declaration id {decl_id} ({row[2]}) is "
            "stale/superseded; refusing active evidence against it")
    # Declaration identity incl. row id as generation: a stale row and
    # its active replacement share the content identity, so the id is
    # what keeps evidence against each generation distinct.
    return row[:7]


def add_law_candidate(conn, decl_id, law_kind, detail=None, owner="",
                      evidence_version=1) -> int:
    """Per-instance identity: canonical detail is part of the key, so two
    distinct instances for one declaration/kind/owner coexist; the same
    instance (any dict key order) dedups.  Returns the row id."""
    detail_json = _canon_json(detail or {})
    _begin_immediate(conn)
    with conn:
        _active_decl(conn, decl_id, "law_candidate")
        conn.execute(
            "INSERT OR IGNORE INTO law_candidate(decl_id,law_kind,detail_json,"
            "owner,evidence_version) VALUES(?,?,?,?,?)",
            (decl_id, law_kind, detail_json, owner, evidence_version))
        return _row_id(conn, "law_candidate",
                       "decl_id IS ? AND law_kind IS ? AND detail_json=? "
                       "AND owner=? AND evidence_version=?",
                       (decl_id, law_kind, detail_json, owner, evidence_version))


def _evidence_key(src_identity, dst_identity, relation, *, contract,
                  proposition, scope, hypotheses, substitution,
                  proof_artifact, env_manifest, environment,
                  environment_kind, owner, evidence_version, axiom_audit) -> str:
    """Content address of one checked edge (schema v4).

    H(src identity, dst identity, relation, contract, elaborated
    proposition, scope, hypotheses, substitution, proof artifact, env
    manifest, axiom audit, owner, evidence_version). The theorem name
    is an attribute. Absent components hash as null, so
    incomplete evidence dedups only with equally incomplete evidence
    and never collides with a proposition-bearing record.
    """
    payload = ["checked-edge-v4", list(src_identity), list(dst_identity),
               relation, contract, proposition, scope, hypotheses,
               substitution, proof_artifact,
               env_manifest if env_manifest is not None else environment,
               environment_kind, axiom_audit, owner, evidence_version]
    return hashlib.sha256(_canon_json(payload).encode()).hexdigest()


def add_checked_edge(conn, src, dst, relation, theorem_name="", environment="",
                     axiom_audit=None, owner="", evidence_version=1, *,
                     proposition=None, contract=None, scope=None,
                     hypotheses=None, substitution=None, proof_artifact=None,
                     env_manifest=None, environment_kind=None) -> int:
    """Persist one checked edge; return its row id.

    Identity is the content address ``evidence_key`` (see
    ``_evidence_key``): the same pair/relation with a different
    proposition, contract, hypotheses, substitution, proof artifact or
    env manifest is a distinct row, while re-recording identical
    evidence dedups.  ``theorem_name`` is an attribute only.  The
    optional proposition-bearing kwargs are backward compatible: legacy
    calls without them still insert, but the row is marked
    ``evidence_complete=0`` / unpromotable with the missing components
    in ``incomplete_reasons`` instead of silently authoritative.
    Inserting against a stale/superseded or nonexistent src/dst is
    rejected (``EvidenceReferenceError``); see ``_active_decl``.
    """
    theorem_name = theorem_name or ""
    environment = environment or ""
    _begin_immediate(conn)
    with conn:
        src_identity = _active_decl(conn, src, "src")
        dst_identity = _active_decl(conn, dst, "dst")
        key = _evidence_key(
            src_identity, dst_identity, relation, contract=contract,
            proposition=proposition, scope=scope, hypotheses=hypotheses,
            substitution=substitution, proof_artifact=proof_artifact,
            env_manifest=env_manifest, environment=environment,
            environment_kind=environment_kind, owner=owner,
            evidence_version=evidence_version, axiom_audit=axiom_audit or [])
        complete, reasons = evidence_completeness(
            proposition=proposition, contract=contract,
            proof_artifact=proof_artifact, environment=environment,
            env_manifest=env_manifest)
        existing = conn.execute(
            "SELECT id,stale,superseded_by FROM checked_edge WHERE evidence_key=?",
            (key,)).fetchone()
        if existing is not None:
            if existing[1] or existing[2] is not None:
                raise EvidenceReferenceError(
                    f"checked_edge {existing[0]} with this evidence_key "
                    "is historical (stale); refusing to return it as "
                    "current evidence")
            return existing[0]
        cur = conn.execute(
            "INSERT INTO checked_edge(src_decl,dst_decl,relation,"
            "theorem_name,environment,proposition_json,contract_json,"
            "scope_json,hypotheses_json,substitution_json,"
            "proof_artifact_json,env_manifest_json,environment_kind,"
            "evidence_key,evidence_complete,incomplete_reasons_json,"
            "axiom_audit_json,owner,evidence_version)"
            " VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (src, dst, relation, theorem_name, environment,
             None if proposition is None else _canon_json(proposition),
             None if contract is None else _canon_json(contract),
             None if scope is None else _canon_json(scope),
             None if hypotheses is None else _canon_json(hypotheses),
             None if substitution is None else _canon_json(substitution),
             None if proof_artifact is None else _canon_json(proof_artifact),
             None if env_manifest is None else _canon_json(env_manifest),
             environment_kind, key, int(complete), _canon_json(reasons),
             _canon_json(axiom_audit or []), owner, evidence_version))
        return cur.lastrowid


def _edge_dict(row) -> dict:
    d = dict(zip(_EDGE_COLS, row))
    for field in ("proposition", "contract", "scope", "hypotheses",
                  "substitution", "proof_artifact", "env_manifest",
                  "incomplete_reasons", "axiom_audit"):
        raw = d.pop(field + "_json")
        d[field] = None if raw is None else json.loads(raw)
    d["evidence_complete"] = bool(d["evidence_complete"])
    d["currency"] = ("historical" if d["stale"] or d["superseded_by"] is not None
                     else "current")
    # Promotable = complete evidence against currently active decls.
    # (Staleness is propagated on invalidation, so stale=0 is the
    # stored witness; incomplete evidence is never promotable.)
    d["promotable"] = bool(d["evidence_complete"] and not d["stale"]
                           and d["superseded_by"] is None)
    return d


def get_checked_edge(conn, edge_id: int) -> dict:
    """One checked edge with proposition/contract/etc. parsed."""
    row = conn.execute(
        "SELECT " + ",".join(_EDGE_COLS) + " FROM checked_edge WHERE id=?",
        (edge_id,)).fetchone()
    if row is None:
        raise KeyError(f"checked_edge id {edge_id} not found")
    return _edge_dict(row)


def query_checked_edges(conn, *, src=None, dst=None, include_stale=False,
                        promotable_only=False, limit=1000) -> list:
    """Checked edges, current only by default.

    Historical (stale) rows are returned only with
    ``include_stale=True`` and are distinguished by ``stale=1`` /
    ``currency="historical"`` / ``promotable=False``.
    """
    if limit <= 0 or limit > 10000:
        raise ValueError("limit must be in 1..10000")
    where, args = [], []
    if src is not None: where.append("src_decl=?"); args.append(src)
    if dst is not None: where.append("dst_decl=?"); args.append(dst)
    if not include_stale: where.append("stale=0 AND superseded_by IS NULL")
    if promotable_only:
        where.append("evidence_complete=1 AND stale=0 "
                     "AND superseded_by IS NULL")
    sql = ("SELECT " + ",".join(_EDGE_COLS) + " FROM checked_edge"
           + (" WHERE " + " AND ".join(where) if where else "")
           + " ORDER BY id LIMIT ?")
    return [_edge_dict(r) for r in conn.execute(sql, (*args, limit))]


def add_counterexample(conn, src, dst, witness=None, scope="", owner="",
                       evidence_version=1) -> int:
    """Identity includes canonical witness and enumeration scope: distinct
    witnesses, or one witness under distinct scopes, coexist.  Returns
    the row id.  Like checked edges, insertion against a stale or
    nonexistent src/dst is rejected, not stored explicitly stale."""
    witness_json = _canon_json(witness or {})
    scope = scope or ""
    _begin_immediate(conn)
    with conn:
        _active_decl(conn, src, "src")
        _active_decl(conn, dst, "dst")
        old = conn.execute(
            "SELECT id,stale,superseded_by FROM counterexample "
            "WHERE src_decl=? AND dst_decl=? AND witness_json=? AND scope=? "
            "AND owner=? AND evidence_version=?",
            (src, dst, witness_json, scope, owner, evidence_version)).fetchone()
        if old is not None and (old[1] or old[2] is not None):
            raise EvidenceReferenceError(
                f"counterexample {old[0]} is historical; use a new evidence version")
        conn.execute(
            "INSERT OR IGNORE INTO counterexample(src_decl,dst_decl,"
            "witness_json,scope,owner,evidence_version) VALUES(?,?,?,?,?,?)",
            (src, dst, witness_json, scope, owner, evidence_version))
        return _row_id(conn, "counterexample",
                       "src_decl IS ? AND dst_decl IS ? AND witness_json=? "
                       "AND scope=? AND owner=? AND evidence_version=?",
                       (src, dst, witness_json, scope, owner, evidence_version))


def query_counterexamples(conn, *, src=None, dst=None, include_stale=False,
                          limit=1000) -> list:
    """Counterexamples, current only by default; historical rows are
    distinguished by ``stale``/``currency`` when included."""
    if limit <= 0 or limit > 10000:
        raise ValueError("limit must be in 1..10000")
    where, args = [], []
    if src is not None: where.append("src_decl=?"); args.append(src)
    if dst is not None: where.append("dst_decl=?"); args.append(dst)
    if not include_stale: where.append("stale=0 AND superseded_by IS NULL")
    cols = ["id", "src_decl", "dst_decl", "witness_json", "scope", "owner",
            "evidence_version", "superseded_by", "stale"]
    sql = ("SELECT " + ",".join(cols) + " FROM counterexample"
           + (" WHERE " + " AND ".join(where) if where else "")
           + " ORDER BY id LIMIT ?")
    out = []
    for row in conn.execute(sql, (*args, limit)):
        d = dict(zip(cols, row))
        d["witness"] = json.loads(d.pop("witness_json") or "{}")
        d["currency"] = ("historical" if d["stale"] or d["superseded_by"] is not None
                         else "current")
        out.append(d)
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="aleph_ir.infrastructure.index")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("init"); p.add_argument("--db", required=True)
    p = sub.add_parser("ingest"); p.add_argument("--db", required=True)
    p.add_argument("jsonl"); p.add_argument("--owner", default="")
    p = sub.add_parser("query"); p.add_argument("--db", required=True)
    p.add_argument("--type-key", default=None); p.add_argument("--module", default=None)
    p.add_argument("--limit", type=int, default=100); p.add_argument("--after-id", type=int, default=0)
    a = ap.parse_args(argv)
    conn = connect(a.db); init_db(conn)
    if a.cmd == "init":
        print(json.dumps({"ok": True, "schema_version": SCHEMA_VERSION}))
    elif a.cmd == "ingest":
        with open(a.jsonl) as fh:
            print(json.dumps(ingest_records(conn, read_jsonl(fh), owner=a.owner)))
    elif a.cmd == "query":
        print(json.dumps(query_declarations(
            conn, type_key_=a.type_key, module=a.module,
            limit=a.limit, after_id=a.after_id)))
    conn.close()
    return 0

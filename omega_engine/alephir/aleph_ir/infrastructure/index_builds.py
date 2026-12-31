"""Module build records for the corpus index (infrastructure). Layer: infrastructure. Owns build upserts, record ingest, staleness propagation and declaration queries. Storage only.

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

from .index_expr import _intern_into
from .index_schema import _BUILD_COLS, _begin_immediate, _canon_json


def upsert_module_build(conn, module, source_sha256="", package="",
                        import_closure_digest="", pinned_toolchain="",
                        checked_toolchain="", compile_status=None,
                        extraction_status=None, evidence_version=1) -> int:
    """Record a module build attempt; return the attempt row id.

    Lifecycle semantics (MUSE-IR-003 slice C): *immutable attempts*.
    Build identity is (module, package, source_sha256,
    import_closure_digest, checked_toolchain, evidence_version).  The
    first call for an identity inserts attempt 1 (statuses default to
    ``not_attempted``).  A later call asserting a different
    compile/extraction status (or a different pinned toolchain) inserts
    a new attempt row with a distinct id and the next ``attempt_seq``;
    earlier attempts are never updated, so ``not_attempted -> ok`` is
    accurately readable from both rows and from
    ``module_build_attempts``.  Re-asserting the latest attempt's
    statuses returns that attempt (idempotent), including ``ok`` after
    ``failed`` after ``ok``, which is a genuinely new attempt.
    Omitting a status (``None``, the default) asserts nothing: it
    returns the latest attempt unchanged rather than regressing it to
    ``not_attempted``.  (Pre-v3, status changes were silently ignored
    by INSERT OR IGNORE.)  Declarations qualify by attempt id, so
    evidence ingested under an earlier attempt stays bound to it.
    """
    # Identity fields are NOT NULL in schema; normalize None to "" so the
    # unique key cannot be escaped by NULLs-are-distinct.
    package = package or ""
    source_sha256 = source_sha256 or ""
    import_closure_digest = import_closure_digest or ""
    checked_toolchain = checked_toolchain or ""
    identity = (module, package, source_sha256, import_closure_digest,
                checked_toolchain, evidence_version)
    where = ("module=? AND package=? AND source_sha256=? "
             "AND import_closure_digest=? AND checked_toolchain=? "
             "AND evidence_version=?")
    _begin_immediate(conn)
    with conn:
        latest = conn.execute(
            "SELECT id,pinned_toolchain,compile_status,extraction_status,"
            f"attempt_seq FROM module_build WHERE {where} "
            "ORDER BY attempt_seq DESC LIMIT 1", identity).fetchone()
        if latest is None:
            cur = conn.execute(
                "INSERT INTO module_build(module,package,source_sha256,"
                "import_closure_digest,pinned_toolchain,checked_toolchain,"
                "compile_status,extraction_status,attempt_seq,"
                "evidence_version) VALUES(?,?,?,?,?,?,?,?,1,?)",
                (module, package, source_sha256, import_closure_digest,
                 pinned_toolchain, checked_toolchain,
                 compile_status or "not_attempted",
                 extraction_status or "not_attempted", evidence_version))
            return cur.lastrowid
        lid, lpinned, lcompile, lextraction, lseq = latest
        compile_status = lcompile if compile_status is None else compile_status
        extraction_status = (lextraction if extraction_status is None
                             else extraction_status)
        pinned = pinned_toolchain or lpinned
        if (compile_status, extraction_status, pinned) == \
                (lcompile, lextraction, lpinned):
            return lid
        cur = conn.execute(
            "INSERT INTO module_build(module,package,source_sha256,"
            "import_closure_digest,pinned_toolchain,checked_toolchain,"
            "compile_status,extraction_status,attempt_seq,evidence_version)"
            " VALUES(?,?,?,?,?,?,?,?,?,?)",
            (module, package, source_sha256, import_closure_digest,
             pinned, checked_toolchain, compile_status, extraction_status,
             lseq + 1, evidence_version))
        return cur.lastrowid


def get_module_build(conn, build_id: int) -> dict:
    """One module-build attempt row as a dict (KeyError if absent)."""
    row = conn.execute(
        "SELECT " + ",".join(_BUILD_COLS) + " FROM module_build WHERE id=?",
        (build_id,)).fetchone()
    if row is None:
        raise KeyError(f"module_build id {build_id} not found")
    return dict(zip(_BUILD_COLS, row))


def module_build_attempts(conn, build_id: int) -> list:
    """All attempts sharing `build_id`'s identity, in attempt order."""
    build = get_module_build(conn, build_id)
    rows = conn.execute(
        "SELECT " + ",".join(_BUILD_COLS) + " FROM module_build WHERE "
        "module=? AND package=? AND source_sha256=? "
        "AND import_closure_digest=? AND checked_toolchain=? "
        "AND evidence_version=? ORDER BY attempt_seq",
        (build["module"], build["package"], build["source_sha256"],
         build["import_closure_digest"], build["checked_toolchain"],
         build["evidence_version"]))
    return [dict(zip(_BUILD_COLS, r)) for r in rows]


def ingest_records(conn, records, owner="", module_build_id=None,
                   evidence_version=1) -> dict:
    """One transaction per call: crash mid-ingest rolls back whole batch."""
    stats = dict(seen=0, inserted=0, deduped=0)
    with conn:
        for r in records:
            stats["seen"] += 1
            type_root = _intern_into(conn, Interner(), r.type_tree)
            body_root = _intern_into(conn, Interner(), r.body_tree)
            cur = conn.execute(
                "INSERT OR IGNORE INTO declaration(module,name,kind,owner,"
                "universe_count,level_params_json,exact_key,type_key,"
                "skeleton_key,head_constant,type_root,body_root,record_json,"
                "module_build_id,evidence_version)"
                " VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (r.module, r.name, r.kind, owner, r.universe_count,
                 _canon_json(r.level_params), exact_key(r), type_key(r),
                 skeleton_key(r), head_constant(r.type_tree), type_root,
                 body_root, _canon_json(r.to_json()), module_build_id,
                 evidence_version))
            if cur.rowcount:
                stats["inserted"] += 1
            else:
                stats["deduped"] += 1
    return stats


def _propagate_stale(conn, decl_where: str, args) -> None:
    """Mark derived evidence stale for declarations matching decl_where.

    Caller must already have marked those declarations stale (or do so in
    the same transaction); decl_where selects declaration ids.
    """
    ids = f"(SELECT id FROM declaration WHERE {decl_where})"
    conn.execute(
        f"UPDATE law_candidate SET stale=1 WHERE stale=0 AND decl_id IN {ids}",
        args)
    conn.execute(
        f"UPDATE checked_edge SET stale=1 WHERE stale=0 "
        f"AND (src_decl IN {ids} OR dst_decl IN {ids})", args + args)
    conn.execute(
        f"UPDATE counterexample SET stale=1 WHERE stale=0 "
        f"AND (src_decl IN {ids} OR dst_decl IN {ids})", args + args)


def invalidate_module(conn, module: str, new_evidence_version=None) -> int:
    """Mark a module's declarations stale (changed digest / rebuild) and
    propagate stale to derived evidence.  Declarations qualified by one
    of the module's builds are stale too, whatever module they claim.
    Rows are retained as versioned evidence, never deleted."""
    where = ("module=? OR module_build_id IN "
             "(SELECT id FROM module_build WHERE module=?)")
    with conn:
        cur = conn.execute(
            f"UPDATE declaration SET stale=1 WHERE stale=0 AND ({where})",
            (module, module))
        _propagate_stale(conn, where, (module, module))
        conn.execute(
            "UPDATE module_build SET superseded_by=? WHERE module=? "
            "AND superseded_by IS NULL",
            (new_evidence_version, module))
    return cur.rowcount


def invalidate_build(conn, module_build_id: int, superseded_by=None) -> int:
    """Mark every declaration qualified by this build stale, propagate
    stale to derived evidence, and supersede the build row."""
    with conn:
        cur = conn.execute(
            "UPDATE declaration SET stale=1 WHERE stale=0 "
            "AND module_build_id=?", (module_build_id,))
        _propagate_stale(conn, "module_build_id=?", (module_build_id,))
        conn.execute(
            "UPDATE module_build SET superseded_by=? WHERE id=? "
            "AND superseded_by IS NULL", (superseded_by, module_build_id))
    return cur.rowcount


def query_declarations(conn, *, type_key_=None, skeleton_key_=None, module=None,
                       limit=100, after_id=0, include_stale=False) -> list:
    """Bounded keyset-paginated query."""
    if limit <= 0 or limit > 10000:
        raise ValueError("limit must be in 1..10000")
    where, args = ["id > ?"], [after_id]
    if type_key_: where.append("type_key=?"); args.append(type_key_)
    if skeleton_key_: where.append("skeleton_key=?"); args.append(skeleton_key_)
    if module: where.append("module=?"); args.append(module)
    if not include_stale: where.append("stale=0 AND superseded_by IS NULL")
    where.append("pending_generation IS NULL")
    cols = ["id", "module", "name", "kind", "owner", "exact_key", "type_key",
            "skeleton_key", "head_constant", "module_build_id",
            "evidence_version", "stale"]
    sql = ("SELECT " + ",".join(cols) + " FROM declaration WHERE "
           + " AND ".join(where) + " ORDER BY id LIMIT ?")
    return [dict(zip(cols, row)) for row in conn.execute(sql, (*args, limit))]

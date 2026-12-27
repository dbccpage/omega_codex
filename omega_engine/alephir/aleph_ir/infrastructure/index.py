"""Persistent SQLite index: module_build, declaration, expr_node,
law_candidate, checked_edge, counterexample, inventory.

Invariants: WAL + transactions (crash = rollback, no partial evidence);
versioned evidence (evidence_version, superseded_by); dedup by unique keys;
multiple owners per class preserved (no unique constraint on class keys);
bounded queries only (LIMIT + keyset pagination on id).

Identity (schema v4, extending MUSE-IR-002/003):
- expr_node identity is the recursive content key (tag + scalar payload +
  child content keys), never interner-local ids.  Nodes are immutable:
  persist is INSERT OR IGNORE plus full structural comparison on a key
  match; a mismatch raises NodeKeyCollision and nothing is overwritten.
  Reconstruction verifies every child row's content key against the
  expected child key, child-array lengths, and acyclicity.
- module_build identity includes package and import-closure digest;
  declaration identity is qualified by module_build_id; law_candidate
  identity is per-instance (canonical detail); counterexample identity
  includes canonical witness and enumeration scope.
- checked_edge identity is content-addressed evidence (v4):
  ``evidence_key = H(src identity, dst identity, relation, contract,
  elaborated proposition, scope, hypotheses, substitution, proof
  artifact, env manifest, axiom audit, owner, evidence_version)``. The theorem name
  is an attribute only, never identity: two ``check0`` proofs of
  ``P 0 ↔ Q 0`` and ``P 1 ↔ Q 1`` are distinct rows.  Evidence recorded
  without a proposition (legacy callers) is stored explicitly
  incomplete/unpromotable (``evidence_complete=0`` with reasons), never
  silently authoritative.
- Derived evidence (law candidates, checked edges, counterexamples)
  references declarations by foreign key, and insertion is transactional
  with the invariant Active(e) => Active(src) and Active(dst): inserting
  against a stale/superseded or nonexistent declaration is rejected
  (``EvidenceReferenceError``), for counterexamples as for checked
  edges.  Historical (stale) rows remain queryable, distinguished by
  ``stale``/``currency``; default queries return current rows only.
- Module builds are immutable attempts (v3): a status change under one
  build identity inserts a new attempt row with a distinct id and the
  next ``attempt_seq``; earlier attempts are never updated.  Omitting a
  status asserts nothing and returns the latest attempt.
- Invalidation marks declarations stale and propagates stale to derived
  evidence (law candidates, checked edges, counterexamples).  Declaration
  uniqueness holds over active rows only, so re-ingesting an identical
  declaration after invalidation (same evidence_version) inserts an active
  replacement while the stale row is retained as evidence.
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
SCHEMA_VERSION = 4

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
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0);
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

# --- expression DAG persistence -------------------------------------------
def _intern_into(conn, interner: Interner, tree):
    """Persist every node of `tree` immutably; return root row id.

    Children precede parents in interner order, so each row is inserted
    once with its final child row ids.  Existing rows are never UPDATEd:
    on a node_key match the full structure (tag, scalars, child positions,
    child content keys, child row ids) must agree, else NodeKeyCollision.
    """
    if tree is None:
        return None
    root_local = interner.intern(tree)
    row_of = {}
    for nid, (tag, scalars, children, child_pos) in enumerate(interner.nodes):
        key = interner.node_key(nid)
        child_keys = interner.child_keys(nid)
        child_ids = [row_of[c] for c in children]
        conn.execute(
            "INSERT OR IGNORE INTO expr_node(node_key,tag,scalars_json,"
            "child_ids_json,child_keys_json,child_pos_json)"
            " VALUES(?,?,?,?,?,?)",
            (key, tag, _canon_json(list(scalars)), _canon_json(child_ids),
             _canon_json(child_keys), _canon_json(list(child_pos))))
        row = conn.execute(
            "SELECT id,tag,scalars_json,child_ids_json,child_keys_json,"
            "child_pos_json FROM expr_node WHERE node_key=?",
            (key,)).fetchone()
        stored = (row[1], json.loads(row[2]), json.loads(row[5]),
                  json.loads(row[4]), json.loads(row[3]))
        expected = (tag, list(scalars), list(child_pos), child_keys, child_ids)
        if stored != expected:
            raise NodeKeyCollision(
                f"expr_node key {key}: stored structure {stored!r} != "
                f"persisted structure {expected!r}; refusing to overwrite")
        row_of[nid] = row[0]
    return row_of[root_local]

def persist_expr(conn, tree):
    """Persist one expression tree (fresh interner); return root row id.

    Invariant: resolve_expr(conn, persist_expr(conn, e)) == e for every
    tree e, regardless of what was persisted before, in any order.
    """
    with conn:
        return _intern_into(conn, Interner(), tree)

def resolve_expr(conn, root_id, expected_key=None):
    """Reconstruct the tree stored at expr_node row `root_id`.

    Hardened reconstruction (MUSE-IR-003 slice C): every node's stored
    key is re-derived from its stored structure and checked; the child
    arrays (ids / content keys / positions) must agree in length, with
    positions strictly increasing inside the reconstructed tree; each
    child row's own content key must equal the expected child key the
    parent recorded; and a reference cycle is detected explicitly.
    Any violation raises NodeKeyCollision (a missing child row raises
    KeyError) instead of silently resolving to a different expression
    or recursing forever.  Shared subtrees (a DAG, not a tree) resolve
    through the memo and are not cycles.
    """
    if root_id is None:
        return None
    memo = {}
    visiting = []  # stack of node ids on the current path (cycle check)

    def _load(nid, field, raw):
        try:
            value = json.loads(raw)
        except (TypeError, ValueError) as exc:
            raise NodeKeyCollision(
                f"expr_node id {nid}: {field} is not valid JSON") from exc
        if not isinstance(value, list):
            raise NodeKeyCollision(
                f"expr_node id {nid}: {field} is not a JSON array")
        return value

    def resolve(nid, expected_child_key=None):
        if nid in visiting:
            raise NodeKeyCollision(
                f"expr_node cycle: id {nid} is its own ancestor "
                f"(path {visiting + [nid]})")
        if nid in memo:
            tree, key = memo[nid]
            if expected_child_key is not None and key != expected_child_key:
                raise NodeKeyCollision(
                    f"expr_node id {nid}: content key {key} != expected "
                    f"child key {expected_child_key}")
            return tree
        row = conn.execute(
            "SELECT node_key,tag,scalars_json,child_ids_json,"
            "child_keys_json,child_pos_json FROM expr_node WHERE id=?",
            (nid,)).fetchone()
        if row is None:
            raise KeyError(f"expr_node id {nid} not found")
        key, tag = row[0], row[1]
        if expected_child_key is not None and key != expected_child_key:
            raise NodeKeyCollision(
                f"expr_node id {nid}: content key {key} != expected "
                f"child key {expected_child_key}; corrupt child reference")
        if not isinstance(tag, str) or not tag:
            raise NodeKeyCollision(f"expr_node id {nid}: bad tag {tag!r}")
        scalars = _load(nid, "scalars_json", row[2])
        child_ids = _load(nid, "child_ids_json", row[3])
        child_keys = _load(nid, "child_keys_json", row[4])
        child_pos = _load(nid, "child_pos_json", row[5])
        if not (len(child_ids) == len(child_keys) == len(child_pos)):
            raise NodeKeyCollision(
                f"expr_node id {nid}: child array lengths disagree "
                f"(ids={len(child_ids)}, keys={len(child_keys)}, "
                f"pos={len(child_pos)})")
        n = 1 + len(scalars) + len(child_ids)
        if (any(not isinstance(p, int) or isinstance(p, bool)
                or p < 1 or p >= n for p in child_pos)
                or child_pos != sorted(set(child_pos))):
            raise NodeKeyCollision(
                f"expr_node id {nid}: child positions {child_pos} are not "
                f"strictly increasing positions in a {n}-slot tree")
        if any(not isinstance(s, str) for s in scalars):
            raise NodeKeyCollision(
                f"expr_node id {nid}: scalars are not canonical strings")
        if any(not isinstance(c, int) or isinstance(c, bool)
               for c in child_ids):
            raise NodeKeyCollision(
                f"expr_node id {nid}: child ids are not integers")
        if any(not isinstance(k, str) for k in child_keys):
            raise NodeKeyCollision(
                f"expr_node id {nid}: child keys are not strings")
        if node_content_key(tag, scalars, child_pos, child_keys) != key:
            raise NodeKeyCollision(
                f"expr_node id {nid}: stored key {key} does not match "
                "its stored structure")
        visiting.append(nid)
        try:
            children = [resolve(c, k)
                        for c, k in zip(child_ids, child_keys)]
        finally:
            visiting.pop()
        if tag == "invalid" and not scalars and not children:
            tree = ["invalid"]
        else:
            tree = [None] * n
            tree[0] = tag
            si, ci = iter(scalars), iter(children)
            for i in range(1, n):
                if i in child_pos:
                    tree[i] = next(ci)
                else:
                    try:
                        tree[i] = json.loads(next(si))
                    except ValueError as exc:
                        raise NodeKeyCollision(
                            f"expr_node id {nid}: scalar is not valid "
                            "canonical JSON") from exc
        memo[nid] = (tree, key)
        return tree

    return resolve(root_id, expected_key)

# --- module builds and declarations ---------------------------------------
_BUILD_COLS = ["id", "module", "package", "source_sha256",
               "import_closure_digest", "pinned_toolchain",
               "checked_toolchain", "compile_status", "extraction_status",
               "attempt_seq", "evidence_version", "superseded_by"]

def _begin_immediate(conn) -> None:
    """Open a write transaction unless the caller already holds one, so
    check-then-insert invariants are transactional, not racy."""
    if not conn.in_transaction:
        conn.execute("BEGIN IMMEDIATE")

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
    cols = ["id", "module", "name", "kind", "owner", "exact_key", "type_key",
            "skeleton_key", "head_constant", "module_build_id",
            "evidence_version", "stale"]
    sql = ("SELECT " + ",".join(cols) + " FROM declaration WHERE "
           + " AND ".join(where) + " ORDER BY id LIMIT ?")
    return [dict(zip(cols, row)) for row in conn.execute(sql, (*args, limit))]

# --- derived evidence -------------------------------------------------------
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

_EDGE_COLS = ["id", "src_decl", "dst_decl", "relation", "theorem_name",
              "environment", "proposition_json", "contract_json",
              "scope_json", "hypotheses_json", "substitution_json",
              "proof_artifact_json", "env_manifest_json",
              "environment_kind", "evidence_key", "evidence_complete",
              "incomplete_reasons_json", "axiom_audit_json", "owner",
              "evidence_version", "superseded_by", "stale"]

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

if __name__ == "__main__":
    sys.exit(main())

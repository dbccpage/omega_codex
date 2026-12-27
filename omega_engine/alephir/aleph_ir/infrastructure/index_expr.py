"""Expression interning for the corpus index (infrastructure). Layer: infrastructure. Owns persist/resolve of expression DAG rows in the SQLite index. Storage only; no semantics.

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

from .index_schema import NodeKeyCollision, _canon_json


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

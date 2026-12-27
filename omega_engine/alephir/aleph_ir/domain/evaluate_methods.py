"""Detection-method implementations for evaluation (domain). Layer: domain, pure apart from seeded timing fields. Owns name/tree/typed-law/recorded-evidence methods. Recorded evidence is reported at its recorded level, never promoted.

AuthorityEffect: None.
"""
from __future__ import annotations

import difflib
import json
import random
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from ..domain import detect_laws as _detect_laws
from ..domain import detect_records as _detect_records
from ..domain import schemas as _schemas


from .evaluate_records import DEFAULT_TOOLCHAIN, Decl, Edge, POSITIVE, _LEVEL_RANK, evidence_status


def normalize_name(name: str) -> str:
    last = name.rsplit(".", 1)[-1].lower()
    return re.sub(r"[^a-z0-9]", "", last)


def name_similarity(a: str, b: str) -> float:
    na, nb = normalize_name(a), normalize_name(b)
    if not na or not nb:
        return 0.0
    ratio = difflib.SequenceMatcher(None, na, nb).ratio()
    # Containment (normalize vs normalizeColumn) is a real retrieval signal.
    if na in nb or nb in na:
        ratio = max(ratio, min(len(na), len(nb)) / max(len(na), len(nb)) + 0.15)
    return min(ratio, 1.0)


def law_witnesses(type_tree, *, name: str = "_eval", file: str = "",
                  universes: int = 0, module: str = "",
                  group=None) -> list[dict]:
    """Distinct law-shape witnesses for one theorem type tree.

    Delegates to ``detect.detect_laws`` over one record carrying the
    caller's metadata (theorem name/file/universe count/module/group
    are preserved on every witness, not replaced by a synthetic
    identity).  Hits with no pilot role (representative,
    transformation_descent, certificate_validation) are skipped, and a
    reconstruction hit counts only when the recovered side is the
    identity (``extra["recovered"] == "identity"``), not a readout.
    Dedup is exact-witness only: hits differing in decoder, combiner,
    relation, direction, signature, or theorem stay distinct.
    A witness is a syntactic lead (``confidence`` from detect), not
    verification of the law.
    """
    if not isinstance(type_tree, list):
        return []
    hits = _detect_laws.detect_laws([_detect_records.Record(
        file, name, "theorem", universes, type_tree,
        group=group, module=module)])
    out: list[dict] = []
    seen = set()
    for hit in hits:
        role = hit.pilot_role
        if role is None:
            continue
        if hit.law == "reconstruction" \
                and hit.extra.get("recovered") != "identity":
            continue
        witness = hit.to_dict()
        witness["role"] = role
        # detect.LawHit.to_dict drops these; without them witnesses
        # from same-named theorems in different modules dedup away.
        witness["module"] = module
        witness["group"] = group
        key = json.dumps(witness, sort_keys=True, default=str)
        if key not in seen:
            seen.add(key)
            out.append(witness)
    return out


def law_roles(type_tree, **metadata) -> list[tuple[str, str]]:
    """Return [(role, operation_head)] for a theorem type tree.

    Projection of ``law_witnesses``: duplicate (role, operation)
    pairs collapse here by design; use ``law_witnesses`` when
    distinct witnesses (different decoder/combiner/relation/theorem)
    must not collapse.  ``metadata`` is forwarded to the record.
    """
    out: list[tuple[str, str]] = []
    for witness in law_witnesses(type_tree, **metadata):
        pair = (witness["role"], witness["operation"])
        if pair not in out:
            out.append(pair)
    return out


@dataclass
class MethodResult:
    method: str
    candidates: dict[str, list[str]] = field(default_factory=dict)  # query -> ranked names
    promoted: set[tuple[str, str]] = field(default_factory=set)
    index_bytes: int = 0
    wall_s: float = 0.0
    flags: Counter = field(default_factory=Counter)
    # Per-level counts over verification rows (recorded-evidence only);
    # kept out of flags, whose exact contents older reports pin.
    evidence_levels: Counter = field(default_factory=Counter)
    # Promoted pairs split by basis (recorded-evidence only):
    # current-replay vs recorded-but-not-replayed.  Syntactic-lead
    # methods leave both at zero; their promotions are leads.
    promoted_recorded_only: int = 0
    promoted_current_replay: int = 0


def _eligible_defs(decls: list[Decl]) -> list[Decl]:
    return [d for d in decls if d.kind == "def"
            and not re.search(r"(^|\.)match_\d+($|\.)", d.name)]


def _cross(decls: list[Decl], query: Decl) -> list[Decl]:
    """Candidates live in a different corpus when corpora are known.

    Exclusion is by exact identity, not display name: a same-named
    declaration in another module/file is a distinct candidate."""
    others = [d for d in decls if d.identity != query.identity]
    cross = [d for d in others if d.corpus != query.corpus]
    return cross or others


def method_name_search(decls, queries, **_) -> MethodResult:
    t0 = time.perf_counter()
    res = MethodResult("name-search")
    pool = _eligible_defs(decls)
    index = [[list(d.identity), normalize_name(d.name)] for d in pool]
    res.index_bytes = len(json.dumps(index, sort_keys=True).encode())
    for q in queries:
        scored = [(name_similarity(q.name, d.name), d.name) for d in _cross(pool, q)]
        ranked = [n for s, n in sorted(scored, key=lambda x: (-x[0], x[1])) if s >= 0.45]
        res.candidates[q.name] = ranked
        for s, n in scored:
            if s >= 0.90:
                res.promoted.add((q.name, n))
    res.wall_s = time.perf_counter() - t0
    return res


def _tree_key(d: Decl) -> str:
    return json.dumps([d.universes, d.type_tree, d.body_tree],
                      separators=(",", ":"), sort_keys=True)


def method_normalized_tree(decls, queries, **_) -> MethodResult:
    t0 = time.perf_counter()
    res = MethodResult("normalized-tree")
    pool = _eligible_defs(decls)
    index: dict[str, list[Decl]] = defaultdict(list)
    for d in pool:
        index[_tree_key(d)].append(d)
    res.index_bytes = sum(
        len(k.encode()) + sum(len(json.dumps(list(d.identity)))
                              for d in v)
        for k, v in index.items())
    for q in queries:
        # Distinct same-named identities stay distinct candidates
        # (the name may repeat in the ranked list).
        hits = [d.name for d in index.get(_tree_key(q), [])
                if d.identity != q.identity and d.corpus != q.corpus]
        if not hits:  # single-corpus fallback, mirroring _cross
            hits = [d.name for d in index.get(_tree_key(q), [])
                    if d.identity != q.identity]
        res.candidates[q.name] = sorted(hits)
        for n in hits:
            res.promoted.add((q.name, n))
    res.wall_s = time.perf_counter() - t0
    return res


def decl_role_witnesses(decls: list[Decl]) -> dict[tuple, list[dict]]:
    """Law witnesses per definition identity, via same-corpus theorems.

    Keyed by ``Decl.identity`` (corpus/module/file/name), never by
    display name: same-named definitions in different modules/files
    aggregate separately, and distinct witnesses (theorem identity,
    decoder, combiner, relation, direction, signature) do not dedup
    away.  Attribution is by exact operation name; an unqualified
    operation (or unqualified definition name) attributes only when
    exactly one eligible identity in the corpus matches by last
    component -- an ambiguous last component (``A.norm``'s theorem
    must not credit ``B.norm``) attributes to none.  Exact-name
    matches in several identities each receive the witness under
    their own key, with ``decl_identity`` recorded on the copy.
    """
    witnesses: dict[tuple, list[dict]] = defaultdict(list)
    seen: dict[tuple, set] = defaultdict(set)
    eligible = _eligible_defs(decls)
    for d in decls:
        if d.kind != "theorem":
            continue
        for witness in law_witnesses(
                d.type_tree, name=d.name, file=d.file,
                universes=d.universes, module=d.module, group=d.corpus):
            op = witness["operation"]
            pool = [e for e in eligible if e.corpus == d.corpus]
            targets = [e for e in pool if e.name == op]
            if not targets:
                last = op.rsplit(".", 1)[-1]
                targets = [e for e in pool if e.last == last
                           and ("." not in op or "." not in e.name)]
                if len({e.identity for e in targets}) != 1:
                    continue  # ambiguous last component: credit none
            for target in targets:
                copy_w = {**witness,
                          "decl_identity": list(target.identity)}
                ident = json.dumps(copy_w, sort_keys=True, default=str)
                if ident not in seen[target.identity]:
                    seen[target.identity].add(ident)
                    witnesses[target.identity].append(copy_w)
    return witnesses


def decl_roles(decls: list[Decl]) -> dict[tuple, set[str]]:
    """Roles per definition identity (projection of
    ``decl_role_witnesses``; distinct witnesses of one role collapse
    to that role here, identities never do)."""
    return {ident: {w["role"] for w in ws}
            for ident, ws in decl_role_witnesses(decls).items()}


def method_typed_law(decls, queries, **_) -> MethodResult:
    t0 = time.perf_counter()
    res = MethodResult("typed-law")
    pool = _eligible_defs(decls)
    roles = decl_roles(decls)
    res.index_bytes = len(json.dumps(
        [[list(k), sorted(v)] for k, v in roles.items()],
        sort_keys=True).encode())
    for q in queries:
        qroles = roles.get(q.identity, set())
        scored = []
        for d in _cross(pool, q):
            shared = qroles & roles.get(d.identity, set())
            if shared:
                scored.append((len(shared), name_similarity(q.name, d.name), d.name))
        ranked = [n for _, _, n in sorted(scored, key=lambda x: (-x[0], -x[1], x[2]))]
        res.candidates[q.name] = ranked
        for nshared, sim, n in scored:
            if nshared >= 1 and sim >= 0.50:
                res.promoted.add((q.name, n))
    res.wall_s = time.perf_counter() - t0
    return res


def method_recorded_evidence(decls, queries, *, verification=(),
                             expected_toolchain=DEFAULT_TOOLCHAIN,
                             expected_environment=None,
                             expected_environment_kind=None,
                             **_) -> MethodResult:
    """Score candidates from *recorded* verification rows.

    Nothing is replayed: promotion rests on the recorded evidence level
    (``evidence_status``).  Without ``expected_environment`` the bar is
    toolchain-compatible recorded evidence; with it, the bar is
    environment-compatible/current-replay complete evidence, so a
    changed dependency environment under the same Lean version, an
    equal-but-partial fingerprint, and proposition-less records are
    each flagged and not promoted.
    """
    t0 = time.perf_counter()
    res = MethodResult("recorded-evidence")
    res.index_bytes = len(json.dumps(
        [[e.left, e.right, e.evidence, e.toolchain] for e in verification]).encode())
    env_required = expected_environment is not None

    def level(e: Edge) -> str:
        return evidence_status(
            e, expected_toolchain,
            expected_environment=expected_environment,
            expected_environment_kind=expected_environment_kind)

    def promotable(e: Edge) -> bool:
        if e.evidence not in POSITIVE:
            return False
        if not env_required:
            return _LEVEL_RANK[level(e)] >= _LEVEL_RANK["toolchain-compatible"]
        return (_LEVEL_RANK[level(e)]
                >= _LEVEL_RANK["environment-compatible"]
                and e.evidence_complete)

    replayed_pairs: set[tuple[str, str]] = set()
    by_left: dict[str, list[Edge]] = defaultdict(list)
    for e in verification:
        by_left[e.left].append(e)
        by_left[e.right].append(Edge(
            e.right, e.left, e.evidence, e.toolchain, e.fine_class,
            e.owner, proposition=e.proposition, contract=e.contract,
            proof_artifact=e.proof_artifact, environment=e.environment,
            environment_kind=e.environment_kind,
            env_manifest=e.env_manifest, replayed=e.replayed))
    for q in queries:
        rows = by_left.get(q.name, [])
        ranked = sorted(rows, key=lambda e: (
            0 if promotable(e) else 1, -_LEVEL_RANK[level(e)], e.right))
        res.candidates[q.name] = [e.right for e in ranked]
        for e in rows:
            if promotable(e):
                res.promoted.add((q.name, e.right))
                if level(e) == "current-replay":
                    replayed_pairs.add((q.name, e.right))
    # Flag non-promoted positive records once per verification row (not
    # per query), with the reason the level fell short.
    for e in verification:
        res.evidence_levels[level(e)] += 1
        if e.evidence not in POSITIVE or promotable(e):
            continue
        if _schemas.normalize_toolchain(e.toolchain) is None:
            key = "toolchain_unknown_not_promoted"
        elif not _schemas.toolchain_matches(e.toolchain, expected_toolchain):
            key = "toolchain_mismatch_not_promoted"
        elif not e.evidence_complete:
            key = "incomplete_evidence_not_promoted"
        elif (e.environment_kind == _schemas.PARTIAL_FINGERPRINT_KIND
              or expected_environment_kind
              == _schemas.PARTIAL_FINGERPRINT_KIND
              or e.environment_kind != _schemas.FULL_ENVIRONMENT_KIND
              or expected_environment_kind
              != _schemas.FULL_ENVIRONMENT_KIND):
            key = "partial_fingerprint_not_promoted"
        else:
            key = "environment_mismatch_not_promoted"
        res.flags[key] += 1
    res.promoted_current_replay = len(replayed_pairs & res.promoted)
    res.promoted_recorded_only = (len(res.promoted)
                                  - res.promoted_current_replay)
    res.wall_s = time.perf_counter() - t0
    return res


method_lean_replay = method_recorded_evidence


METHODS = {
    "name-search": method_name_search,
    "normalized-tree": method_normalized_tree,
    "typed-law": method_typed_law,
    "recorded-evidence": method_recorded_evidence,
    # Backward-compat alias (deprecated name; same scoring, no replay).
    "lean-replay": method_recorded_evidence,
}

_CANONICAL_METHODS = ("name-search", "normalized-tree", "typed-law",
                      "recorded-evidence")

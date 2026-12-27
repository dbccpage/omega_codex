"""Method-comparison evaluation harness (MUSE-IR-001 slice 5).

AuthorityEffect: None.  This module only *measures* candidate-generation
methods against ground-truth edges; it promotes nothing in any source tree.
"Promotion" below is a per-method scoring rule used to count false
promotions, not an authority-bearing act.

Inputs
------
All producer formats are canonicalized through ``aleph_ir.schemas`` (the
shared versioned declaration/evidence schemas; MUSE-IR-002 slice D), so
no manual conversion is needed between slices:

* IR JSONL from ``lean/ExportIR.lean`` (``source_file`` / ``level_params``
  / ``type_tree`` / ``body_tree``, ``schema_version: 1``), pilot
  ``Export.lean`` list rows ``[file, name, kind, universe_count, type,
  body]``, or dict rows with ``file/name/kind/universes/type/body``.
  Source identity, universe count (``len(level_params)``), and corpus are
  derived by ``schemas.normalize_declaration_row``.
* Ground-truth / verification evidence as pilot TSV
  (``Aleph/Math/evidence/owner``, ``id/Aleph/Math/same_body/check``),
  generic ``left/right/evidence`` TSV/JSONL, or the verifier's JSON
  *array* of checked-edge rows (``class``/``relation`` such as
  ``kernel-definitional`` / ``proved-logical-iff``, full toolchain
  string + label).  ``schemas.normalize_evidence_row`` maps the fine
  verifier class to the coarse evidence class and normalizes the
  toolchain to its bare version, preserving both originals.

Evidence classes: ``RFL`` and ``IFF`` are positive bridges, ``SEPARATED``
is a negative bridge, ``UNRESOLVED`` is neither (a failed check is not a
separation; ``conditional`` / ``proved-propositional`` verifier rows also
map to ``UNRESOLVED`` -- they are not equivalence bridges).

Methods (spec Aleph_IR_NF.md section 4, "Next evaluation")
----------------------------------------------------------
``name-search``      normalized last-component name similarity (difflib).
``normalized-tree``  exact (universe count, type tree, body tree) key.
                     Body matching alone is expected to miss wrapper /
                     renamed-body bridges; that miss rate is the point.
``typed-law``        join on law-shape roles (classifier / idempotence /
                     readout_invariance / round_trip / binary_transport)
                     extracted from theorem conclusion trees, pilot
                     ``detect.py`` shape logic reimplemented here.
``recorded-evidence`` consume recorded verification rows (renamed from
                     ``lean-replay``, MUSE-IR-003 slice C: nothing is
                     replayed here, so the old name overstated the
                     evidence; ``lean-replay`` remains a backward-compat
                     alias in ``METHODS`` and in the report).  A candidate
                     is promoted only on ``RFL``/``IFF`` evidence at the
                     level the caller demands (see evidence levels
                     below).  Evidence recorded under a different
                     toolchain (e.g. pilot 4.33.0 vs a 4.35.0 check) is
                     flagged distinct and never promoted on the strength
                     of the old record.

Evidence levels (``evidence_status``): ``historical`` (toolchain
mismatch/unknown: a record only), ``toolchain-compatible`` (recorded
toolchain matches; environment not established), ``environment-compatible``
(toolchain matches *and* a full environment-manifest identity matches
the expected environment), ``current-replay`` (environment-compatible
and replayed in the current run, asserted via ``Edge.replayed`` -- never
inferred from a record).  A partial environment fingerprint
(``partial-replay-fingerprint``) or an unknown-kind environment identity
caps evidence at ``toolchain-compatible`` however well it matches: a
partial fingerprint is never sufficient for environment-compatible or
current evidence.  By default the method promotes toolchain-compatible
recorded evidence (its honest scope); when the caller supplies
``expected_environment``, promotion additionally requires
environment-compatible/current-replay *and* complete evidence
(proposition/contract/proof artifact/environment), so the same Lean
version with a changed dependency environment does not promote.

Metrics per method keep four things separate: the candidate basis
(``candidate_basis``: ``syntactic-lead`` for name/tree/law-shape, or
``recorded-evidence``), ground-truth hits (``ground_truth_hits_*``: a
ground-truth positive was among the candidates -- not verification by
the method; ``verified_hits_*`` is a deprecated alias of exactly those
counts, kept for existing consumers, and the table no longer uses it),
promotions resting on recorded evidence only
(``promoted_recorded_only``), and promotions resting on a current
replay (``promoted_current_replay``; zero unless a promotable row is
at ``current-replay`` level).  Also: eligible coverage,
candidates/query, missed known bridges, false promotions, unresolved
count, wall time, storage bytes.  Deterministic given a seed except
wall time.  Ground-truth/verification edges name declarations by
display name only, so hit/promotion scoring is name-level; declaration
identity (corpus/module/file/name) is distinguished in role
aggregation and candidate generation, and query names matching
several identities are reported in ``ambiguous_query_names``.

Fence: if no pilot ``decl.jsonl`` is present, ``--synthetic`` builds a
seeded synthetic corpus modelled on the pilot's shapes.  Synthetic numbers
measure the harness, not the corpus; no recall claim follows from them.
"""
from __future__ import annotations

import argparse
import difflib
import json
import random
import re
import time
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

try:  # package import (normal); plain import if run as a loose script
    from . import detect as _detect
    from . import schemas as _schemas
except ImportError:  # pragma: no cover
    import detect as _detect  # type: ignore
    import schemas as _schemas  # type: ignore

POSITIVE = set(_schemas.POSITIVE_EVIDENCE)
DEFAULT_TOOLCHAIN = "4.35.0"  # toolchain-upgraded label; pilot evidence is 4.33.0


# ---------------------------------------------------------------- records
@dataclass(frozen=True)
class Decl:
    file: str  # source_file identity (ExportIR) / pilot file
    name: str
    kind: str
    universes: int  # len(level_params)
    type_tree: object
    body_tree: object
    corpus: str
    module: str = ""
    level_params: tuple = ()
    schema_version: int = _schemas.DECLARATION_SCHEMA_VERSION

    @property
    def last(self) -> str:
        return self.name.rsplit(".", 1)[-1]

    @property
    def identity(self) -> tuple:
        """Exact declaration identity: same display name in a
        different corpus/module/file is a different declaration."""
        return (self.corpus, self.module, self.file, self.name)


@dataclass(frozen=True)
class Edge:
    left: str
    right: str
    evidence: str  # coarse class: RFL / IFF / SEPARATED / UNRESOLVED
    toolchain: str | None = None  # normalized bare version, if known
    fine_class: str | None = None  # verifier class/relation, verbatim
    owner: str | None = None
    # Proposition-bearing evidence identity (schemas v2); absent = the
    # record is incomplete and cannot promote as current evidence.
    proposition: object = None
    contract: object = None
    proof_artifact: object = None
    environment: str | None = None  # environment identity, if recorded
    environment_kind: str | None = None  # partial fingerprint vs full manifest
    env_manifest: object = None
    replayed: bool = False  # replayed in the current run (caller-asserted)

    @property
    def evidence_complete(self) -> bool:
        return _schemas.evidence_completeness(
            proposition=self.proposition, contract=self.contract,
            proof_artifact=self.proof_artifact,
            environment=self.environment,
            env_manifest=self.env_manifest)[0]


def corpus_of(file: str, name: str = "", module: str = "") -> str:
    """Corpus classification; see ``schemas.corpus_of`` (single owner)."""
    return _schemas.corpus_of(file, module, name)


def decl_from_row(row) -> Decl:
    """Canonical ``Decl`` from any producer row (see ``schemas``)."""
    r = _schemas.normalize_declaration_row(row)
    return Decl(r["source_file"], r["name"], r["kind"], r["universe_count"],
                r["type_tree"], r["body_tree"], r["corpus"],
                module=r["module"], level_params=tuple(r["level_params"]),
                schema_version=r["schema_version"])


def load_ir(path: str | Path) -> list[Decl]:
    """Load IR JSONL in any producer format (ExportIR / pilot / dict)."""
    return [decl_from_row(r) for r in _schemas.load_declaration_rows(path)]


def edge_from_row(row: dict, *, toolchain: str | None = None) -> Edge:
    """Canonical ``Edge`` from any producer row (see ``schemas``)."""
    r = _schemas.normalize_evidence_row(row, toolchain=toolchain)
    return Edge(r["left"], r["right"], r["evidence"], r["toolchain"],
                fine_class=r["class"], owner=r["owner"],
                proposition=r["proposition"], contract=r["contract"],
                proof_artifact=r["proof_artifact"],
                environment=r["environment"],
                environment_kind=r["environment_kind"],
                env_manifest=r["env_manifest"],
                replayed=bool(row.get("replayed")))


# ---------------------------------------------------------------- evidence levels
EVIDENCE_LEVELS = ("historical", "toolchain-compatible",
                   "environment-compatible", "current-replay")
_LEVEL_RANK = {name: i for i, name in enumerate(EVIDENCE_LEVELS)}


def evidence_status(edge: Edge, expected_toolchain=DEFAULT_TOOLCHAIN, *,
                    expected_environment=None,
                    expected_environment_kind=None) -> str:
    """Level of one recorded edge against the expected toolchain/env.

    ``historical`` < ``toolchain-compatible`` <
    ``environment-compatible`` < ``current-replay``.  Environment
    compatibility requires the expected environment to be supplied, the
    recorded identity to equal it, and *both* kinds to be a full
    environment manifest: a partial fingerprint (or unknown kind) caps
    at toolchain-compatible even when the values match, because the
    unhashed remainder of the environment may have changed.  Current
    replay additionally requires ``edge.replayed``; a recorded row alone
    is never current evidence.
    """
    if not _schemas.toolchain_matches(edge.toolchain, expected_toolchain):
        return "historical"
    full = _schemas.FULL_ENVIRONMENT_KIND
    env_ok = (expected_environment is not None
              and edge.environment is not None
              and edge.environment == expected_environment
              and edge.environment_kind == full
              and expected_environment_kind == full)
    if not env_ok:
        return "toolchain-compatible"
    return "current-replay" if edge.replayed else "environment-compatible"


def load_edges(path: str | Path, *, toolchain: str | None = None,
               evidence_key: str = "evidence") -> list[Edge]:
    """Load evidence in any producer format: pilot TSV, generic
    TSV/JSONL, or the verifier's JSON array of checked-edge rows.
    ``toolchain`` stamps rows that carry none of their own."""
    rows = _schemas.parse_rows_text(Path(path).read_text(),
                                    suffix=Path(path).suffix)
    edges = []
    for r in rows:
        if evidence_key != "evidence" and isinstance(r, dict) \
                and r.get(evidence_key) is not None:
            r = {**r, "evidence": r[evidence_key]}
        edges.append(edge_from_row(r, toolchain=toolchain))
    return edges


# ---------------------------------------------------------------- names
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


# ---------------------------------------------------------------- law shapes
# Law-shape detection has one owner: detect.detect_laws.  This module only
# projects its hits onto the pilot role names the retrieval methods use;
# it does not re-parse conclusion shapes.  Syntactic leads only: a shape
# hit does not prove a contract (spec section 3).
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
    hits = _detect.detect_laws([_detect.Record(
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


# ---------------------------------------------------------------- methods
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


# Backward-compat alias: the old name claimed a replay that never
# happened.  Kept so existing callers/reports keep working.
method_lean_replay = method_recorded_evidence


METHODS = {
    "name-search": method_name_search,
    "normalized-tree": method_normalized_tree,
    "typed-law": method_typed_law,
    "recorded-evidence": method_recorded_evidence,
    # Backward-compat alias (deprecated name; same scoring, no replay).
    "lean-replay": method_recorded_evidence,
}
# Canonical method names, in report order (aliases excluded so a method
# is never scored or counted twice).
_CANONICAL_METHODS = ("name-search", "normalized-tree", "typed-law",
                      "recorded-evidence")


# ---------------------------------------------------------------- scoring
def evaluate(decls: list[Decl], ground_truth: list[Edge],
             verification: list[Edge] | None = None,
             expected_toolchain: str = DEFAULT_TOOLCHAIN,
             expected_environment=None,
             expected_environment_kind=None) -> dict:
    by_name: dict[str, list[Decl]] = defaultdict(list)
    for d in decls:
        by_name[d.name].append(d)
    gt_lefts = sorted({e.left for e in ground_truth})
    # Edges are name-level: a query name matching several identities
    # is ambiguous.  Pick deterministically (lowest identity) and
    # report the ambiguity instead of last-row-wins by input order.
    ambiguous = sorted(n for n in gt_lefts
                       if len({d.identity for d in by_name.get(n, [])}) > 1)
    queries = [sorted(by_name[n], key=lambda d: d.identity)[0]
               for n in gt_lefts if n in by_name]
    positives = {(e.left, e.right) for e in ground_truth if e.evidence in POSITIVE}
    negatives = {(e.left, e.right) for e in ground_truth if e.evidence == "SEPARATED"}
    unresolved_gt = {(e.left, e.right) for e in ground_truth
                     if e.evidence == "UNRESOLVED"}
    eligible = _eligible_defs(decls)
    out: dict = {
        "decls": len(decls),
        "corpora": dict(Counter(d.corpus for d in decls)),
        "eligible_defs": len(eligible),
        "ground_truth_edges": len(ground_truth),
        "positive_bridges": len(positives),
        "separated": len(negatives),
        "unresolved_gt": len(unresolved_gt),
        "queries_total": len(gt_lefts),
        "queries_in_ir": len(queries),
        "ambiguous_query_names": ambiguous,
        "eligible_coverage": (len(queries) / len(gt_lefts)) if gt_lefts else 0.0,
        "expected_toolchain": expected_toolchain,
        "expected_environment": expected_environment,
        "expected_environment_kind": expected_environment_kind,
        # Shape/name/tree methods produce syntactic leads only; a
        # "verified hit" below means a ground-truth positive was
        # among the candidates, not that the method verified it.
        "shape_evidence_class": "syntactic-lead",
        "shape_is_verification": False,
        "methods": {},
    }
    for name in _CANONICAL_METHODS:
        fn = METHODS[name]
        r = fn(decls, queries, verification=verification or [],
               expected_toolchain=expected_toolchain,
               expected_environment=expected_environment,
               expected_environment_kind=expected_environment_kind)
        # Multiplicity counts: distinct same-named candidate
        # identities repeat in the ranked lists and must not
        # collapse into one candidate here.  Hit scoring below is
        # name-level because ground-truth edges carry names only.
        cand_pairs = {(q, c) for q, cs in r.candidates.items() for c in cs}
        top10 = {(q, c) for q, cs in r.candidates.items() for c in cs[:10]}
        false_prom = {p for p in r.promoted if p in negatives or p in unresolved_gt}
        unknown_prom = {p for p in r.promoted
                        if p not in positives and p not in false_prom}
        out["methods"][name] = {
            "candidates_per_query": (sum(len(c) for c in r.candidates.values())
                                     / len(queries)) if queries else 0.0,
            "candidates_total": sum(len(cs)
                                    for cs in r.candidates.values()),
            # Deprecated aliases of ground_truth_hits_*: a hit is a
            # ground-truth positive among candidates, not method
            # verification.  Kept for existing consumers.
            "verified_hits_first10": len(positives & top10),
            "verified_hits_total": len(positives & cand_pairs),
            "missed_known_bridges": len(positives - cand_pairs),
            "missed_in_first10": len(positives - top10),
            "false_promotions": len(false_prom),
            "promoted_total": len(r.promoted),
            "promoted_unknown": len(unknown_prom),
            "unresolved_count": len(unresolved_gt - cand_pairs)
                                + r.flags.get("toolchain_mismatch_not_promoted", 0)
                                + r.flags.get("toolchain_unknown_not_promoted", 0),
            "wall_s": round(r.wall_s, 6),
            "storage_bytes": r.index_bytes,
            "flags": dict(r.flags),
            "evidence_levels": dict(r.evidence_levels),
            "candidate_basis": ("recorded-evidence"
                                if name == "recorded-evidence"
                                else "syntactic-lead"),
            "evidence_basis": (
                f"recorded-evidence; {r.promoted_current_replay} "
                f"promoted on current replay, "
                f"{r.promoted_recorded_only} on recorded evidence only"
                if name == "recorded-evidence"
                else "syntactic-lead; not verification"),
            "promoted_recorded_only": r.promoted_recorded_only,
            "promoted_current_replay": r.promoted_current_replay,
            "ground_truth_hits_first10": len(positives & top10),
            "ground_truth_hits_total": len(positives & cand_pairs),
        }
    # Deprecated alias entry: identical scoring under the old name, so
    # existing reports/consumers reading methods["lean-replay"] keep
    # working without the method being scored twice.
    out["methods"]["lean-replay"] = dict(out["methods"]["recorded-evidence"])
    return out


def markdown_table(report: dict) -> str:
    cols = ["candidates_per_query", "ground_truth_hits_first10",
            "missed_known_bridges",
            "false_promotions", "unresolved_count", "wall_s", "storage_bytes"]
    lines = ["| method | " + " | ".join(c.replace("_", " ") for c in cols) + " |",
             "|---|" + "---:|" * len(cols)]
    for name, m in report["methods"].items():
        if name == "lean-replay":  # deprecated alias of recorded-evidence
            continue
        cells = [f"{m[c]:.3f}" if isinstance(m[c], float) else str(m[c]) for c in cols]
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    return "\n".join(lines)


# ---------------------------------------------------------------- synthetic
def _nm(name: str):
    parts = name.split(".")
    out = None
    for p in parts:
        out = [out, p]
    return out


def _c(name: str):
    return ["c", _nm(name), []]


def _app2(f, *args):
    for a in args:
        f = ["@", f, a]
    return f


def _pi(dom, body):
    return ["pi", 0, dom, body]


def _v(i):
    return ["v", i]


_NAT = _c("Nat")
_PROP = ["sort", ["0"]]
_PRED_TYPE = _pi(_pi(_v(0), _v(1)), _pi(_pi(_v(1), _v(2)), _PROP))  # (r:X->Y)(d:X->Z):Prop-ish
_PRED_BODY = _pi(_v(0), _v(0))
_WRAPPER_BODY = _app2(_c("B.ConstantOnFibers"), _v(1), _v(0))
_FACTORS_BODY = _app2(_c("Exists"), _v(0))


def _classifier_thm(op: str):
    # forall x y, op x = op y <-> E x y   (pilot classifier shape)
    lhs = _app2(_c("Eq"), _NAT, _app2(_c(op), _v(1)), _app2(_c(op), _v(0)))
    rhs = _app2(_c("E"), _v(1), _v(0))
    return _pi(_NAT, _pi(_NAT, _app2(_c("Iff"), lhs, rhs)))


def _readout_thm(readout: str, op: str):
    # forall x, readout (op x) = readout x   (readout_invariance shape)
    lhs = _app2(_c(readout), _app2(_c(op), _v(0)))
    rhs = _app2(_c(readout), _v(0))
    return _pi(_NAT, _app2(_c("Eq"), _NAT, lhs, rhs))


def synthetic_corpus(seed: int = 0):
    """Seeded corpus modelled on pilot shapes.  Returns (decls, gt, verification).

    Includes: same-body bridge, wrapper bridge (body differs, rfl holds),
    separated same-type pair (Factors pattern), same-name different-meaning,
    unresolved same-type pairs, classifier/readout law theorems on both
    sides, and one positive whose only verification record is stamped with
    the old 4.33.0 toolchain (recorded-evidence must flag, not promote, it).
    """
    D = lambda corpus, name, kind, ty, body=None, u=0: Decl(
        f"out/{corpus}/{name}.olean", name, kind, u, ty, body, corpus)
    decls = [
        D("Aleph", "A.FiberConstant", "def", _PRED_TYPE, _PRED_BODY, 3),
        D("Aleph", "A.FibreConstant", "def", _PRED_TYPE, _WRAPPER_BODY, 3),
        D("Aleph", "A.Factors", "def", _PRED_TYPE, _FACTORS_BODY, 3),
        D("Aleph", "A.Recoverable", "def", _PRED_TYPE, ["lam", 0, _NAT, _v(0)], 3),
        D("Math", "B.ConstantOnFibers", "def", _PRED_TYPE, _PRED_BODY, 3),
        D("Aleph", "A.SigEq", "def", _pi(_NAT, _PROP), _pi(_v(0), _v(0))),
        D("Math", "B.SigEq", "def", _pi(_NAT, _PROP), _pi(_v(0), _v(0))),
        D("Aleph", "A.ind", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, ["nat", 1]]),
        D("Math", "B.ind", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, ["nat", 2]]),
        D("Aleph", "A.rank", "def", _NAT, ["nat", 7]),
        D("Math", "B.rank", "def", _NAT, ["nat", 8]),
        D("Math", "B.capacity", "def", _NAT, ["nat", 9]),
        D("Aleph", "A.normalize", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, _v(0)]),
        D("Math", "B.normalizeColumn", "def", _pi(_NAT, _NAT),
          ["lam", 0, _NAT, _app2(_c("B.helper"), _v(0))]),
        D("Aleph", "A.labels", "def", _pi(_NAT, _NAT), ["lam", 0, _NAT, _v(0)]),
        D("Math", "B.labels", "def", _pi(_NAT, _NAT),
          ["lam", 0, _NAT, _app2(_c("B.helper"), _v(0))]),
        D("Aleph", "A.normalize_classifies", "theorem", _classifier_thm("A.normalize")),
        D("Math", "B.normalizeColumn_classifies", "theorem",
          _classifier_thm("B.normalizeColumn")),
        D("Aleph", "A.labels_idempotent", "theorem", _readout_thm("A.labels", "A.normalize")),
        D("Math", "B.labels_idempotent", "theorem", _readout_thm("B.labels", "B.normalizeColumn")),
        D("Aleph", "A.match_1", "def", _NAT, ["nat", 7]),  # ineligible: generated helper
    ]
    gt = [
        Edge("A.FiberConstant", "B.ConstantOnFibers", "RFL"),
        Edge("A.FibreConstant", "B.ConstantOnFibers", "RFL"),   # wrapper
        Edge("A.Factors", "B.ConstantOnFibers", "SEPARATED"),   # empty-domain pattern
        Edge("A.Recoverable", "B.ConstantOnFibers", "IFF"),
        Edge("A.SigEq", "B.SigEq", "RFL"),
        Edge("A.ind", "B.ind", "RFL"),
        Edge("A.rank", "B.rank", "SEPARATED"),                  # same name, diff meaning
        Edge("A.rank", "B.capacity", "UNRESOLVED"),
        Edge("A.normalize", "B.normalizeColumn", "RFL"),
        Edge("A.labels", "B.labels", "RFL"),
    ]
    tc = DEFAULT_TOOLCHAIN
    verification = [
        Edge("A.FiberConstant", "B.ConstantOnFibers", "RFL", tc),
        Edge("A.FibreConstant", "B.ConstantOnFibers", "RFL", tc),
        Edge("A.Factors", "B.ConstantOnFibers", "SEPARATED", tc),
        Edge("A.Recoverable", "B.ConstantOnFibers", "IFF", tc),
        Edge("A.SigEq", "B.SigEq", "RFL", tc),
        Edge("A.ind", "B.ind", "RFL", "4.33.0"),  # stale-toolchain record only
        Edge("A.rank", "B.capacity", "UNRESOLVED", tc),
        Edge("A.normalize", "B.normalizeColumn", "RFL", tc),
        Edge("A.labels", "B.labels", "RFL", tc),
    ]
    random.Random(seed).shuffle(decls)
    return decls, gt, verification


# ---------------------------------------------------------------- CLI
def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ir", help="IR JSONL (pilot decl.jsonl format)")
    ap.add_argument("--ground-truth", help="adjudicated.tsv or generic edge TSV/JSONL")
    ap.add_argument("--verification", help="results.tsv or generic verification rows")
    ap.add_argument("--verification-toolchain",
                    help="toolchain stamp for verification rows lacking one")
    ap.add_argument("--expected-toolchain", default=DEFAULT_TOOLCHAIN)
    ap.add_argument("--synthetic", action="store_true",
                    help="use the seeded synthetic corpus (fence: harness check only)")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", help="write JSON report here")
    args = ap.parse_args(argv)

    fence = None
    if args.synthetic or not args.ir:
        decls, gt, verification = synthetic_corpus(args.seed)
        fence = ("SYNTHETIC corpus (seed=%d): numbers measure the harness on "
                 "pilot-shaped fixtures, not corpus recall." % args.seed)
        if not args.synthetic:
            fence += " No --ir supplied (pilot decl.jsonl not present)."
    else:
        decls = load_ir(args.ir)
        gt = load_edges(args.ground_truth) if args.ground_truth else []
        verification = (load_edges(args.verification,
                                   toolchain=args.verification_toolchain)
                        if args.verification else [])
    report = evaluate(decls, gt, verification, args.expected_toolchain)
    if fence:
        report["fence"] = fence
        print(fence)
    print(f"decls={report['decls']} eligible_defs={report['eligible_defs']} "
          f"gt_edges={report['ground_truth_edges']} "
          f"positives={report['positive_bridges']} separated={report['separated']} "
          f"unresolved_gt={report['unresolved_gt']} "
          f"eligible_coverage={report['eligible_coverage']:.3f} "
          f"({report['queries_in_ir']}/{report['queries_total']} queries in IR)")
    print(markdown_table(report))
    if args.out:
        Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

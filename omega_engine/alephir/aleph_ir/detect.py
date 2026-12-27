"""Candidate detection + law patterns (MUSE-IR-001 slice 3). AuthorityEffect: None.

Generation only: every output is a syntactic lead / candidate for later Lean
replay (slice 4). Nothing here verifies definitional equality or a law.

Inputs are IR records in either form:
  * pilot JSONL rows ``[file, name, kind, universe_count, type_tree, body]``
  * ``ir.DeclRecord`` objects / dicts (slice 2 schema)
Tree tags: v/sort/c/@/lam/pi/let/nat/str/proj (+ fvar/mvar/invalid tolerated),
binder-kind ints, constant names as nested ``[parent, component]`` lists with
``None`` at the root, universe parameters numbered (``["u", i]``).

Design fences (spec Aleph_IR_NF.md sections 2-4):
  * Hashes are indexes only. Structural agreement (same type / same body) is
    claimed only after full canonical-tree comparison, so a hash collision
    can never manufacture a match.
  * Law hits join only on (subject operation, substitution signature), where
    the signature is the canonical function part of the operation application
    (constant + universe levels + parameter arguments before the
    distinguished variable). A classifier for N and a decoder for M != N, or
    for N at a different parameter substitution, never combine.
  * Representative is a joined law: classifier for c w.r.t. E *plus* a step
    E x (c x) with the same operation, signature and relation. Either half
    alone is not emitted as representative.
  * Hot buckets emit a bounded, deterministically ranked prefix and record
    ``incomplete=True`` with total/emitted/omitted counts.
  * Alias expansion unfolds one whitelist level, is count-bounded, and the
    original trees are always retained alongside the expanded ones.
"""
from __future__ import annotations

import argparse
import copy
import difflib
import hashlib
import itertools
import json
import re
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Iterable, Optional

try:  # slice-2 schema, when present
    from .ir import DeclRecord
except Exception:  # pragma: no cover - standalone use
    DeclRecord = None  # type: ignore

Tree = Any
CONFIDENCE = "syntactic-lead"

LAWS = (
    "classification",
    "representative",
    "idempotence",
    "readout_preservation",
    "reconstruction",
    "transformation_descent",
    "binary_transport",
    "certificate_validation",
)
# Pilot roles() names, for comparison against the pilot 42 hits.
PILOT_ROLE = {
    "classification": "classifier",
    "reconstruction": "round_trip",
    "readout_preservation": "readout_invariance",
    "idempotence": "idempotence",
    "binary_transport": "binary_transport",
}
_MATCH_HELPER = re.compile(r"(^|\.)match_\d+($|\.)")
_LOGICAL_HEADS = {"Eq", "Iff", "And", "Or", "Not", "Exists", "HEq"}
_ACCEPT_LEAVES = {
    "accept", "accepted", "accepts", "validate", "validates", "valid",
    "isValid", "is_valid", "check", "checks", "verify", "verifies",
    "certified", "admit", "admits",
}
_TRUE_LEAVES = {"true", "True"}


class IncompatibleJoin(ValueError):
    """Raised when two law hits must not be combined."""


# --------------------------------------------------------------------------
# Records
# --------------------------------------------------------------------------

@dataclass
class Record:
    """Normalized view over a pilot row or an ir.DeclRecord."""
    file: str
    name: str
    kind: str
    universe_count: int
    type_tree: Tree
    body: Tree = None
    group: Optional[str] = None
    module: str = ""

    @property
    def leaf(self) -> str:
        return self.name.rsplit(".", 1)[-1]


def record(file, name, kind, universe_count, type_tree, body=None,
           group=None, module="") -> Record:
    return Record(file, name, kind, int(universe_count), type_tree, body,
                  group, module)


def as_record(obj: Any) -> Record:
    if isinstance(obj, Record):
        return obj
    if isinstance(obj, (list, tuple)):  # pilot row
        f, name, kind, uc, ty, body = obj
        return Record(str(f), str(name), str(kind), int(uc), ty, body)
    if isinstance(obj, dict):
        if "type_tree" in obj or "body_tree" in obj:  # DeclRecord dict
            extra = obj.get("extra") or {}
            return Record(
                file=str(obj.get("source_file") or ""),
                name=str(obj["name"]), kind=str(obj["kind"]),
                universe_count=len(obj.get("level_params") or []),
                type_tree=obj.get("type_tree"), body=obj.get("body_tree"),
                group=extra.get("group"), module=str(obj.get("module") or ""))
        return Record(
            file=str(obj.get("file") or ""), name=str(obj["name"]),
            kind=str(obj["kind"]),
            universe_count=int(obj.get("universe_count") or 0),
            type_tree=obj.get("type_tree", obj.get("type")),
            body=obj.get("body"), group=obj.get("group"),
            module=str(obj.get("module") or ""))
    # DeclRecord-like object
    extra = getattr(obj, "extra", None) or {}
    return Record(
        file=str(getattr(obj, "source_file", "") or ""),
        name=str(obj.name), kind=str(obj.kind),
        universe_count=int(obj.universe_count),
        type_tree=obj.type_tree, body=getattr(obj, "body_tree", None),
        group=extra.get("group"), module=str(getattr(obj, "module", "") or ""))


def load_records(source) -> list[Record]:
    """Load JSONL from a path, a text stream, or an iterable of rows/lines."""
    if isinstance(source, (str, Path)):
        lines = Path(source).read_text().splitlines()
    elif hasattr(source, "read"):
        lines = source.read().splitlines()
    else:
        lines = list(source)
    out = []
    for line in lines:
        if isinstance(line, str):
            line = line.strip()
            if not line:
                continue
            line = json.loads(line)
        out.append(as_record(line))
    return out


def group_of(r: Record) -> str:
    """Corpus group for cross/within bucketing.

    Explicit group wins; otherwise pilot-compatible derivation: a path or
    module mentioning Aleph/Math groups under that name, else the first path
    component (or module head)."""
    if r.group:
        return r.group
    for text in (r.file, r.module):
        parts = re.split(r"[/.]", text or "")
        for want in ("Aleph", "Math"):
            if want in parts:
                return want
    parts = [p for p in re.split(r"[/.]", r.file or r.module or "") if p]
    return parts[0] if parts else ""


# --------------------------------------------------------------------------
# Tree primitives
# --------------------------------------------------------------------------

def canonical(tree: Tree):
    """Hashable canonical form; full structural identity of a tree."""
    if isinstance(tree, list):
        return tuple(canonical(x) for x in tree)
    if isinstance(tree, tuple):
        return tuple(canonical(x) for x in tree)
    if isinstance(tree, bool):  # keep distinct from int
        return ("bool", tree)
    return tree


def tree_key(tree: Tree) -> str:
    """Canonical JSON key (the full record compared before any claim)."""
    return json.dumps(tree, separators=(",", ":"), ensure_ascii=False,
                      sort_keys=True)


def key_hash(key: str) -> str:
    """Index hash only; never evidence of agreement by itself."""
    return hashlib.sha256(key.encode()).hexdigest()


def type_key_of(universe_count: int, type_tree: Tree) -> str:
    return tree_key([universe_count, type_tree])


def body_key_of(universe_count: int, body: Tree) -> Optional[str]:
    return None if body is None else tree_key([universe_count, body])


def name_tree(dotted: str):
    out = None
    for part in dotted.split("."):
        out = [out, part]
    return out


def tree_name(nt: Any) -> str:
    parts = []
    while isinstance(nt, list) and len(nt) == 2:
        parts.append(str(nt[1]))
        nt = nt[0]
    return ".".join(reversed(parts))


def const(dotted: str, levels: Optional[list] = None) -> Tree:
    return ["c", name_tree(dotted), list(levels or [])]


def app(head: Tree, *args: Tree) -> Tree:
    out = head
    for a in args:
        out = ["@", out, a]
    return out


def is_tag(tree: Tree, tag: str) -> bool:
    return isinstance(tree, list) and bool(tree) and tree[0] == tag


def app_decomp(tree: Tree):
    """(head_tree, [args]) for an application spine."""
    args = []
    while is_tag(tree, "@"):
        args.append(tree[2])
        tree = tree[1]
    return tree, args[::-1]


def head_name(tree: Tree) -> str:
    head, _ = app_decomp(tree)
    return tree_name(head[1]) if is_tag(head, "c") else ""


def leaf_of(dotted: str) -> str:
    return dotted.rsplit(".", 1)[-1] if dotted else ""


def unary_var_app(tree: Tree) -> Optional[dict]:
    """``f ... x`` with x a de Bruijn variable and f headed by a constant.

    Returns the function part (constant + universe levels + parameter
    arguments), whose canonical key is the substitution signature."""
    if not is_tag(tree, "@") or not is_tag(tree[2], "v"):
        return None
    head = head_name(tree)
    if not head:
        return None
    func = tree[1]
    return {"func": func, "head": head, "var": tree[2][1],
            "signature": tree_key(func)}


def eq_parts(tree: Tree):
    """(type, lhs, rhs) for ``Eq α lhs rhs`` (pilot: unqualified Eq)."""
    head, args = app_decomp(tree)
    if is_tag(head, "c") and head[1] == [None, "Eq"] and len(args) == 3:
        return args[0], args[1], args[2]
    return None


def iff_parts(tree: Tree):
    head, args = app_decomp(tree)
    if is_tag(head, "c") and head[1] == [None, "Iff"] and len(args) == 2:
        return args[0], args[1]
    return None


def and_parts(tree: Tree):
    head, args = app_decomp(tree)
    if is_tag(head, "c") and head[1] == [None, "And"] and len(args) == 2:
        return args[0], args[1]
    return None


def flatten_and(tree: Tree) -> list:
    parts = and_parts(tree)
    if parts is None:
        return [tree]
    return flatten_and(parts[0]) + flatten_and(parts[1])


def _has_invalid(tree: Tree) -> bool:
    if is_tag(tree, "invalid") or is_tag(tree, "mvar"):
        return True
    if isinstance(tree, list):
        return any(_has_invalid(x) for x in tree[1:])
    return False


def contains_var(tree: Tree) -> bool:
    if is_tag(tree, "v"):
        return True
    if isinstance(tree, list):
        return any(contains_var(x) for x in tree[1:])
    return False


def telescope(type_tree: Tree):
    """Peel pi binders: ([{position, binder_kind, domain}], conclusion)."""
    binders = []
    e = type_tree
    while is_tag(e, "pi"):
        binders.append({"position": len(binders), "binder_kind": e[1],
                        "domain": e[2]})
        e = e[3]
    return binders, e


def _binder_summary(binders: list) -> tuple[list, list]:
    """Hypotheses present + visible domain restrictions.

    A binder is a visible restriction when its domain depends on an earlier
    variable or is hypothesis-shaped (Eq/Iff/And/Or/Not/...). Sort domains
    are type parameters. Binder names are erased in the IR, so this is a
    syntactic classification, recorded as such."""
    hyps, restrictions = [], []
    for b in binders:
        dom = b["domain"]
        head = head_name(dom)
        if is_tag(dom, "sort"):
            cls = "type_parameter"
        elif head in _LOGICAL_HEADS or contains_var(dom):
            cls = "restriction"
        else:
            cls = "value_or_hypothesis"
        entry = {"position": b["position"], "binder_kind": b["binder_kind"],
                 "domain_head": head or (dom[0] if isinstance(dom, list) and dom else ""),
                 "domain_key": tree_key(dom), "classification": cls}
        hyps.append(entry)
        if cls == "restriction":
            restrictions.append(entry)
    return hyps, restrictions


# --------------------------------------------------------------------------
# Bounded alias expansion (one whitelist level; originals retained)
# --------------------------------------------------------------------------

@dataclass
class AliasExpansion:
    original: Tree
    expanded: Tree
    expansions: list = field(default_factory=list)  # [{alias, target}]
    truncated: bool = False

    @property
    def count(self) -> int:
        return len(self.expansions)


@dataclass
class AliasWhitelist:
    """alias constant name -> target constant name or replacement tree."""
    mapping: dict = field(default_factory=dict)
    max_expansions: int = 32


def load_alias_whitelist(path) -> AliasWhitelist:
    """Whitelist file formats:
      JSON: {"aliases": {"Alias.Name": "Target.Name", ...},
             "max_expansions": 32}   (or a bare {alias: target} object;
             a target may also be a replacement tree, as a JSON list)
      Text: one ``alias -> target`` / ``alias<TAB>target`` /
            ``alias = target`` per line; ``#`` comments and blanks ignored.
    """
    text = Path(path).read_text()
    stripped = text.strip()
    if stripped.startswith("{"):
        data = json.loads(stripped)
        if "aliases" in data:
            return AliasWhitelist(dict(data["aliases"]),
                                  int(data.get("max_expansions", 32)))
        return AliasWhitelist(dict(data))
    mapping = {}
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = re.split(r"\s*(?:->|=|\t)\s*", line, maxsplit=1)
        if len(parts) != 2 or not all(parts):
            raise ValueError(f"bad alias whitelist line: {line!r}")
        mapping[parts[0]] = parts[1]
    return AliasWhitelist(mapping)


def expand_aliases(tree: Tree, whitelist: AliasWhitelist,
                   max_expansions: Optional[int] = None) -> AliasExpansion:
    """Unfold one alias level. Replacement trees/names are NOT re-expanded
    (no chaining), expansion stops at the bound with ``truncated=True``,
    and the original tree is retained unmutated."""
    bound = whitelist.max_expansions if max_expansions is None else max_expansions
    result = AliasExpansion(original=copy.deepcopy(tree), expanded=None)
    if tree is None:
        result.expanded = None
        return result

    def walk(node):
        if is_tag(node, "c"):
            name = tree_name(node[1])
            if name in whitelist.mapping:
                if result.count >= bound:
                    result.truncated = True
                    return copy.deepcopy(node)
                target = whitelist.mapping[name]
                result.expansions.append(
                    {"alias": name,
                     "target": target if isinstance(target, str) else tree_key(target)})
                if isinstance(target, str):
                    # Preserve the alias occurrence's universe levels.
                    return ["c", name_tree(target), copy.deepcopy(node[2])]
                return copy.deepcopy(target)  # one level: not re-walked
            return copy.deepcopy(node)
        if isinstance(node, list):
            return [node[0]] + [walk(x) for x in node[1:]] if node else []
        return node

    result.expanded = walk(tree)
    return result


# --------------------------------------------------------------------------
# Typed rare-subterm index
# --------------------------------------------------------------------------

def _normalized_subterms_fast(tree: Tree, depth: int = 0, out: Optional[list] = None):
    """Single-pass bottom-up collector returning `(norm, size)` for `tree`
    while appending every list-node subtree's `(norm, size)` to `out`.

    Semantically identical to `_normalized_subterms`, avoiding repeated
    `_normalize`, `_node_count`, and `copy.deepcopy` calls per ancestor.
    """
    if not isinstance(tree, list) or not tree:
        return tree, 1
    tag = tree[0]
    if tag == "v":
        norm = ["v", tree[1]] if tree[1] < depth else ["v_free", tree[1] - depth]
        if out is not None:
            out.append((norm, 1))
        return norm, 1
    if tag in ("lam", "pi"):
        n2, s2 = _normalized_subterms_fast(tree[2], depth, out)
        n3, s3 = _normalized_subterms_fast(tree[3], depth + 1, out)
        norm = [tag, tree[1], n2, n3]
        size = 1 + s2 + s3
        if out is not None:
            out.append((norm, size))
        return norm, size
    if tag == "let":
        n2, s2 = _normalized_subterms_fast(tree[2], depth, out)
        n3, s3 = _normalized_subterms_fast(tree[3], depth, out)
        n4, s4 = _normalized_subterms_fast(tree[4], depth + 1, out)
        norm = ["let", tree[1], n2, n3, n4]
        size = 1 + s2 + s3 + s4
        if out is not None:
            out.append((norm, size))
        return norm, size
    if tag == "@":
        n1, s1 = _normalized_subterms_fast(tree[1], depth, out)
        n2, s2 = _normalized_subterms_fast(tree[2], depth, out)
        norm = ["@", n1, n2]
        size = 1 + s1 + s2
        if out is not None:
            out.append((norm, size))
        return norm, size
    if tag == "proj":
        n3, s3 = _normalized_subterms_fast(tree[3], depth, out)
        norm = ["proj", tree[1], tree[2], n3]
        size = 1 + s3
        if out is not None:
            out.append((norm, size))
        return norm, size
    if out is not None:
        out.append((tree, 1))
    return tree, 1


def _normalized_subterms(tree: Tree, depth: int = 0, proper: bool = False):
    """Yield (normalized_subtree, node_count) for subtrees of ``tree``."""
    out: list = []
    _normalized_subterms_fast(tree, depth, out)
    yield from out


def _normalize(tree: Tree, depth: int) -> Tree:
    if not isinstance(tree, list) or not tree:
        return copy.deepcopy(tree)
    tag = tree[0]
    if tag == "v":
        return ["v", tree[1]] if tree[1] < depth else ["v_free", tree[1] - depth]
    if tag in ("lam", "pi"):
        return [tag, tree[1], _normalize(tree[2], depth),
                _normalize(tree[3], depth + 1)]
    if tag == "let":
        return ["let", tree[1], _normalize(tree[2], depth),
                _normalize(tree[3], depth), _normalize(tree[4], depth + 1)]
    if tag == "@":
        return ["@", _normalize(tree[1], depth), _normalize(tree[2], depth)]
    if tag == "proj":
        return ["proj", tree[1], tree[2], _normalize(tree[3], depth)]
    return copy.deepcopy(tree)


def _node_count(tree: Tree) -> int:
    if not isinstance(tree, list) or not tree:
        return 1
    if tree[0] in ("@",):
        return 1 + _node_count(tree[1]) + _node_count(tree[2])
    if tree[0] in ("lam", "pi"):
        return 1 + _node_count(tree[2]) + _node_count(tree[3])
    if tree[0] == "let":
        return 1 + sum(_node_count(tree[i]) for i in (2, 3, 4))
    if tree[0] == "proj":
        return 1 + _node_count(tree[3])
    return 1


@dataclass
class SubtermInfo:
    key: str
    subtree: Tree
    head: str
    head_type_key: Optional[str]  # type key of head decl, where available
    size: int
    records: set = field(default_factory=set)  # indices into record list

    @property
    def df(self) -> int:
        return len(self.records)


def subterm_index(records: list[Record], source: str = "both",
                  min_nodes: int = 3, max_nodes: int = 64,
                  exclude_logical: bool = True) -> dict:
    """Index proper subterms by (normalized subtree, head, head type-key).

    The head's own type key is attached where the head constant is itself a
    record in the corpus (typed subterm); otherwise it is None and matching
    is on subtree + head only."""
    by_name = {r.name: r for r in records}
    head_tkey_cache: dict[str, Optional[str]] = {}
    index: dict[str, SubtermInfo] = {}
    for i, r in enumerate(records):
        trees = []
        if source in ("type", "both") and r.type_tree is not None:
            trees.append(r.type_tree)
        if source in ("body", "both") and r.body is not None:
            trees.append(r.body)
        seen_here = set()
        for tree in trees:
            subterms: list = []
            whole_norm, _ = _normalized_subterms_fast(tree, 0, subterms)
            whole = tree_key(whole_norm)
            for norm, size in subterms:
                if not (min_nodes <= size <= max_nodes):
                    continue
                if tree_key(norm) == whole:
                    continue  # proper subterms only
                head = head_name(norm)
                if exclude_logical and leaf_of(head) in _LOGICAL_HEADS:
                    continue
                if is_tag(norm, "c") or is_tag(norm, "v") or is_tag(norm, "sort"):
                    continue
                if head in head_tkey_cache:
                    head_type_key = head_tkey_cache[head]
                else:
                    head_rec = by_name.get(head)
                    head_type_key = (type_key_of(head_rec.universe_count,
                                                 head_rec.type_tree)
                                     if head_rec is not None else None)
                    head_tkey_cache[head] = head_type_key
                key = tree_key([norm, head, head_type_key])
                if key in seen_here:
                    continue
                seen_here.add(key)
                info = index.get(key)
                if info is None:
                    info = index[key] = SubtermInfo(key, norm, head,
                                                    head_type_key, size)
                info.records.add(i)
    return index


def rare_subterms(index: dict, max_df: int = 4, min_df: int = 2) -> dict:
    return {k: v for k, v in index.items() if min_df <= v.df <= max_df}


def _shared_rare_by_record(records, max_df=4, source="body"):
    index = rare_subterms(subterm_index(records, source=source), max_df=max_df)
    per_record: dict[int, dict] = defaultdict(dict)
    for key, info in index.items():
        for i in info.records:
            per_record[i][key] = info
    return index, per_record


@dataclass
class SubtermPair:
    left: Record
    right: Record
    shared: list  # [{key, head, df, size}]
    rarity_score: Fraction
    same_type: bool

    def to_dict(self):
        return {"left": self.left.name, "right": self.right.name,
                "left_file": self.left.file, "right_file": self.right.file,
                "shared_subterms": self.shared,
                "rarity_score": str(self.rarity_score),
                "same_type": self.same_type,
                "confidence": CONFIDENCE}


def subterm_candidate_pairs(records, max_df: int = 4,
                            require_different_type: bool = True,
                            max_pairs: Optional[int] = None,
                            max_pair_budget: Optional[int] = None) -> dict:
    """Candidate pairs sharing a rare typed subterm across different
    signatures (type keys). Deterministically ranked by rarity, then names;
    ``max_pairs`` bounds emission with an incomplete flag + counts.
    ``max_pair_budget`` optionally bounds evaluated rare-subterm pairs."""
    records = [as_record(r) for r in records]
    tkeys = [type_key_of(r.universe_count, r.type_tree) for r in records]
    index, _ = _shared_rare_by_record(records, max_df=max_df, source="both")
    pair_shared: dict[tuple, dict] = defaultdict(dict)
    budget_hit = False
    for key, info in index.items():
        for i, j in itertools.combinations(sorted(info.records), 2):
            if max_pair_budget is not None and (i, j) not in pair_shared and len(pair_shared) >= max_pair_budget:
                budget_hit = True
                break
            pair_shared[(i, j)][key] = info
        if budget_hit:
            break
    pairs = []
    for (i, j), shared in pair_shared.items():
        a, b = records[i], records[j]
        same_type = (tkeys[i] == tkeys[j]
                     and a.universe_count == b.universe_count
                     and canonical(a.type_tree) == canonical(b.type_tree))
        if require_different_type and same_type:
            continue
        score = sum((Fraction(1, info.df) for info in shared.values()),
                    Fraction(0))
        pairs.append(SubtermPair(
            a, b,
            [{"key": k, "head": v.head, "df": v.df, "size": v.size,
              "head_type_key": v.head_type_key}
             for k, v in sorted(shared.items())],
            score, same_type))
    pairs.sort(key=lambda p: (-p.rarity_score, -len(p.shared),
                              p.left.name, p.right.name,
                              p.left.file, p.right.file))
    total = len(pairs)
    incomplete = budget_hit or (max_pairs is not None and total > max_pairs)
    if max_pairs is not None and total > max_pairs:
        pairs = pairs[:max_pairs]
    return {"pairs": pairs, "total_pairs": total,
            "emitted_pairs": len(pairs),
            "omitted_pairs": total - len(pairs), "incomplete": incomplete,
            "rare_subterm_count": len(index)}


# --------------------------------------------------------------------------
# Exact matching + type bucketing + definitional-equality candidates
# --------------------------------------------------------------------------

def structural_agreement(a: Record, b: Record) -> dict:
    """Full-record comparison. This, not any hash, grounds agreement claims."""
    return {
        "same_universe_count": a.universe_count == b.universe_count,
        "same_type": (a.universe_count == b.universe_count
                      and canonical(a.type_tree) == canonical(b.type_tree)),
        "same_body": (a.body is not None and b.body is not None
                      and a.universe_count == b.universe_count
                      and canonical(a.body) == canonical(b.body)),
    }


def _partition_by_full_key(items, key_fn, hash_fn):
    """Group by hash index, then partition each hash bucket by the full key
    (compared in full) so collisions never merge distinct records."""
    by_hash: dict[str, list] = defaultdict(list)
    for item in items:
        by_hash[hash_fn(key_fn(item))].append(item)
    groups = []
    for h in sorted(by_hash):
        by_key: dict[str, list] = {}
        for item in by_hash[h]:
            by_key.setdefault(key_fn(item), []).append(item)
        for k in sorted(by_key):
            groups.append((h, k, by_key[k]))
    return groups


def exact_matches(records, hash_fn: Callable[[str], str] = key_hash) -> list:
    """Groups (size >= 2) agreeing on universe count, type tree AND body
    tree, verified by full canonical comparison within hash buckets."""
    records = [as_record(r) for r in records]
    usable = [r for r in records if r.body is not None]
    key_fn = lambda r: tree_key([r.universe_count, r.type_tree, r.body])
    out = []
    for h, k, group in _partition_by_full_key(usable, key_fn, hash_fn):
        if len(group) < 2:
            continue
        # Belt and braces: verify pairwise full agreement before claiming.
        first = group[0]
        assert all(structural_agreement(first, r)["same_type"]
                   and structural_agreement(first, r)["same_body"]
                   for r in group[1:])
        out.append({"key": k, "key_hash": h,
                    "records": sorted(group, key=lambda r: (r.name, r.file))})
    out.sort(key=lambda g: [r.name for r in g["records"]])
    return out


def name_similarity(a: str, b: str) -> float:
    leaf_a, leaf_b = leaf_of(a), leaf_of(b)
    ratio = difflib.SequenceMatcher(None, leaf_a, leaf_b).ratio()
    toks_a = set(re.findall(r"[A-Za-z]+", leaf_a))
    toks_b = set(re.findall(r"[A-Za-z]+", leaf_b))
    jaccard = (len(toks_a & toks_b) / len(toks_a | toks_b)
               if toks_a | toks_b else 0.0)
    return max(ratio, jaccard)


@dataclass
class CandidatePair:
    left: Record
    right: Record
    mode: str
    same_body: bool                 # exact, full comparison
    same_body_after_alias: bool
    alias_expansions: int
    alias_truncated: bool
    shared_rare_subterms: list
    rarity_score: Fraction
    name_similarity: float
    type_key: str

    def rank_key(self):
        # same body > shared rare subterms > name similarity; then names.
        return (0 if self.same_body else 1,
                0 if self.same_body_after_alias else 1,
                -self.rarity_score, -len(self.shared_rare_subterms),
                -self.name_similarity,
                self.left.name, self.right.name,
                self.left.file, self.right.file)

    def to_dict(self):
        return {
            "left": self.left.name, "right": self.right.name,
            "left_file": self.left.file, "right_file": self.right.file,
            "left_group": group_of(self.left),
            "right_group": group_of(self.right),
            "mode": self.mode,
            "universe_count": self.left.universe_count,
            "same_type": True,  # verified by full comparison in bucket
            "same_body": self.same_body,
            "same_body_after_alias": self.same_body_after_alias,
            "alias_expansions": self.alias_expansions,
            "alias_truncated": self.alias_truncated,
            "shared_rare_subterms": self.shared_rare_subterms,
            "rarity_score": str(self.rarity_score),
            "name_similarity": round(self.name_similarity, 6),
            "type_key_hash": key_hash(self.type_key),
            "purpose": "definitional-equality candidate for Lean rfl replay",
            "confidence": CONFIDENCE,
        }


def binom2(n: int) -> int:
    """``C(n, 2)`` without building the pairs."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"n must be a non-negative int, got {n!r}")
    if n < 2:
        return 0
    return n * (n - 1) // 2


def eligible_pair_count(n: int, group_sizes, mode: str) -> int:
    """Eligible pairs in one bucket. The pairs themselves are not built.

    ``all`` is ``C(n, 2)``. ``within`` sums ``C(n_i, 2)``. ``cross`` is
    ``C(n, 2) - sum C(n_i, 2)``.
    """
    if mode not in ("cross", "within", "all"):
        raise ValueError(f"unknown mode {mode!r}")
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"n must be a non-negative int, got {n!r}")
    sizes = []
    for size in group_sizes:
        if not isinstance(size, int) or isinstance(size, bool) or size < 0:
            raise ValueError(f"group size must be a non-negative int, got {size!r}")
        sizes.append(size)
    if sum(sizes) != n:
        raise ValueError("group sizes must sum to n")
    within = sum(binom2(size) for size in sizes)
    if mode == "within":
        return within
    if mode == "all":
        return binom2(n)
    return binom2(n) - within


@dataclass
class BucketStats:
    type_key: str
    bucket_size: int
    total_pairs: int
    emitted_pairs: int
    omitted_pairs: int
    incomplete: bool
    scores_evaluated: int = 0
    postings_visited: int = 0
    eligible_pairs: int = 0
    visited_pairs: int = 0
    generated_candidates: int = 0
    duplicate_candidates: int = 0
    verified_pairs: int = 0
    retrieval: str = "exhaustive-reference"

    def to_dict(self):
        return {"type_key_hash": key_hash(self.type_key),
                "bucket_size": self.bucket_size,
                "total_pairs": self.total_pairs,
                "emitted_pairs": self.emitted_pairs,
                "omitted_pairs": self.omitted_pairs,
                "incomplete": self.incomplete,
                "scores_evaluated": self.scores_evaluated,
                "postings_visited": self.postings_visited,
                "eligible_pairs": self.eligible_pairs,
                "visited_pairs": self.visited_pairs,
                "generated_candidates": self.generated_candidates,
                "duplicate_candidates": self.duplicate_candidates,
                "verified_pairs": self.verified_pairs,
                "retrieval": self.retrieval,
                # An omitted count is not a negative result.
                "omitted_establishes_inequivalence": False}


def bucket_pairs(records, mode: str = "cross",
                 max_pairs_per_bucket: Optional[int] = None,
                 aliases: Optional[AliasWhitelist] = None,
                 max_alias_expansions: Optional[int] = None,
                 include_kinds=("def", "definition"),
                 exclude_match_helpers: bool = True,
                 max_rare_df: int = 4,
                 hash_fn: Callable[[str], str] = key_hash,
                 max_scores: Optional[int] = None,
                 max_postings: Optional[int] = None,
                 resume_from=None) -> dict:
    """Definitional-equality candidate pairs from elaborated type buckets.

    mode: "cross" (different groups; pilot Aleph/Math join), "within"
    (same group), or "all". Pairs are ranked same-body first, then shared
    rare body subterms, then name similarity, deterministically.
    When no budget is set, or the budget covers the bucket, generation is
    the exhaustive reference. A tighter budget selects through same-body
    postings, rare-subterm postings, and group postings, and stops once
    ``max_scores`` (default: ``max_pairs_per_bucket``) scores or
    ``max_postings`` postings have been used. Eligible totals are binomial
    counts, not materialised pairs. Omitted pairs are not inequivalences.
    ``verified_pairs`` stays 0: this function does not replay Lean.
    Generation only: candidates still need Lean rfl replay (slice 4)."""
    if mode not in ("cross", "within", "all"):
        raise ValueError(f"unknown mode {mode!r}")
    for label, bound in (("max_pairs_per_bucket", max_pairs_per_bucket),
                         ("max_scores", max_scores),
                         ("max_postings", max_postings)):
        if bound is not None and (isinstance(bound, bool)
                                  or not isinstance(bound, int) or bound < 0):
            raise ValueError(f"{label} must be an int >= 0 or None")
    skipped = {tuple(item) for item in (resume_from or ())}
    records = [as_record(r) for r in records]
    eligible = [r for r in records
                if r.kind in include_kinds
                and not (exclude_match_helpers and _MATCH_HELPER.search(r.name))]
    # Alias expansion (originals retained on the records themselves).
    expanded_type, expanded_body, alias_meta = {}, {}, {}
    for idx, r in enumerate(eligible):
        if aliases is not None:
            et = expand_aliases(r.type_tree, aliases, max_alias_expansions)
            eb = expand_aliases(r.body, aliases, max_alias_expansions)
            expanded_type[idx] = et.expanded
            expanded_body[idx] = eb.expanded
            alias_meta[idx] = (et.count + eb.count,
                               et.truncated or eb.truncated)
        else:
            expanded_type[idx] = r.type_tree
            expanded_body[idx] = r.body
            alias_meta[idx] = (0, False)
    index_of = {id(r): i for i, r in enumerate(eligible)}
    _, rare_per_record = _shared_rare_by_record(eligible, max_df=max_rare_df,
                                                source="body")
    key_fn = lambda r: type_key_of(r.universe_count,
                                   expanded_type[index_of[id(r)]])
    pairs: list[CandidatePair] = []
    buckets: list[BucketStats] = []
    rejected_candidates = 0
    for _h, tkey, group in _partition_by_full_key(eligible, key_fn, hash_fn):
        if len(group) < 2:
            continue
        # Full comparison inside the bucket before any same-type claim.
        first = group[0]
        fi = index_of[id(first)]
        for r in group[1:]:
            ri = index_of[id(r)]
            assert r.universe_count == first.universe_count
            assert canonical(expanded_type[ri]) == canonical(expanded_type[fi])
        sizes = []
        grouped = defaultdict(list)
        for record in group:
            grouped[group_of(record)].append(record)
        for name in sorted(grouped):
            sizes.append(len(grouped[name]))
        eligible_n = eligible_pair_count(len(group), sizes, mode)
        if eligible_n == 0:
            continue
        score_cap = max_scores
        if score_cap is None and max_pairs_per_bucket is not None:
            score_cap = max_pairs_per_bucket
        pair_cap = max_pairs_per_bucket
        use_index = (
            bool(skipped) or max_postings == 0
            or (pair_cap is not None and eligible_n > pair_cap)
            or (score_cap is not None and eligible_n > score_cap))
        if not use_index:
            bucket_pairs_list = []
            for a, b in itertools.combinations(
                    sorted(group, key=lambda r: (r.name, r.file)), 2):
                built = _candidate_from_pair(
                    a, b, mode, tkey, index_of, expanded_body, alias_meta,
                    rare_per_record)
                if built is not None:
                    bucket_pairs_list.append(built)
            bucket_pairs_list.sort(key=lambda p: p.rank_key())
            total = len(bucket_pairs_list)
            if total != eligible_n:
                raise RuntimeError(
                    "exhaustive pair count disagrees with the binomial total")
            incomplete = False
            emitted = bucket_pairs_list
            if total:
                buckets.append(BucketStats(
                    tkey, len(group), total, len(emitted), 0, incomplete,
                    scores_evaluated=total, postings_visited=1,
                    eligible_pairs=total, visited_pairs=total,
                    generated_candidates=total, duplicate_candidates=0,
                    verified_pairs=0, retrieval="exhaustive-reference"))
                pairs.extend(emitted)
            continue
        posting_cap = max_postings
        if posting_cap is None:
            posting_cap = max(64, (score_cap or 0) * 8)
        built_pairs, accounting = _indexed_bucket_pairs(
            group, grouped, mode, tkey, index_of, expanded_body, alias_meta,
            rare_per_record, pair_cap=pair_cap, score_cap=score_cap,
            posting_cap=posting_cap, resume_from=skipped)
        rejected_candidates += accounting["rejected_candidates"]
        built_pairs.sort(key=lambda p: p.rank_key())
        emitted_n = len(built_pairs)
        omitted = eligible_n - emitted_n
        incomplete = omitted > 0
        buckets.append(BucketStats(
            tkey, len(group), eligible_n, emitted_n, omitted, incomplete,
            scores_evaluated=accounting["scores_evaluated"],
            postings_visited=accounting["postings_visited"],
            eligible_pairs=eligible_n,
            visited_pairs=accounting["visited_pairs"],
            generated_candidates=emitted_n,
            duplicate_candidates=accounting["duplicate_candidates"],
            verified_pairs=0, retrieval="indexed"))
        pairs.extend(built_pairs)
    pairs.sort(key=lambda p: p.rank_key())
    buckets.sort(key=lambda s: s.type_key)
    return {
        "pairs": pairs,
        "buckets": buckets,
        "mode": mode,
        "total_pairs": sum(s.total_pairs for s in buckets),
        "emitted_pairs": len(pairs),
        "omitted_pairs": sum(s.omitted_pairs for s in buckets),
        "incomplete": any(s.incomplete for s in buckets),
        "eligible_records": len(eligible),
        "eligible_pairs": sum(s.eligible_pairs for s in buckets),
        "visited_pairs": sum(s.visited_pairs for s in buckets),
        "generated_candidates": sum(s.generated_candidates for s in buckets),
        "duplicate_candidates": sum(s.duplicate_candidates for s in buckets),
        "verified_pairs": 0,
        "scores_evaluated": sum(s.scores_evaluated for s in buckets),
        "postings_visited": sum(s.postings_visited for s in buckets),
        "incomplete_recall": any(s.incomplete for s in buckets),
        "omitted_establishes_inequivalence": False,
        "retrieval": ("indexed" if any(s.retrieval == "indexed" for s in buckets)
                      else "exhaustive-reference"),
        "rejected_candidates": rejected_candidates,
        "continuation": (
            [list(item) for item in sorted(skipped | {
                (p.left.name, p.left.file, p.right.name, p.right.file)
                for p in pairs})]
            if any(s.incomplete for s in buckets) else None),
    }


def _candidate_from_pair(a, b, mode, tkey, index_of, expanded_body,
                         alias_meta, rare_per_record):
    """One scored candidate, or None when ``mode`` excludes the pair."""
    ga, gb = group_of(a), group_of(b)
    if mode == "cross" and ga == gb:
        return None
    if mode == "within" and ga != gb:
        return None
    left, right = sorted((a, b), key=lambda r: (r.name, r.file))
    ia, ib = index_of[id(left)], index_of[id(right)]
    same_body = (left.body is not None and right.body is not None
                 and canonical(left.body) == canonical(right.body))
    same_alias = (expanded_body[ia] is not None
                  and expanded_body[ib] is not None
                  and canonical(expanded_body[ia]) == canonical(expanded_body[ib]))
    shared_keys = sorted(set(rare_per_record.get(ia, {}))
                         & set(rare_per_record.get(ib, {})))
    shared = [{"key": k,
               "head": rare_per_record[ia][k].head,
               "df": rare_per_record[ia][k].df,
               "size": rare_per_record[ia][k].size}
              for k in shared_keys]
    rarity = sum((Fraction(1, item["df"]) for item in shared), Fraction(0))
    return CandidatePair(
        left=left, right=right, mode=mode, same_body=same_body,
        same_body_after_alias=same_alias,
        alias_expansions=alias_meta[ia][0] + alias_meta[ib][0],
        alias_truncated=alias_meta[ia][1] or alias_meta[ib][1],
        shared_rare_subterms=shared, rarity_score=rarity,
        name_similarity=name_similarity(left.name, right.name),
        type_key=tkey)


def _indexed_bucket_pairs(group, grouped, mode, tkey, index_of, expanded_body,
                          alias_meta, rare_per_record, *, pair_cap, score_cap,
                          posting_cap, resume_from=()):
    """Select candidates from postings until the score or posting budget.

    Same-body postings of size at least 2 come first, then rare-subterm
    postings, then group postings. Singleton postings are not visited.
    A posting is counted when it is opened, and pairs inside that posting
    are not refused by the posting cap. Mode-rejected pairs and duplicate
    hits count toward the score cap. ``resume_from`` idents are skipped
    and do not consume the new budget.
    """
    seen = set()
    built = []
    scores = 0
    visited = 0
    duplicates = 0
    rejected = 0
    postings = 0
    resume = set(resume_from)

    def room():
        charged = scores + duplicates + rejected
        if score_cap is not None and charged >= score_cap:
            return False
        if pair_cap is not None and len(built) >= pair_cap:
            return False
        return True

    def posting_open():
        nonlocal postings
        if postings >= posting_cap:
            return False
        postings += 1
        return True

    def take(a, b):
        nonlocal scores, visited, duplicates, rejected
        if not room():
            return False
        left, right = sorted((a, b), key=lambda r: (r.name, r.file))
        ident = (left.name, left.file, right.name, right.file)
        if ident in resume:
            seen.add(ident)
            return room()
        visited += 1
        if ident in seen:
            duplicates += 1
            return room()
        seen.add(ident)
        candidate = _candidate_from_pair(
            left, right, mode, tkey, index_of, expanded_body, alias_meta,
            rare_per_record)
        if candidate is None:
            rejected += 1
            return room()
        scores += 1
        built.append(candidate)
        return room()

    def combinations_until(members):
        if not room():
            return
        ordered = sorted(members, key=lambda r: (r.name, r.file))
        if len(ordered) < 2:
            return
        if not posting_open():
            return
        for a, b in itertools.combinations(ordered, 2):
            if not take(a, b):
                return

    by_body = defaultdict(list)
    for record in group:
        if record.body is not None:
            by_body[canonical(record.body)].append(record)
    for key in sorted(by_body, key=lambda item: (len(by_body[item]), str(item))):
        if len(by_body[key]) >= 2:
            combinations_until(by_body[key])
            if not room():
                break
    if room():
        posting = defaultdict(list)
        for record in group:
            for key in rare_per_record.get(index_of[id(record)], {}):
                posting[key].append(record)
        for key in sorted(posting, key=lambda item: (len(posting[item]), item)):
            if len(posting[key]) >= 2:
                combinations_until(posting[key])
                if not room():
                    break
    if room():
        names = sorted(grouped)
        if mode == "within":
            sections = [(name, name) for name in names]
        elif mode == "cross":
            sections = itertools.combinations(names, 2)
        else:
            sections = itertools.combinations_with_replacement(names, 2)
        for left_name, right_name in sections:
            if not room():
                break
            if not posting_open():
                break
            if left_name == right_name:
                iterator = itertools.combinations(
                    sorted(grouped[left_name], key=lambda r: (r.name, r.file)), 2)
            else:
                iterator = itertools.product(
                    sorted(grouped[left_name], key=lambda r: (r.name, r.file)),
                    sorted(grouped[right_name], key=lambda r: (r.name, r.file)))
            for a, b in iterator:
                if not take(a, b):
                    break
    return built, {
        "scores_evaluated": scores,
        "postings_visited": postings,
        "visited_pairs": visited,
        "duplicate_candidates": duplicates,
        "rejected_candidates": rejected,
    }


# --------------------------------------------------------------------------
# Law-pattern detection (8 laws; syntactic leads only)
# --------------------------------------------------------------------------

@dataclass
class LawHit:
    law: str
    operation: str            # operation head as in pilot roles()
    subject_operation: str    # operation the law is about (join subject)
    theorem: str
    file: str
    hypotheses: list          # telescope binders present
    direction: str
    universe_count: int
    domain_restrictions: list
    parameter_substitution: dict   # role -> de Bruijn index
    substitution_signature: str    # canonical subject function part
    confidence: str = CONFIDENCE
    relation: Optional[str] = None
    relation_signature: Optional[str] = None
    inner_operation: Optional[str] = None
    decoder: Optional[str] = None
    readout: Optional[str] = None
    transformation: Optional[str] = None
    combiner: Optional[str] = None
    condition_heads: list = field(default_factory=list)
    evidence: list = field(default_factory=list)  # theorem names
    extra: dict = field(default_factory=dict)

    @property
    def pilot_role(self) -> Optional[str]:
        return PILOT_ROLE.get(self.law)

    @property
    def join_key(self):
        """(operation, substitution signature) of the subject operation."""
        return (self.subject_operation, self.substitution_signature)

    def to_dict(self):
        return {
            "law": self.law, "pilot_role": self.pilot_role,
            "operation": self.operation,
            "subject_operation": self.subject_operation,
            "theorem": self.theorem, "file": self.file,
            "hypotheses": self.hypotheses, "direction": self.direction,
            "universe_count": self.universe_count,
            "domain_restrictions": self.domain_restrictions,
            "parameter_substitution": self.parameter_substitution,
            "substitution_signature": self.substitution_signature,
            "join_key": list(self.join_key),
            "confidence": self.confidence,
            "relation": self.relation,
            "relation_signature": self.relation_signature,
            "inner_operation": self.inner_operation,
            "decoder": self.decoder, "readout": self.readout,
            "transformation": self.transformation,
            "combiner": self.combiner,
            "condition_heads": self.condition_heads,
            "evidence": self.evidence, "extra": self.extra,
        }


def _hit(r: Record, binders, law, operation, subject, direction,
         substitution, signature, **kw) -> LawHit:
    hyps, restrictions = _binder_summary(binders)
    return LawHit(law=law, operation=operation, subject_operation=subject,
                  theorem=r.name, file=r.file, hypotheses=hyps,
                  direction=direction, universe_count=r.universe_count,
                  domain_restrictions=restrictions,
                  parameter_substitution=substitution,
                  substitution_signature=signature,
                  evidence=kw.pop("evidence", [r.name]), **kw)


def _relation_info(tree: Tree, x: int, y: int):
    """Relation side of a classifier: head, parameter signature, shape."""
    head, args = app_decomp(tree)
    head_name_ = tree_name(head[1]) if is_tag(head, "c") else ""
    if not head_name_:
        return {"relation": None, "relation_signature": None,
                "relation_shape": "other"}
    shape = "other"
    if len(args) >= 2 and is_tag(args[-2], "v") and is_tag(args[-1], "v"):
        if (args[-2][1], args[-1][1]) == (x, y):
            shape = "binary_xy"
        elif (args[-2][1], args[-1][1]) == (y, x):
            shape = "binary_yx"
    params = args[:-2] if shape != "other" else args
    sig_tree = head
    for p in params:
        sig_tree = ["@", sig_tree, p]
    return {"relation": head_name_, "relation_signature": tree_key(sig_tree),
            "relation_shape": shape}


def _classifier_from_iff(r, binders, sides, direction_prefix="iff"):
    """Iff (N x = N y) (E ...) in either order. Pilot-compatible: the
    relation side is recorded, not required to be a clean E x y; only a
    clean binary_xy relation can later join a representative step.
    A one-direction implication never reaches here (not an Iff)."""
    hits = []
    for idx, side in enumerate(sides):
        eq = eq_parts(side)
        if eq is None:
            continue
        _, lhs, rhs = eq
        a, b = unary_var_app(lhs), unary_var_app(rhs)
        if not a or not b:
            continue
        if a["signature"] != b["signature"] or a["var"] == b["var"]:
            continue
        other = sides[1 - idx]
        rel = _relation_info(other, a["var"], b["var"])
        hits.append(_hit(
            r, binders, "classification", a["head"], a["head"],
            f"{direction_prefix}_eq_{'left' if idx == 0 else 'right'}",
            {"x": a["var"], "y": b["var"]}, a["signature"],
            relation=rel["relation"],
            relation_signature=rel["relation_signature"],
            extra={"relation_shape": rel["relation_shape"]}))
    return hits


def _acceptance(tree: Tree):
    """Acceptance side: ``f ... x = true`` / ``true = f ... x``, or an
    application whose head leaf is an acceptance verb (validate/check/...).
    Returns (func_signature, head, var) or None."""
    eq = eq_parts(tree)
    if eq is not None:
        _, lhs, rhs = eq
        for cand, other in ((lhs, rhs), (rhs, lhs)):
            if is_tag(other, "c") and leaf_of(tree_name(other[1])) in _TRUE_LEAVES:
                u = unary_var_app(cand)
                if u:
                    return u
        return None
    u = unary_var_app(tree)
    if u and leaf_of(u["head"]) in _ACCEPT_LEAVES:
        return u
    return None


def _certificate_from_iff(r, binders, sides):
    """Iff (acceptance) (structural conditions). A one-direction
    implication, an ``= false`` check, or a classifier-shaped Eq side is
    not a certificate."""
    hits = []
    for idx, side in enumerate(sides):
        acc = _acceptance(side)
        if acc is None:
            continue
        other = sides[1 - idx]
        if _acceptance(other) is not None:
            continue
        # Structural side must not itself be the classifier Eq shape.
        eq = eq_parts(other)
        if eq is not None:
            a, b = unary_var_app(eq[1]), unary_var_app(eq[2])
            if a and b and a["signature"] == b["signature"]:
                continue
        conjuncts = flatten_and(other)
        condition_heads = [head_name(c) or (c[0] if isinstance(c, list) and c else "")
                           for c in conjuncts]
        hits.append(_hit(
            r, binders, "certificate_validation", acc["head"], acc["head"],
            f"iff_accept_{'left' if idx == 0 else 'right'}",
            {"x": acc["var"]}, acc["signature"],
            condition_heads=condition_heads,
            extra={"condition_count": len(conjuncts),
                   "conditions_key": tree_key(other)}))
    return hits


def _eq_laws(r, binders, lhs, rhs):
    """Idempotence / readout / reconstruction / binary transport from an
    equation conclusion, in either orientation."""
    hits = []
    for orient, (a_tree, b_tree) in enumerate(((lhs, rhs), (rhs, lhs))):
        direction = "eq_forward" if orient == 0 else "eq_reverse"
        # --- binary transport: m (N x) (N y) = N (x ⋆ y) ---
        head_a, args_a = app_decomp(a_tree)
        if head_name(a_tree) and len(args_a) >= 2:
            u_last = unary_var_app(args_a[-1])
            u_prev = unary_var_app(args_a[-2])
            b_unary = unary_var_app(b_tree)  # N applied to a var would fail
            b_head, b_args = app_decomp(b_tree)
            if (u_last and u_prev
                    and u_last["signature"] == u_prev["signature"]
                    and is_tag(b_tree, "@") and not is_tag(b_tree[2], "v")):
                # RHS function part must be exactly N's function part.
                if tree_key(b_tree[1]) == u_last["signature"]:
                    inner = b_tree[2]
                    _ih, inner_args = app_decomp(inner)
                    if (head_name(inner) and len(inner_args) >= 2
                            and is_tag(inner_args[-2], "v")
                            and is_tag(inner_args[-1], "v")
                            and inner_args[-2][1] == u_prev["var"]
                            and inner_args[-1][1] == u_last["var"]):
                        hits.append(_hit(
                            r, binders, "binary_transport",
                            u_last["head"], u_last["head"], direction,
                            {"x": u_prev["var"], "y": u_last["var"]},
                            u_last["signature"],
                            combiner=head_name(a_tree),
                            extra={"inner_operation": head_name(inner)}))
        # --- readout / idempotence: p (c x) = p x ---
        b_unary = unary_var_app(b_tree)
        if b_unary and is_tag(a_tree, "@") \
                and tree_key(a_tree[1]) == b_unary["signature"]:
            inner = unary_var_app(a_tree[2])
            if inner and inner["var"] == b_unary["var"]:
                if inner["signature"] == b_unary["signature"]:
                    hits.append(_hit(
                        r, binders, "idempotence",
                        b_unary["head"], b_unary["head"], direction,
                        {"x": b_unary["var"]}, b_unary["signature"]))
                else:
                    # e.g. labels (normalizedRows rows) = labels rows:
                    # readout preservation, operation head p (pilot),
                    # subject c for joining. Never idempotence.
                    hits.append(_hit(
                        r, binders, "readout_preservation",
                        b_unary["head"], inner["head"], direction,
                        {"x": b_unary["var"]}, inner["signature"],
                        inner_operation=inner["head"],
                        readout=b_unary["head"],
                        extra={"operation_signature": b_unary["signature"]}))
                continue
        # --- reconstruction: d (N x) = x  or  d (N x) = q x (q != d) ---
        if is_tag(a_tree, "@") and head_name(a_tree):
            inner = unary_var_app(a_tree[2])
            if inner:
                decoder_sig = tree_key(a_tree[1])
                if is_tag(b_tree, "v") and b_tree[1] == inner["var"]:
                    hits.append(_hit(
                        r, binders, "reconstruction",
                        inner["head"], inner["head"], direction,
                        {"x": inner["var"]}, inner["signature"],
                        decoder=head_name(a_tree),
                        extra={"decoder_signature": decoder_sig,
                               "recovered": "identity"}))
                else:
                    q = unary_var_app(b_tree)
                    if (q and q["var"] == inner["var"]
                            and q["signature"] != decoder_sig):
                        hits.append(_hit(
                            r, binders, "reconstruction",
                            inner["head"], inner["head"], direction,
                            {"x": inner["var"]}, inner["signature"],
                            decoder=head_name(a_tree), readout=q["head"],
                            extra={"decoder_signature": decoder_sig,
                                   "readout_signature": q["signature"],
                                   "recovered": "readout"}))
    return hits


def shift_vars(tree: Tree, amount: int, depth: int = 0) -> Tree:
    """Shift free de Bruijn indices (bound-inside indices untouched)."""
    if not isinstance(tree, list) or not tree:
        return copy.deepcopy(tree)
    tag = tree[0]
    if tag == "v":
        return ["v", tree[1] + amount if tree[1] >= depth else tree[1]]
    if tag in ("lam", "pi"):
        return [tag, tree[1], shift_vars(tree[2], amount, depth),
                shift_vars(tree[3], amount, depth + 1)]
    if tag == "let":
        return ["let", tree[1], shift_vars(tree[2], amount, depth),
                shift_vars(tree[3], amount, depth),
                shift_vars(tree[4], amount, depth + 1)]
    if tag == "@":
        return ["@", shift_vars(tree[1], amount, depth),
                shift_vars(tree[2], amount, depth)]
    if tag == "proj":
        return ["proj", tree[1], tree[2], shift_vars(tree[3], amount, depth)]
    return copy.deepcopy(tree)


def _descent_laws(r, binders, conclusion):
    """(N x = N y) -> N (T x) = N (T y): hypothesis binder + conclusion."""
    eq = eq_parts(conclusion)
    if eq is None:
        return []
    _, lhs, rhs = eq
    hits = []
    for b in binders:
        hyp_eq = eq_parts(b["domain"])
        if hyp_eq is None:
            continue
        _, hl, hr = hyp_eq
        hx, hy = unary_var_app(hl), unary_var_app(hr)
        if not hx or not hy or hx["signature"] != hy["signature"] \
                or hx["var"] == hy["var"]:
            continue
        # Hypothesis-domain de Bruijn indices shift in the conclusion frame
        # by the binders from the hypothesis onward.
        shift = len(binders) - b["position"]
        x, y = hx["var"] + shift, hy["var"] + shift
        n_signature = tree_key(shift_vars(hx["func"], shift))
        for a_tree, b_tree, var in ((lhs, rhs, (x, y)), (rhs, lhs, (y, x))):
            ua, ub = (unary_var_app(a_tree[2]) if is_tag(a_tree, "@") else None,
                      unary_var_app(b_tree[2]) if is_tag(b_tree, "@") else None)
            if not ua or not ub:
                continue
            if tree_key(a_tree[1]) != n_signature \
                    or tree_key(b_tree[1]) != n_signature:
                continue
            if ua["signature"] != ub["signature"]:
                continue  # different transformations: no descent
            if (ua["var"], ub["var"]) != var:
                continue
            hits.append(_hit(
                r, binders, "transformation_descent",
                hx["head"], hx["head"], "implication_forward",
                {"x": x, "y": y}, n_signature,
                transformation=ua["head"],
                extra={"hypothesis_binder": b["position"],
                       "transformation_signature": ua["signature"]}))
            break
    return hits


def _representative_step(r, binders, conclusion):
    """Primitive step E x (c x) (or Eq _ x (c x)). Not a law by itself;
    only joins with a matching classifier to form `representative`."""
    steps = []
    eq = eq_parts(conclusion)
    if eq is not None:
        _, lhs, rhs = eq
        if is_tag(lhs, "v"):
            u = unary_var_app(rhs)
            if u and u["var"] == lhs[1]:
                steps.append({"operation": u["head"],
                              "signature": u["signature"],
                              "relation": "Eq",
                              "relation_signature": tree_key(const("Eq")),
                              "var": lhs[1], "record": r, "binders": binders})
        return steps
    head, args = app_decomp(conclusion)
    head_name_ = tree_name(head[1]) if is_tag(head, "c") else ""
    if not head_name_ or leaf_of(head_name_) in _LOGICAL_HEADS:
        return steps
    if len(args) >= 2 and is_tag(args[-2], "v"):
        u = unary_var_app(args[-1])
        if u and u["var"] == args[-2][1]:
            params = args[:-2]
            sig_tree = head
            for p in params:
                sig_tree = ["@", sig_tree, p]
            steps.append({"operation": u["head"], "signature": u["signature"],
                          "relation": head_name_,
                          "relation_signature": tree_key(sig_tree),
                          "var": args[-2][1], "record": r,
                          "binders": binders})
    return steps


def _representative_hit(classifier: LawHit, step: dict, evidence, direction):
    r = step["record"]
    return _hit(
        r, step["binders"], "representative",
        step["operation"], step["operation"], direction,
        {"x": step["var"]}, step["signature"],
        relation=step["relation"],
        relation_signature=step["relation_signature"],
        evidence=evidence,
        extra={"classifier_theorem": classifier.theorem,
               "classifier_direction": classifier.direction,
               "classifier_universe_count": classifier.universe_count,
               "step_theorem": r.name})


def _and_representative(r, binders, conclusion):
    parts = and_parts(conclusion)
    if parts is None:
        return []
    hits = []
    for i in (0, 1):
        iff = iff_parts(parts[i])
        if iff is None:
            continue
        classifiers = _classifier_from_iff(r, binders, iff,
                                           direction_prefix="and_iff")
        steps = _representative_step(r, binders, parts[1 - i])
        for clf in classifiers:
            for step in steps:
                if _step_joins_classifier(clf, step):
                    hits.append(_representative_hit(
                        clf, step, [r.name],
                        f"and_classifier_{'left' if i == 0 else 'right'}"))
    return hits


def _step_joins_classifier(clf: LawHit, step: dict) -> bool:
    return (clf.subject_operation == step["operation"]
            and clf.substitution_signature == step["signature"]
            and clf.extra.get("relation_shape") == "binary_xy"
            and clf.relation == step["relation"]
            and clf.relation_signature == step["relation_signature"])


def detect_laws(records) -> list[LawHit]:
    """Detect the 8 law shapes over theorem records. Representative hits
    are formed only by joining a classifier with a matching step (same
    operation, substitution signature and relation), or from a single
    And-theorem stating both halves."""
    records = [as_record(r) for r in records]
    hits: list[LawHit] = []
    steps: list[dict] = []
    for r in records:
        if r.kind not in ("theorem", "thm"):
            continue
        if r.type_tree is None or _has_invalid(r.type_tree):
            continue
        binders, conclusion = telescope(r.type_tree)
        iff = iff_parts(conclusion)
        if iff is not None:
            hits.extend(_classifier_from_iff(r, binders, iff))
            hits.extend(_certificate_from_iff(r, binders, iff))
        if and_parts(conclusion) is not None:
            hits.extend(_and_representative(r, binders, conclusion))
        eq = eq_parts(conclusion)
        if eq is not None:
            hits.extend(_eq_laws(r, binders, eq[1], eq[2]))
            hits.extend(_descent_laws(r, binders, conclusion))
        steps.extend(_representative_step(r, binders, conclusion))
    # Joined representative: classifier + step, strictly compatible.
    classifiers = [h for h in hits if h.law == "classification"]
    for clf in classifiers:
        for step in steps:
            if step["record"].name == clf.theorem:
                continue  # single-theorem form is the And shape, above
            if _step_joins_classifier(clf, step):
                hits.append(_representative_hit(
                    clf, step, [clf.theorem, step["record"].name],
                    "joined_classifier_step"))
    # Dedupe identical leads (e.g. symmetric orientations).
    seen, unique = set(), []
    for h in hits:
        key = (h.law, h.operation, h.subject_operation, h.theorem,
               h.direction, h.substitution_signature,
               tree_key(h.parameter_substitution), h.relation,
               tuple(h.evidence))
        if key not in seen:
            seen.add(key)
            unique.append(h)
    unique.sort(key=lambda h: (h.law, h.subject_operation, h.theorem,
                               h.direction))
    return unique


def law_counts(hits) -> dict:
    return dict(sorted(Counter(h.law for h in hits).items()))


def pilot_role_counts(hits) -> dict:
    return dict(sorted(Counter(h.pilot_role for h in hits
                               if h.pilot_role).items()))


# --------------------------------------------------------------------------
# Joining law hits: incompatible laws never merge on shape alone
# --------------------------------------------------------------------------

def join_incompatibility(a: LawHit, b: LawHit) -> Optional[str]:
    """None if the hits may combine, else the reason they must not."""
    if a.subject_operation != b.subject_operation:
        return (f"different operations: {a.subject_operation!r} vs "
                f"{b.subject_operation!r}")
    if a.substitution_signature != b.substitution_signature:
        return "different parameter substitution signatures"
    if a.relation and b.relation and (
            a.relation != b.relation
            or a.relation_signature != b.relation_signature):
        return f"different relations: {a.relation!r} vs {b.relation!r}"
    return None


def can_join(a: LawHit, b: LawHit) -> bool:
    return join_incompatibility(a, b) is None


def combine_hits(a: LawHit, b: LawHit) -> dict:
    """Combine two hits into one operation profile, or raise
    IncompatibleJoin. A classifier for N and a decoder for M != N (or N at
    another substitution) is refused here, never merged on shape."""
    reason = join_incompatibility(a, b)
    if reason is not None:
        raise IncompatibleJoin(
            f"cannot combine {a.law} ({a.theorem}) with {b.law} "
            f"({b.theorem}): {reason}")
    return {"join_key": list(a.join_key),
            "operation": a.subject_operation,
            "substitution_signature": a.substitution_signature,
            "laws": sorted({a.law, b.law}),
            "hits": [a.to_dict(), b.to_dict()],
            "confidence": CONFIDENCE}


def joined_profiles(hits) -> list:
    """Group hits by join key (subject operation, substitution signature).
    Hits under different keys stay in separate profiles; distinct relations
    inside one profile are listed, not merged into a representative."""
    groups: dict[tuple, list] = defaultdict(list)
    for h in hits:
        groups[h.join_key].append(h)
    profiles = []
    for key in sorted(groups):
        hs = sorted(groups[key], key=lambda h: (h.law, h.theorem))
        profiles.append({
            "join_key": list(key), "operation": key[0],
            "substitution_signature": key[1],
            "laws": sorted({h.law for h in hs}),
            "relations": sorted({h.relation for h in hs if h.relation}),
            "theorems": sorted({h.theorem for h in hs}),
            "hits": [h.to_dict() for h in hs],
            "confidence": CONFIDENCE,
        })
    return profiles


# --------------------------------------------------------------------------
# Whole-run convenience + CLI
# --------------------------------------------------------------------------

def detect_all(records, mode: str = "cross",
               max_pairs_per_bucket: Optional[int] = None,
               aliases: Optional[AliasWhitelist] = None,
               max_rare_df: int = 4,
               max_scores: Optional[int] = None,
               max_postings: Optional[int] = None) -> dict:
    records = [as_record(r) for r in records]
    bucket = bucket_pairs(records, mode=mode,
                          max_pairs_per_bucket=max_pairs_per_bucket,
                          aliases=aliases, max_rare_df=max_rare_df,
                          max_scores=max_scores, max_postings=max_postings)
    hits = detect_laws(records)
    subterms = subterm_candidate_pairs(records, max_df=max_rare_df)
    return {
        "records": len(records),
        "candidate_pairs": bucket,
        "law_hits": hits,
        "law_counts": law_counts(hits),
        "pilot_role_counts": pilot_role_counts(hits),
        "joined_profiles": joined_profiles(hits),
        "subterm_pairs": subterms,
        "exact_match_groups": exact_matches(records),
        "confidence": CONFIDENCE,
        "authority_effect": "None",
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Candidate + law-pattern detection over IR JSONL "
                    "(syntactic leads only; AuthorityEffect: None)")
    parser.add_argument("input", help="IR JSONL (pilot rows or DeclRecord dicts)")
    parser.add_argument("--mode", choices=("cross", "within", "all"),
                        default="cross")
    parser.add_argument("--max-pairs-per-bucket", type=int, default=None)
    parser.add_argument("--max-scores", type=int, default=None,
                        help="stop after this many scored candidates in a bucket")
    parser.add_argument("--max-postings", type=int, default=None,
                        help="stop after this many index postings in a bucket")
    parser.add_argument("--aliases", default=None,
                        help="alias whitelist file (JSON or text)")
    parser.add_argument("--max-rare-df", type=int, default=4)
    parser.add_argument("--out", default=None, help="write JSON here")
    args = parser.parse_args(argv)
    records = load_records(args.input)
    aliases = load_alias_whitelist(args.aliases) if args.aliases else None
    result = detect_all(records, mode=args.mode,
                        max_pairs_per_bucket=args.max_pairs_per_bucket,
                        aliases=aliases, max_rare_df=args.max_rare_df,
                        max_scores=args.max_scores,
                        max_postings=args.max_postings)
    bucket = result["candidate_pairs"]
    payload = {
        "records": result["records"],
        "candidate_pairs": [p.to_dict() for p in bucket["pairs"]],
        "buckets": [s.to_dict() for s in bucket["buckets"]],
        "total_pairs": bucket["total_pairs"],
        "emitted_pairs": bucket["emitted_pairs"],
        "omitted_pairs": bucket["omitted_pairs"],
        "incomplete": bucket["incomplete"],
        "eligible_pairs": bucket["eligible_pairs"],
        "visited_pairs": bucket["visited_pairs"],
        "generated_candidates": bucket["generated_candidates"],
        "duplicate_candidates": bucket["duplicate_candidates"],
        "verified_pairs": bucket["verified_pairs"],
        "scores_evaluated": bucket["scores_evaluated"],
        "postings_visited": bucket["postings_visited"],
        "incomplete_recall": bucket["incomplete_recall"],
        "omitted_establishes_inequivalence":
            bucket["omitted_establishes_inequivalence"],
        "retrieval": bucket["retrieval"],
        "law_hits": [h.to_dict() for h in result["law_hits"]],
        "law_counts": result["law_counts"],
        "pilot_role_counts": result["pilot_role_counts"],
        "joined_profiles": result["joined_profiles"],
        "subterm_pairs": [p.to_dict()
                          for p in result["subterm_pairs"]["pairs"]],
        "confidence": CONFIDENCE,
        "authority_effect": "None",
    }
    text = json.dumps(payload, indent=2) + "\n"
    if args.out:
        Path(args.out).write_text(text)
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

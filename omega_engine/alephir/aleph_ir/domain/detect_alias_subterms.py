"""Alias expansion and subterm indexing for detection (domain). Layer: domain, pure. Owns alias whitelist parsing from text and normalized-subterm candidate generation. Does NOT read files; file loading is infrastructure.corpus_files.

AuthorityEffect: None.
"""
from __future__ import annotations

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

from ..domain.ir import DeclRecord


from .detect_records import CONFIDENCE, Record, Tree, _LOGICAL_HEADS, as_record, canonical, head_name, is_tag, leaf_of, name_tree, tree_key, tree_name, type_key_of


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


def alias_whitelist_from_text(text: str) -> AliasWhitelist:
    """Whitelist text formats:
      JSON: {"aliases": {"Alias.Name": "Target.Name", ...},
             "max_expansions": 32}   (or a bare {alias: target} object;
             a target may also be a replacement tree, as a JSON list)
      Text: one ``alias -> target`` / ``alias<TAB>target`` /
            ``alias = target`` per line; ``#`` comments and blanks ignored.
    """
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


_CHILD_POS = {"@": (1, 2), "lam": (2, 3), "pi": (2, 3), "let": (2, 3, 4),
              "proj": (3,)}
_BINDER_BODY = {"lam": 3, "pi": 3, "let": 4}


def _levels_empty(levels) -> bool:
    return levels is None or (isinstance(levels, list) and not levels)


def _alias_tree_with_levels(alias: str, target: Tree, occ_levels) -> Tree:
    """Carry the occurrence's universe levels onto the target's head constant.

    Fails closed (ValueError) on differing non-empty levels
    (``alias-level-conflict``) or when the occurrence has levels but the tree
    target has no head constant (``alias-level-loss``)."""
    out = copy.deepcopy(target)
    if _levels_empty(occ_levels):
        return out
    cursor = out
    while isinstance(cursor, list) and cursor and cursor[0] == "@" and len(cursor) >= 3:
        cursor = cursor[1]
    if isinstance(cursor, list) and len(cursor) >= 2 and cursor[0] == "c":
        current = cursor[2] if len(cursor) >= 3 else None
        if _levels_empty(current):
            if len(cursor) >= 3:
                cursor[2] = copy.deepcopy(occ_levels)
            else:
                cursor.append(copy.deepcopy(occ_levels))
            return out
        if current == occ_levels:
            return out
        raise ValueError(
            f"alias-level-conflict: alias {alias!r} occurrence levels {occ_levels!r} "
            f"differ from target head levels {current!r}")
    raise ValueError(
        f"alias-level-loss: alias {alias!r} occurrence carries levels {occ_levels!r} "
        "but its tree target has no head constant")


def expand_aliases(tree: Tree, whitelist: AliasWhitelist,
                   max_expansions: Optional[int] = None) -> AliasExpansion:
    """Unfold one alias level over expression child positions only. Binder
    names, sort levels, literal payloads and projection names are never
    rewritten. Replacement trees/names are NOT re-expanded (no chaining),
    expansion stops at the bound with ``truncated=True``, and the original tree
    is retained unmutated. Occurrence universe levels are carried to the target
    (see ``_alias_tree_with_levels``)."""
    bound = whitelist.max_expansions if max_expansions is None else max_expansions
    result = AliasExpansion(original=copy.deepcopy(tree), expanded=None)
    if tree is None:
        result.expanded = None
        return result

    def walk(node):
        if not isinstance(node, list) or not node:
            return copy.deepcopy(node)
        if node[0] == "c":
            name = tree_name(node[1]) if len(node) >= 3 else None
            if name is not None and name in whitelist.mapping:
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
                return _alias_tree_with_levels(name, target, node[2])  # one level: not re-walked
            return copy.deepcopy(node)
        out = copy.deepcopy(node)
        for i in _CHILD_POS.get(node[0], ()):
            if i < len(node):
                out[i] = walk(node[i])
        return out

    result.expanded = walk(tree)
    return result


def _own_root_subterms(tree: Tree, out: Optional[list]):
    if not isinstance(tree, list) or not tree:
        return tree, 1, False
    tag = tree[0]
    if tag == "v":
        norm, size, loose = ["v_free", tree[1]], 1, True
    elif tag in ("lam", "pi"):
        n2, s2, l2 = _own_root_subterms(tree[2], out)
        n3, s3, l3 = _under_binder(tree[3], out)
        norm, size, loose = [tag, tree[1], n2, n3], 1 + s2 + s3, l2 or l3
    elif tag == "let":
        n2, s2, l2 = _own_root_subterms(tree[2], out)
        n3, s3, l3 = _own_root_subterms(tree[3], out)
        n4, s4, l4 = _under_binder(tree[4], out)
        norm, size, loose = (["let", tree[1], n2, n3, n4], 1 + s2 + s3 + s4,
                             l2 or l3 or l4)
    elif tag == "@":
        n1, s1, l1 = _own_root_subterms(tree[1], out)
        n2, s2, l2 = _own_root_subterms(tree[2], out)
        norm, size, loose = ["@", n1, n2], 1 + s1 + s2, l1 or l2
    elif tag == "proj":
        n3, s3, l3 = _own_root_subterms(tree[3], out)
        norm, size, loose = ["proj", tree[1], tree[2], n3], 1 + s3, l3
    else:
        norm, size, loose = tree, 1, False
    if out is not None:
        out.append((norm, size))
    return norm, size, loose


def _under_binder(child: Tree, out: Optional[list]):
    norm, size, loose = _own_root_subterms(child, out)
    if not loose:
        return norm, size, False
    rebound, still_loose = _rebind_one_binder(norm, 0)
    return rebound, size, still_loose


def _rebind_one_binder(norm: Tree, local: int):
    """Place an own-root norm under one more binder: ``v_free 0`` at local
    depth ``l`` becomes ``v l``; ``v_free k`` (k > 0) becomes ``v_free k-1``."""
    if not isinstance(norm, list) or not norm:
        return norm, False
    tag = norm[0]
    if tag == "v_free":
        k = norm[1]
        return (["v", local], False) if k == 0 else (["v_free", k - 1], True)
    positions = _CHILD_POS.get(tag, ())
    if not positions:
        return norm, False
    out = list(norm)
    loose = False
    for i in positions:
        depth = local + 1 if _BINDER_BODY.get(tag) == i else local
        out[i], child_loose = _rebind_one_binder(norm[i], depth)
        loose = loose or child_loose
    return out, loose


def _normalized_subterms_fast(tree: Tree, depth: int = 0, out: Optional[list] = None):
    """Single-pass bottom-up collector returning `(norm, size)` for `tree`
    while appending every list-node subtree's `(norm, size)` to `out`.

    Every norm is the subterm normalized at its OWN root (exact de Bruijn
    scoping, equal to ``_normalize(subtree, 0)``): ``["v", i]`` under ``l``
    local binders stays bound when ``i < l``, else becomes
    ``["v_free", i - l]``. Only root depth 0 is defined; any other depth is
    refused.
    """
    if depth != 0:
        raise ValueError("_normalized_subterms_fast normalizes at the subterm root; depth must be 0")
    norm, size, _ = _own_root_subterms(tree, out)
    return norm, size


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

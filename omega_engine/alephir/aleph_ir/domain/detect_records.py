"""Detection records and expression trees (domain). Layer: domain, pure. Owns Record, tree primitives and records_from_lines parsing. A detection hit is a syntactic lead, never a verified equivalence. Does NOT read files (infrastructure.corpus_files does).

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

from ..domain.export_ir_v2 import check_record_schema, consumer_kind
from ..domain.ir import DeclRecord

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
            check_record_schema(obj)
            return Record(
                file=str(obj.get("source_file") or ""),
                name=str(obj["name"]), kind=consumer_kind(obj),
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
    """Load JSONL from a text stream or an iterable of rows/lines (pure).

    Paths are refused: file reading is owned by
    ``infrastructure.corpus_files.load_records`` (RPO).
    """
    if isinstance(source, (str, Path)):
        raise TypeError("load_records takes lines or a stream, not a path; "
                        "use infrastructure.corpus_files.load_records")
    if hasattr(source, "read"):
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


_EXPR_CHILD_POS = {"@": (1, 2), "lam": (2, 3), "pi": (2, 3),
                   "let": (2, 3, 4), "proj": (3,)}
_EXPR_BINDER_BODY = {"lam": 3, "pi": 3, "let": 4}


def contains_var(tree: Tree, depth: int = 0) -> bool:
    """True only for a loose bound variable (index >= local binder depth).

    Variables bound by binders inside ``tree`` are not dependence on an
    earlier binder; a malformed index counts as dependence (fail closed)."""
    if not isinstance(tree, list) or not tree:
        return False
    tag = tree[0]
    if tag == "v":
        idx = tree[1] if len(tree) >= 2 else None
        if isinstance(idx, bool) or not isinstance(idx, int):
            return True
        return idx >= depth
    for i in _EXPR_CHILD_POS.get(tag, ()):
        if i < len(tree):
            inner = depth + 1 if _EXPR_BINDER_BODY.get(tag) == i else depth
            if contains_var(tree[i], inner):
                return True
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

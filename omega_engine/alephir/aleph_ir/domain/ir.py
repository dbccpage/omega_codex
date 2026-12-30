"""Typed IR records, normalization keys, DAG interning, JSONL streaming.

Tree encoding (shared with lean/ExportIR.lean, extends pilot Export.lean):
  ["v", i] de Bruijn | ["sort", level] | ["c", name_components, [levels]]
  ["@", f, x] app | ["lam"/"pi", binder_kind, dom, body]
  ["let", nondep, dom, val, body] | ["nat", n] | ["str", s]
  ["proj", name_components, idx, e] | ["fvar", name] | ["mvar"] | ["invalid"]
Level: ["0"] | ["s",l] | ["max",l,r] | ["imax",l,r] | ["u",i] (numbered param)
Binder names/metadata are erased from trees; names live in separate fields.
"""
from __future__ import annotations
import hashlib, json
from dataclasses import dataclass, field, asdict
from typing import Any, Iterable, Iterator, Optional

from .export_ir_v2 import check_record_schema, consumer_kind

Tree = Any  # nested list

def _canon(x: Any) -> str:
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

def _sha(x: Any) -> str:
    return hashlib.sha256(_canon(x).encode()).hexdigest()

@dataclass
class DeclRecord:
    module: str
    name: str
    kind: str  # def|theorem|axiom|opaque|inductive|ctor|recursor|quot
    level_params: list = field(default_factory=list)
    type_tree: Tree = None
    body_tree: Optional[Tree] = None
    type_binders: list = field(default_factory=list)   # [[name, binder_kind], ...] traversal order
    body_binders: list = field(default_factory=list)
    deps_type: list = field(default_factory=list)      # direct constant deps, sorted
    deps_body: list = field(default_factory=list)
    extra: dict = field(default_factory=dict)          # kind-specific (ctors, rules, quot kind, ...)
    source_file: str = ""
    schema_version: int = 1
    # export-ir-v2 fields this dataclass has no slot for (census, attributes,
    # kind_status, body_status, ...).  Kept verbatim, never dropped.
    export_v2: dict = field(default_factory=dict)

    @property
    def universe_count(self) -> int:
        return len(self.level_params)

    def to_json(self) -> dict:
        """v1 records serialize as before; a v2 record serializes back to the
        v2 wire form (its `export_v2` fields at top level, exporter's kind)."""
        d = asdict(self)
        extra_v2 = d.pop("export_v2")
        if self.schema_version >= 2 and extra_v2:
            extra_v2 = dict(extra_v2)
            d["kind"] = extra_v2.pop("exported_kind", d["kind"])
            d.update(extra_v2)
        elif extra_v2:
            d["export_v2"] = extra_v2
        return d

    @classmethod
    def from_json(cls, d: dict) -> "DeclRecord":
        # Accept pilot 6-field rows [file,name,kind,universe_count,type,body] too.
        if isinstance(d, list):
            f, name, kind, uc, ty, body = d
            return cls(module="", name=name, kind=kind,
                       level_params=[f"u_{i}" for i in range(uc)],
                       type_tree=ty, body_tree=body, source_file=f, schema_version=0)
        # export-ir-v2: refuse unknown versions; a public-stub `axiom` is read
        # as kind "unresolved", never as an axiom (EXPORT_IR_V2.md).
        version = check_record_schema(d)
        known = {k: d[k] for k in cls.__dataclass_fields__ if k in d and k != "export_v2"}
        if version >= 2:
            known["kind"] = consumer_kind(d)
            known["export_v2"] = {k: v for k, v in d.items()
                                  if k not in cls.__dataclass_fields__}
            known["export_v2"]["exported_kind"] = d.get("kind")
        elif isinstance(d.get("export_v2"), dict):
            known["export_v2"] = d["export_v2"]
        return cls(**known)

# --- normalization keys -------------------------------------------------
def exact_key(r: DeclRecord) -> str:
    """Full normalized identity: universes numbered, binder names erased."""
    return _sha([r.universe_count, r.type_tree, r.body_tree])

def type_key(r: DeclRecord) -> str:
    return _sha([r.universe_count, r.type_tree])

def _name_str(comps: Any) -> str:
    if comps is None:
        return ""
    if isinstance(comps, list) and len(comps) == 2:
        p = _name_str(comps[0])
        return f"{p}.{comps[1]}" if p else str(comps[1])
    return str(comps)

def skeleton(tree: Tree) -> Tree:
    """Head constants + shape: erase levels, literal values, binder kinds kept."""
    if not isinstance(tree, list) or not tree:
        return ["invalid"]
    tag = tree[0]
    if tag == "c":
        return ["c", _name_str(tree[1])]
    if tag == "@":
        return ["@", skeleton(tree[1]), skeleton(tree[2])]
    if tag in ("lam", "pi"):
        return [tag, tree[1], skeleton(tree[2]), skeleton(tree[3])]
    if tag == "let":
        return ["let", skeleton(tree[2]), skeleton(tree[3]), skeleton(tree[4])]
    if tag == "proj":
        return ["proj", _name_str(tree[1]), tree[2], skeleton(tree[3])]
    if tag == "v":
        return ["v", tree[1]]
    if tag == "sort":
        return ["sort"]
    if tag in ("nat", "str"):
        return [tag]
    return [str(tag)]

def skeleton_key(r: DeclRecord) -> str:
    return _sha([r.universe_count, skeleton(r.type_tree)])

def head_constant(tree: Tree) -> Optional[str]:
    """Head constant of an application spine, if any."""
    while isinstance(tree, list) and tree and tree[0] == "@":
        tree = tree[1]
    if isinstance(tree, list) and tree and tree[0] == "c":
        return _name_str(tree[1])
    return None

# --- expression DAG interning (hash-consing) ----------------------------
# Child positions per tag; everything else is scalar payload.
CHILD_POS = {"@": (1, 2), "lam": (2, 3), "pi": (2, 3),
             "let": (2, 3, 4), "proj": (3,)}

def node_content_key(tag, scalars, child_pos, child_keys) -> str:
    """Stable node identity: recursive in child *content* keys.

    Never incorporates interner-local ids, so two independent interners
    (or a reopened database) assign the same key to the same subtree and
    different keys to structurally different subtrees.  The version tag
    keeps these keys disjoint from the pre-remediation local-id hashes.
    """
    return _sha(["expr-node-v2", tag, list(scalars), list(child_pos),
                 list(child_keys)])

class Interner:
    """One node id per distinct subtree; original tree reconstructible.

    Local ids are interner-private.  Cross-interner / persistent identity
    is node_key(), which is recursive over child content keys.
    """
    def __init__(self):
        self._ids: dict = {}
        self.nodes: list = []  # id -> (tag, scalars, child_ids, child_pos)
        self._keys: list = []  # id -> node_content_key (children added first)

    def intern(self, tree: Tree) -> int:
        if not isinstance(tree, list) or not tree:
            return self._add(("invalid", (), (), ()))
        tag = tree[0]
        child_pos = CHILD_POS.get(tag, ())
        scalars = tuple(_canon(tree[i]) for i in range(1, len(tree)) if i not in child_pos)
        children = tuple(self.intern(tree[i]) for i in child_pos)
        return self._add((tag, scalars, children, child_pos))

    def _add(self, key) -> int:
        nid = self._ids.get(key)
        if nid is None:
            nid = len(self.nodes)
            self._ids[key] = nid
            self.nodes.append(key)
            tag, scalars, children, child_pos = key
            # Children were interned before this node, so their content
            # keys already exist; identity is built from them, not ids.
            self._keys.append(node_content_key(
                tag, scalars, child_pos, [self._keys[c] for c in children]))
        return nid

    def reconstruct(self, nid: int) -> Tree:
        tag, scalars, children, child_pos = self.nodes[nid]
        if tag == "invalid" and not scalars and not children:
            return ["invalid"]
        n = 1 + len(scalars) + len(children)
        out: list = [None] * n
        out[0] = tag
        si = iter(scalars)
        ci = iter(children)
        for i in range(1, n):
            out[i] = self.reconstruct(next(ci)) if i in child_pos else json.loads(next(si))
        return out

    def __len__(self) -> int:
        return len(self.nodes)

    def node_key(self, nid: int) -> str:
        """Content identity of a node; stable across interners/processes."""
        return self._keys[nid]

    def child_keys(self, nid: int) -> list:
        return [self._keys[c] for c in self.nodes[nid][2]]

# --- JSONL streaming ------------------------------------------------------
def write_jsonl(records: Iterable[DeclRecord], fh) -> int:
    n = 0
    for r in records:
        fh.write(_canon(r.to_json()) + "\n")
        n += 1
    return n

def read_jsonl(fh) -> Iterator[DeclRecord]:
    for line in fh:
        line = line.strip()
        if line:
            yield DeclRecord.from_json(json.loads(line))

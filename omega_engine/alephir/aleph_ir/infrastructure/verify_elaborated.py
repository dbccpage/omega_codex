"""Elaborated-tree contract classification (infrastructure). Layer: infrastructure. Owns classify_elaborated_contract over ExportIR records produced from an actually compiled olean by verify_replay. Called directly on caller-fabricated records it classifies the records as given; it runs no checker itself.

AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field, replace
from pathlib import Path

from ..domain import schemas as _schemas


from .verify_common import NONVACUITY_ESTABLISHED, NONVACUITY_NOT_ESTABLISHED, VACUITY_DETECTED, _BINDER_INFO_NAMES, _INHABITED_BINDER_HEADS, _VACUOUS_HYPOTHESIS_HEADS


@dataclass
class ElaboratedVerdict:
    """Scope verdict for one proved attempt, from its elaborated type."""
    scope: str
    shape: str | None          # conclusion shape: iff/eq/and/separating-instance
    detail: str
    cls: str                   # row class this attempt would produce
    edge_promoted: bool        # promoted at the recorded scope/relation
    unconditional_edge_promoted: bool
    hypotheses: list = field(default_factory=list)   # elaborated hypothesis records
    arguments: list = field(default_factory=list)    # left argument trees
    right_arguments: list = field(default_factory=list)
    left_universes: list = field(default_factory=list)
    right_universes: list = field(default_factory=list)
    differing_implicit_positions: list = field(default_factory=list)
    witness: dict | None = None
    vacuous_hypothesis: bool = False
    binders: list = field(default_factory=list)
    proposition_tree: object = None  # elaborated type tree of the check
    # Restriction recorded on a demoted verdict, e.g. "universe-specialized".
    restriction: str | None = None
    universe_correspondence: dict | None = None
    # detected-vacuous / established-nonvacuous / nonvacuity-not-established
    nonvacuity: str = NONVACUITY_NOT_ESTABLISHED

    @property
    def validated(self):
        return self.edge_promoted

    def to_dict(self):
        return {
            "scope": self.scope, "shape": self.shape, "detail": self.detail,
            "class": self.cls, "edge_promoted": self.edge_promoted,
            "unconditional_edge_promoted": self.unconditional_edge_promoted,
            "hypotheses": self.hypotheses, "arguments": self.arguments,
            "right_arguments": self.right_arguments,
            "left_universes": self.left_universes,
            "right_universes": self.right_universes,
            "differing_implicit_positions":
                self.differing_implicit_positions,
            "witness": self.witness,
            "vacuous_hypothesis": self.vacuous_hypothesis,
            "binders": self.binders,
            "proposition_tree": self.proposition_tree,
            "restriction": self.restriction,
            "universe_correspondence": self.universe_correspondence,
            "nonvacuity": self.nonvacuity,
        }


def _normalize_decl_name(name):
    """``A.«0.2.odd»`` and the tree reconstruction ``A.0.2.odd`` agree."""
    return name.replace("«", "").replace("»", "") if isinstance(name, str) \
        else name


def _tree_const(tree):
    """(qualified_name, universe_levels) if tree is a constant, else None."""
    if not (isinstance(tree, list) and len(tree) == 3 and tree[0] == "c"):
        return None
    parts, node = [], tree[1]
    while node is not None:
        if not (isinstance(node, list) and len(node) == 2):
            return None
        parts.append(str(node[1]))
        node = node[0]
    return ".".join(reversed(parts)), tree[2]


def _tree_spine(tree):
    """(head_tree, [arg, ...]) flattening application nodes."""
    args = []
    while isinstance(tree, list) and len(tree) == 3 and tree[0] == "@":
        args.append(tree[2])
        tree = tree[1]
    return tree, args[::-1]


def _peel_pi(tree):
    """([(binder_info, dom_tree), ...], body) for a pi telescope."""
    binders = []
    while isinstance(tree, list) and len(tree) == 4 and tree[0] == "pi":
        binders.append((tree[1], tree[2]))
        tree = tree[3]
    return binders, tree


def _occurs_bvar(tree, index, depth=0):
    """Does de Bruijn ``index`` (at the top) occur in ``tree``?"""
    if not isinstance(tree, list) or not tree:
        return False
    tag = tree[0]
    if tag == "v":
        return len(tree) == 2 and tree[1] == index + depth
    if tag in ("pi", "lam") and len(tree) == 4:
        return (_occurs_bvar(tree[2], index, depth)
                or _occurs_bvar(tree[3], index, depth + 1))
    if tag == "let" and len(tree) == 5:
        return (_occurs_bvar(tree[2], index, depth)
                or _occurs_bvar(tree[3], index, depth)
                or _occurs_bvar(tree[4], index, depth + 1))
    return any(_occurs_bvar(child, index, depth)
               for child in tree[1:] if isinstance(child, list))


def _subst_levels(tree, levels):
    """Replace level-parameter nodes ["u", i] by ``levels[i]`` (deep copy).

    Used to instantiate a declaration telescope (encoded against the
    declaration's own level parameters) at the universe instantiation
    appearing on its head in the check theorem (encoded against the check
    theorem's level parameters), so binder types compare in one encoding.
    """
    if isinstance(tree, list):
        if len(tree) == 2 and tree[0] == "u" and isinstance(tree[1], int) \
                and 0 <= tree[1] < len(levels):
            return json.loads(json.dumps(levels[tree[1]]))
        return [_subst_levels(child, levels) for child in tree]
    return tree


def _is_vacuous_type(tree):
    """An uninhabited head (False, Empty, PEmpty at any universe level)."""
    const = _tree_const(tree)
    return const is not None and const[0] in _VACUOUS_HYPOTHESIS_HEADS


def _is_known_inhabited_type(tree):
    """A sort, or a bare constant from the closed inhabited list.  Anything
    else (``Fin 0``, ``0 = 1``, a variable type) is not established."""
    if isinstance(tree, list) and len(tree) == 2 and tree[0] == "sort":
        return True
    const = _tree_const(tree)
    return const is not None and const[0] in _INHABITED_BINDER_HEADS


def _level_param_indices(tree, found=None):
    """Indices ``i`` of every level-parameter node ``["u", i]`` in ``tree``."""
    found = set() if found is None else found
    if isinstance(tree, list):
        if len(tree) == 2 and tree[0] == "u" and isinstance(tree[1], int):
            found.add(tree[1])
        else:
            for child in tree:
                _level_param_indices(child, found)
    return found


def _universe_correspondence(left_universes, right_universes,
                             left_record, right_record, tele_left,
                             tele_right):
    """Is the universe instantiation on both heads unrestricted?

    Returns ``(None, info)`` when it is, else ``(reason, info)``.  Each head
    must be instantiated at exactly its declaration's level-parameter arity,
    by pairwise distinct universe parameters of the check theorem (no
    concrete level such as ``0``, no ``u+1``, no collapse ``.{u,u}``), and
    both heads must use the same parameter set.  Positional identity is the
    plain correspondence; a permutation counts only when every parameter
    occurs in the declaration telescope, whose binder types are then
    compared at that instantiation (so the telescope fixes the
    correspondence).  Renaming is free: the check theorem's own names are
    positional indices.
    """
    info = {"left": left_universes, "right": right_universes}
    for side, universes, record in (("left", left_universes, left_record),
                                    ("right", right_universes, right_record)):
        arity = len(record.get("level_params") or [])
        if len(universes) != arity:
            return (f"{side} head instantiated at {len(universes)} universe "
                    f"levels, declaration has {arity}"), info
        indices = []
        for level in universes:
            if not (isinstance(level, list) and len(level) == 2
                    and level[0] == "u" and isinstance(level[1], int)):
                return (f"{side} head instantiated at a concrete or compound "
                        f"universe level {level!r}"), info
            indices.append(level[1])
        if len(set(indices)) != len(indices):
            return (f"{side} head collapses independent universe "
                    "parameters"), info
    left_idx = [lv[1] for lv in left_universes]
    right_idx = [lv[1] for lv in right_universes]
    if set(left_idx) != set(right_idx):
        return "the two heads use different universe parameters", info
    # positions[p] = q: universe position p of the left head is bound to
    # the same check-theorem parameter as position q of the right head.
    info["positions"] = [right_idx.index(i) for i in left_idx]
    if left_idx == right_idx:
        info["kind"] = "identity"
        return None, info
    for side, idx, tele in (("left", left_idx, tele_left),
                            ("right", right_idx, tele_right)):
        pinned = set()
        for _bi, dom in tele:
            _level_param_indices(dom, pinned)
        if pinned != set(range(len(idx))):
            return (f"universe permutation not fixed by the {side} "
                    "declaration telescope"), info
    info["kind"] = "permutation"
    return None, info


def _kernel_verdict(detail, shape=None):
    return ElaboratedVerdict(
        scope="kernel-checked-statement", shape=shape, detail=detail,
        cls="kernel-checked-statement", edge_promoted=False,
        unconditional_edge_promoted=False)


def classify_elaborated_contract(kind, left, right, same_body,
                                 check_record, left_record, right_record,
                                 export_detail=""):
    """Validate a proved attempt's elaborated type against its contract.

    ``check_record``/``left_record``/``right_record`` are ExportIR records
    (or ``None`` when export was unavailable or the declaration was not
    found).  No record, no promotion: the verdict is
    ``kernel-checked-statement``.  See the module docstring for scopes.
    """
    if check_record is None:
        return _kernel_verdict(
            "elaborated type export unavailable/failed"
            + (f" ({export_detail})" if export_detail else "")
            + "; kernel-checked statement only, no promotion")
    type_tree = check_record.get("type_tree")
    if not isinstance(type_tree, list):
        return _kernel_verdict("exported check record has no type tree")

    # Peel interleaved ∀/∃ binders.  ∃ is an application of Exists to a
    # lambda; its binder domain is the Exists type argument.
    binders = []  # dicts: kind pi/exists, binder_info, type_tree
    body = type_tree
    while True:
        if isinstance(body, list) and len(body) == 4 and body[0] == "pi":
            binders.append({"kind": "pi", "binder_info": body[1],
                            "type_tree": body[2]})
            body = body[3]
            continue
        head, args = _tree_spine(body)
        const = _tree_const(head)
        if const is not None and const[0] == "Exists" and len(args) == 2 \
                and isinstance(args[1], list) and len(args[1]) == 4 \
                and args[1][0] == "lam":
            binders.append({"kind": "exists", "binder_info": args[1][1],
                            "type_tree": args[0]})
            body = args[1][3]
            continue
        break
    n_binders = len(binders)

    # Conclusion shape.
    head, args = _tree_spine(body)
    const = _tree_const(head)
    head_name = const[0] if const else None
    shape = sides = eq_type = None
    positive = negative = None
    if head_name == "Iff" and len(args) == 2:
        shape, sides = "iff", args
    elif head_name == "Eq" and len(args) == 3:
        shape, eq_type, sides = "eq", args[0], args[1:]
    elif head_name == "And" and len(args) == 2:
        neg = [i for i, side in enumerate(args)
               if (lambda h, a: _tree_const(h) is not None
                   and _tree_const(h)[0] == "Not" and len(a) == 1)
               (*_tree_spine(side))]
        if len(neg) == 1:
            shape = "separating-instance"
            negative = _tree_spine(args[neg[0]])[1][0]
            positive = args[1 - neg[0]]
            sides = [positive, negative]
        else:
            shape, sides = "and", args
    if shape is None:
        return _kernel_verdict(
            f"elaborated conclusion head {head_name!r} is not an "
            "Iff/Eq/And relating the pair")

    # Caller kind must agree with the elaborated conclusion family.
    kind_shapes = {"rfl": {"eq"}, "iff": {"iff"},
                   "propositional": {"eq"}, "separating":
                   {"separating-instance"},
                   "conditional": {"iff", "eq", "and", "separating-instance"}}
    if shape not in kind_shapes.get(kind, set()):
        return _kernel_verdict(
            f"elaborated conclusion shape {shape!r} does not match claimed "
            f"kind {kind!r}", shape=shape)

    # Both sides must apply exactly the two declarations.
    side_info = []
    for side in sides:
        side_head, side_args = _tree_spine(side)
        side_const = _tree_const(side_head)
        if side_const is None:
            return _kernel_verdict(
                "elaborated conclusion side is not an application of a "
                "named declaration", shape=shape)
        side_info.append({"name": side_const[0], "universes": side_const[1],
                          "arguments": side_args})
    names = [s["name"] for s in side_info]
    wanted = {_normalize_decl_name(left), _normalize_decl_name(right)}
    if set(names) != wanted or (left != right and names[0] == names[1]):
        return _kernel_verdict(
            f"elaborated conclusion heads {names} are not the candidate "
            f"pair {left} / {right}", shape=shape)
    if left_record is None or right_record is None:
        missing = left if left_record is None else right
        return _kernel_verdict(
            f"candidate declaration {missing} not found in exported "
            "environment; telescope unknown, no promotion", shape=shape)
    telescopes = {}
    for name, record in ((left, left_record), (right, right_record)):
        tele, _result = _peel_pi(record.get("type_tree"))
        telescopes[_normalize_decl_name(name)] = tele
    # Order sides as (left, right) for argument/universe recording; for a
    # separating instance keep positive/negative identity in the witness.
    by_name = {s["name"]: s for s in side_info}
    left_side = by_name[_normalize_decl_name(left)]
    right_side = by_name[_normalize_decl_name(right)] \
        if left != right else side_info[1]
    left_args, right_args = left_side["arguments"], right_side["arguments"]
    left_universes = left_side["universes"]
    right_universes = right_side["universes"]
    tele_left = telescopes[_normalize_decl_name(left)]
    tele_right = telescopes[_normalize_decl_name(right)]

    def verdict(scope, detail, cls, promoted, unconditional, **kw):
        return ElaboratedVerdict(
            scope=scope, shape=shape, detail=detail, cls=cls,
            edge_promoted=promoted,
            unconditional_edge_promoted=unconditional,
            arguments=left_args, right_arguments=right_args,
            left_universes=left_universes, right_universes=right_universes,
            binders=binder_records, nonvacuity=nonvacuity, **kw)

    # Binder roles: a pi binder occurring in the conclusion arguments is
    # (part of) the argument substitution; one occurring nowhere is a
    # hypothesis.  In a separating statement every pi binder is a
    # universal/hypothesis binder (no witness instance is recorded by a
    # ∀), while ∃ binders are witness binders.
    conclusion_trees = list(left_args) + list(right_args) \
        + ([eq_type] if eq_type is not None else [])
    binder_records = []
    hypotheses = []
    vacuous = False
    for pos, binder in enumerate(binders):
        index = n_binders - 1 - pos  # de Bruijn index in the body
        occurs = any(_occurs_bvar(tree, index) for tree in conclusion_trees)
        if binder["kind"] == "exists":
            role = "witness"
        elif shape == "separating-instance":
            role = "universal"
        elif occurs:
            role = "argument"
        else:
            role = "hypothesis"
        # An uninhabited premise or domain (any role) makes the statement
        # vacuous: true, but no evidence of an unrestricted relation.
        is_vacuous = _is_vacuous_type(binder["type_tree"])
        vacuous = vacuous or is_vacuous
        record = {
            "binder_index": pos, "binder_kind": binder["kind"],
            "binder_info": binder["binder_info"],
            "binder_info_name": _BINDER_INFO_NAMES.get(
                binder["binder_info"], str(binder["binder_info"])),
            "type_tree": binder["type_tree"], "role": role,
            "vacuous": is_vacuous,
        }
        binder_records.append(record)
        if role in ("hypothesis", "universal"):
            hypotheses.append(record)

    if vacuous:
        nonvacuity = VACUITY_DETECTED
    elif all(_is_known_inhabited_type(b["type_tree"]) for b in binders):
        nonvacuity = NONVACUITY_ESTABLISHED
    else:
        nonvacuity = NONVACUITY_NOT_ESTABLISHED

    witness = None
    if shape == "separating-instance":
        witness = {
            "positive": names[0], "negative": names[1],
            "arguments": left_args,
            "existential_binders": [r for r in binder_records
                                    if r["role"] == "witness"],
            "concrete_instance": not any(
                r["role"] == "witness" for r in binder_records),
        }

    if vacuous:
        return verdict(
            "vacuous-no-promotion",
            "elaborated statement is vacuous under a False/Empty/PEmpty "
            "premise or domain binder; it establishes no relation "
            "between the declarations",
            "vacuous-no-promotion", False, False,
            hypotheses=hypotheses, witness=witness, vacuous_hypothesis=True)

    if any(b["kind"] == "exists" for b in binders) \
            and shape != "separating-instance":
        return _kernel_verdict(
            "existential binder in a non-separating statement records no "
            "instance in the elaborated type; no promotion", shape=shape)

    # Argument agreement.
    if len(left_args) != len(right_args):
        return _kernel_verdict(
            f"argument arity mismatch ({len(left_args)} vs "
            f"{len(right_args)}); declarations are not applied to "
            "identical arguments", shape=shape)
    if len(left_args) > len(tele_left) or len(right_args) > len(tele_right):
        return _kernel_verdict(
            "conclusion applies a declaration beyond its exported "
            "telescope", shape=shape)
    differing = [i for i, (a, b) in enumerate(zip(left_args, right_args))
                 if a != b]
    differing_implicit = [
        i for i in differing
        if i < len(tele_left) and i < len(tele_right)
        and tele_left[i][0] != 0 and tele_right[i][0] != 0]
    if differing and differing != differing_implicit:
        return _kernel_verdict(
            f"explicit arguments differ at positions {differing}; not an "
            "agreement/separation on identical arguments", shape=shape)
    universes_differ = left_universes != right_universes
    universe_reason, universe_info = _universe_correspondence(
        left_universes, right_universes, left_record, right_record,
        tele_left, tele_right)

    def universe_specialized(extra=""):
        return verdict(
            "specialized-agreement",
            "universe-specialized: " + universe_reason + extra
            + "; agreement holds only at the recorded universe "
            "instantiation, not for the declarations as such",
            "specialized-agreement", False, False,
            differing_implicit_positions=differing_implicit,
            restriction="universe-specialized",
            universe_correspondence=universe_info)

    # Separating witnesses are instances by contract; rfl is gated below.
    if universe_reason is not None and shape != "separating-instance" \
            and kind != "rfl":
        return universe_specialized()

    # Conditional: hypothesis/universal binders present.  Promoted only as
    # the conditional relation, with elaborated hypotheses recorded.
    if hypotheses:
        return verdict(
            "conditional-equivalence",
            "proved only under the recorded elaborated hypotheses; "
            "promoted as a conditional relation only, never unconditional",
            "conditional", True, False, hypotheses=hypotheses,
            witness=witness,
            differing_implicit_positions=differing_implicit)
    if kind == "conditional":
        return _kernel_verdict(
            "conditional check has no elaborated hypothesis binder; "
            "kind/shape mismatch", shape=shape)
    if shape == "and":
        return _kernel_verdict(
            "conjunction of both declarations is not an equivalence or "
            "separation contract", shape=shape)

    # Separating witness: ∃ binders and/or a concrete instance, identical
    # explicit arguments, no pi binder (handled above as conditional).
    if shape == "separating-instance":
        if differing_implicit or universes_differ:
            return verdict(
                "specialized-agreement",
                "separating body at differing implicit arguments or "
                "universe instantiations; scope preserved, no separation "
                "promotion for the declarations as such",
                "specialized-agreement", False, False, witness=witness,
                differing_implicit_positions=differing_implicit)
        return verdict(
            "separating-witness",
            "separating instance/witness replayed on identical arguments; "
            "negative edge licensed at the recorded instance",
            "verified-separating-counterexample", True, True,
            witness=witness)

    # Generated rfl: Eq between the declarations themselves.
    if kind == "rfl":
        if universe_reason is not None:
            return universe_specialized()
        if binders or left_args or right_args or universes_differ:
            return _kernel_verdict(
                "generated rfl check elaborated to an unexpected shape; "
                "no promotion", shape=shape)
        # The candidate hint is untrusted. Structural identity requires
        # the exported definitions themselves, including types/universes.
        same_body = (
            isinstance(left_record.get("body_tree"), list)
            and left_record["body_tree"] == right_record.get("body_tree")
            and left_record.get("type_tree") == right_record.get("type_tree")
            and len(left_record.get("level_params", []))
            == len(right_record.get("level_params", [])))
        return verdict(
            "declaration-wide-definitional",
            "rfl replayed between the declarations themselves at "
            "identical universe instantiations",
            "exact-structural" if same_body else "kernel-definitional",
            True, True)

    # Full-domain logical equivalence: binders are exactly the telescope,
    # applied identically and in order, binder types matching both
    # telescopes at the heads' universe instantiations.  The empty
    # telescope (Prop declarations, or an Eq between the declarations
    # themselves) is full-domain with no binders/arguments.
    arg_binder_positions = [
        n_binders - 1 - arg[1]
        if isinstance(arg, list) and len(arg) == 2 and arg[0] == "v"
        and isinstance(arg[1], int) and 0 <= arg[1] < n_binders else None
        for arg in left_args]
    full_domain = (
        not differing and universe_reason is None
        and len(left_args) == len(tele_left) == len(tele_right)
        and n_binders == len(left_args)
        and arg_binder_positions == list(range(n_binders))
        and all(binders[pos]["type_tree"]
                == _subst_levels(tele_left[pos][1], left_universes)
                == _subst_levels(tele_right[pos][1], right_universes)
                for pos in range(n_binders)))
    declaration_eq = (shape == "eq" and not binders and not left_args
                      and not differing and universe_reason is None
                      and not universes_differ)
    if full_domain or declaration_eq:
        cls = "proved-logical-iff" if shape == "iff" \
            else "proved-propositional"
        detail = ("binders are exactly the declaration telescope applied "
                  "identically to both heads, universe parameters bound "
                  f"and corresponding ({universe_info.get('kind')})"
                  if full_domain else
                  "Eq between the declarations themselves at identical "
                  "universe instantiations")
        return verdict("full-domain-logical-equivalence", detail, cls,
                       True, True, universe_correspondence=universe_info)

    reasons = []
    if differing_implicit:
        reasons.append(f"implicit/instance arguments differ at positions "
                       f"{differing_implicit}")
    if universes_differ:
        reasons.append("universe instantiations on the two heads differ")
    if len(left_args) != len(tele_left) or len(right_args) != len(tele_right):
        reasons.append("partial application of the declaration telescope")
    elif arg_binder_positions != list(range(n_binders)) \
            or n_binders != len(left_args):
        reasons.append("arguments are concrete/substituted/permuted/"
                       "diagonal rather than exactly the telescope binders")
    else:
        reasons.append("binder types do not match the declaration "
                       "telescopes at the recorded universe instantiations")
    return verdict(
        "specialized-agreement",
        "agreement only at the recorded specialization (" +
        "; ".join(reasons) + "); not a declaration equivalence",
        "specialized-agreement", False, False,
        differing_implicit_positions=differing_implicit)

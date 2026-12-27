"""Law-shape detection (domain). Layer: domain, pure. Owns the eight law classifiers and hit combination. A law hit is a syntactic lead (confidence label), not a proved law.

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


from .detect_alias_subterms import AliasWhitelist, subterm_candidate_pairs
from .detect_pairs import bucket_pairs, exact_matches
from .detect_records import CONFIDENCE, IncompatibleJoin, PILOT_ROLE, Record, Tree, _ACCEPT_LEAVES, _LOGICAL_HEADS, _TRUE_LEAVES, _binder_summary, _has_invalid, and_parts, app_decomp, as_record, const, eq_parts, flatten_and, head_name, iff_parts, is_tag, leaf_of, telescope, tree_key, tree_name, unary_var_app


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

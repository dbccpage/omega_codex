"""Narrow first-order anti-unification for statement trees.

A proposed template is a shared statement schema. It is not a proof
generalization and it is not an unconditional symmetric edge.
"""
from __future__ import annotations

import json

RELATION_KINDS = (
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
    "conditional equivalence",
    "specialization",
    "transport",
    "shared statement schema",
    "shared proof generator",
    "countermodel",
    "unresolved",
)

# Conditional and directional relations stay out of this set.
UNCONDITIONAL_SYMMETRIC = frozenset({
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
})

_FIRST_ORDER = frozenset({"c", "v", "sort", "nat", "str"})


class _Refuse(Exception):
    def __init__(self, code, detail):
        super().__init__(detail)
        self.code = code
        self.detail = detail


def relation_is_unconditional_symmetric(kind):
    return kind in UNCONDITIONAL_SYMMETRIC


def _tag(tree):
    if isinstance(tree, list) and tree:
        return tree[0]
    return None


def _binder(tree):
    return _tag(tree) in ("pi", "lam")


def _variable_head(tree):
    """An application whose head is a bound variable is higher-order here."""
    node = tree
    if _tag(node) != "@":
        return False
    while _tag(node) == "@":
        node = node[1]
    return _tag(node) == "v"


def _unsupported(left, right):
    if _variable_head(left) or _variable_head(right):
        return "variable in head position"
    left_binder = _binder(left)
    right_binder = _binder(right)
    if left_binder or right_binder:
        if _tag(left) != _tag(right):
            return "incompatible binders"
        if len(left) < 4 or len(right) < 4 or left[1] != right[1]:
            return "incompatible binder telescope"
    return None


def substitute(template, theta):
    """Replace holes. A hole's image is the stored term, not the template."""
    if isinstance(template, list) and template and template[0] == "hole":
        name = template[1]
        if name not in theta:
            raise KeyError(name)
        return theta[name]
    if not isinstance(template, list):
        return template
    return [substitute(part, theta) if isinstance(part, list) else part
            for part in template]


def _reconstructs(template, substitutions, originals):
    if len(substitutions) != len(originals) or not originals:
        return False
    for theta, original in zip(substitutions, originals):
        if substitute(template, theta) != original:
            return False
    return True


def _refused(code, detail, *, discovered):
    return {
        "status": "refused",
        "refusal": code,
        "detail": detail,
        "template": None,
        "substitutions": None,
        "holes": [],
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": False,
        "reconstructs": False,
        "discovered": discovered,
        "certified": False,
        "type_obligations_certified": False,
    }


def _term_key(tree):
    return json.dumps(tree, separators=(",", ":"), ensure_ascii=False)


def _escapes(tree, depth):
    """A binder outside this subterm is named by a de Bruijn index below ``depth``."""
    if not isinstance(tree, list) or not tree:
        return False
    tag = tree[0]
    if tag == "v" and len(tree) >= 2 and isinstance(tree[1], int) and tree[1] < depth:
        return True
    if tag in ("pi", "lam") and len(tree) >= 4:
        return _escapes(tree[2], depth) or _escapes(tree[3], depth + 1)
    if tag == "let" and len(tree) >= 5:
        return (_escapes(tree[2], depth) or _escapes(tree[3], depth)
                or _escapes(tree[4], depth + 1))
    if tag == "proj" and len(tree) >= 4:
        return _escapes(tree[3], depth)
    for part in tree[1:]:
        if isinstance(part, list) and _escapes(part, depth):
            return True
    return False


def _hole(left, right, holes, thetas, reuse, left_to_right, right_to_left, depth,
          *, bijective_holes=False):
    if _escapes(left, depth) or _escapes(right, depth):
        raise _Refuse("capture", "substitution captures a surrounding binder")
    left_key = _term_key(left)
    right_key = _term_key(right)
    if bijective_holes:
        if left_key in left_to_right and left_to_right[left_key] != right_key:
            raise _Refuse("inconsistent-substitution",
                          "one term would map to two images")
        if right_key in right_to_left and right_to_left[right_key] != left_key:
            raise _Refuse("inconsistent-substitution",
                          "one term would map to two images")
        left_to_right[left_key] = right_key
        right_to_left[right_key] = left_key
    pair_key = left_key + "\n" + right_key
    if pair_key in reuse:
        return ["hole", reuse[pair_key]]
    name = f"h{len(holes)}"
    reuse[pair_key] = name
    holes.append({
        "name": name,
        "type": None,
        "type_obligation": "unresolved",
    })
    thetas[0][name] = left
    thetas[1][name] = right
    return ["hole", name]


def _walk(left, right, holes, thetas, reuse, left_to_right, right_to_left, depth,
          *, bijective_holes=False):
    if left == right:
        return left
    reason = _unsupported(left, right)
    if reason is not None:
        raise _Refuse("unsupported-higher-order", reason)
    left_tag = _tag(left)
    right_tag = _tag(right)
    if left_tag == right_tag == "@" and len(left) == 3 and len(right) == 3:
        if (left[1] != right[1] and _tag(left[1]) in _FIRST_ORDER
                and _tag(right[1]) in _FIRST_ORDER):
            raise _Refuse("incompatible-types",
                          "function positions differ")
        return ["@",
                _walk(left[1], right[1], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes),
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag and left_tag in ("pi", "lam"):
        return [left_tag, left[1],
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes),
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth + 1,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag == "let":
        if len(left) < 5 or len(right) < 5 or left[1] != right[1]:
            raise _Refuse("unsupported-fragment",
                          "incompatible let telescope")
        return ["let", left[1],
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes),
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes),
                _walk(left[4], right[4], holes, thetas, reuse,
                      left_to_right, right_to_left, depth + 1,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag == "proj":
        if len(left) < 4 or len(right) < 4 or left[1] != right[1] \
                or left[2] != right[2]:
            raise _Refuse("unsupported-fragment",
                          "incompatible projection")
        return ["proj", left[1], left[2],
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth,
                      bijective_holes=bijective_holes)]
    if left_tag not in _FIRST_ORDER or right_tag not in _FIRST_ORDER:
        raise _Refuse("unsupported-fragment",
                      f"tag {left_tag!r}/{right_tag!r} is outside the fragment")
    return _hole(left, right, holes, thetas, reuse, left_to_right,
                 right_to_left, depth, bijective_holes=bijective_holes)


def anti_unify(left, right, *, bijective_holes=False):
    """Propose one template and two substitutions, or a refusal.

    The same ordered mismatch in compatible contexts reuses one hole.
    Distinct ordered mismatches get distinct holes by default, so a
    repeated term on one side may map to different images through
    different holes; ``bijective_holes=True`` restores the strict
    one-term/one-image guard in both directions.
    Every hole carries an unresolved type obligation, so the proposal
    is not a certified result. Each substitution is checked by
    rebuilding the expression it came from.
    """
    holes = []
    thetas = [{}, {}]
    try:
        template = _walk(left, right, holes, thetas, {}, {}, {}, 0,
                         bijective_holes=bijective_holes)
    except _Refuse as exc:
        return _refused(exc.code, exc.detail, discovered=True)
    substitutions = [dict(thetas[0]), dict(thetas[1])]
    if not _reconstructs(template, substitutions, [left, right]):
        return _refused(
            "reconstruction-failed",
            "substitution did not reconstruct the original expression",
            discovered=True)
    return {
        "status": "proposed",
        "refusal": None,
        "detail": "",
        "template": template,
        "substitutions": substitutions,
        "holes": holes,
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": relation_is_unconditional_symmetric(
            "shared statement schema"),
        "reconstructs": True,
        "discovered": True,
        "certified": False,
        "type_obligations_certified": False,
    }


def supplied_generator_control(template, substitutions, originals):
    """Accept a generator the caller supplied.

    This does not search for a generator. Reconstruction is computed
    from ``substitute``.
    """
    if not _reconstructs(template, substitutions, originals):
        return _refused(
            "reconstruction-failed",
            "supplied substitution did not reconstruct the original",
            discovered=False)
    return {
        "status": "accepted",
        "refusal": None,
        "detail": "",
        "template": template,
        "substitutions": [dict(theta) for theta in substitutions],
        "holes": [],
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": relation_is_unconditional_symmetric(
            "shared statement schema"),
        "reconstructs": True,
        "discovered": False,
    }

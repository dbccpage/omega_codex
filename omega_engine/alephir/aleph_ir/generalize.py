"""Narrow first-order anti-unification for statement trees.

A proposed template is a shared statement schema: not a proof
generalization, not an unconditional symmetric edge, and not claimed
least general (composite/binder/projection-metadata mismatches refuse
rather than hole; context-keyed hole reuse can allocate more holes
than plain Plotkin anti-unification). ``reconstructs`` is syntactic
tree equality under substitution only -- not typed elaboration,
definitional equality, or a discharged hole type obligation.
AuthorityEffect: None.
"""
from __future__ import annotations

import copy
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
# Well-formed IR tags that this fragment does not generalize over.
_OUTSIDE_FRAGMENT = frozenset({"fvar", "mvar", "invalid"})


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


def _is_int(value):
    # bool is an int subclass; ["v", True] must not alias ["v", 1].
    return isinstance(value, int) and not isinstance(value, bool)


def _valid_name(name):
    """Name metadata: a plain string or the exporter's name tree.

    The exporter emits ``None`` for anonymous and ``[parent, part]``
    with ``part`` a string or a non-negative int; some fixtures use a
    plain dotted string instead. Both spellings are metadata only.
    """
    if isinstance(name, str):
        return True
    if name is None:
        return True
    if isinstance(name, list) and len(name) == 2:
        parent, part = name
        return (_valid_name(parent)
                and (isinstance(part, str)
                     or (_is_int(part) and part >= 0)))
    return False


def _valid_level(level):
    if not isinstance(level, list) or not level:
        return False
    tag = level[0]
    if tag == "0":
        return len(level) == 1
    if tag == "s":
        return len(level) == 2 and _valid_level(level[1])
    if tag in ("max", "imax"):
        return (len(level) == 3 and _valid_level(level[1])
                and _valid_level(level[2]))
    if tag == "u":
        return len(level) == 2 and _is_int(level[1]) and level[1] >= 0
    # "param" (unnumbered universe) and "invalid" (level metavariable)
    # are unresolved, not levels this fragment may generalize over.
    return False


def _malformed(detail):
    raise _Refuse("malformed-tree", detail)


def _validate(tree, *, allow_holes=False):
    """Check tree shape against the IR encoding (see ir.py).

    Shape only: de Bruijn scope is checked where a subtree is kept or
    holed, so refusal precedence (e.g. variable-head before scope)
    stays with the walk. Raises _Refuse on malformed input and on
    well-formed tags outside this fragment.
    """
    if not isinstance(tree, list) or not tree or not isinstance(tree[0], str):
        _malformed(f"not a tagged tree: {tree!r:.80}")
    tag = tree[0]
    if tag == "hole":
        if not allow_holes:
            _malformed("pre-existing hole marker in input tree")
        if len(tree) != 2 or not isinstance(tree[1], str) or not tree[1]:
            _malformed("hole needs exactly one non-empty name")
        return
    if tag in _OUTSIDE_FRAGMENT:
        raise _Refuse("unsupported-fragment",
                      f"tag {tag!r} is outside the fragment")
    if tag == "v":
        if len(tree) != 2 or not _is_int(tree[1]) or tree[1] < 0:
            _malformed("v needs one non-negative de Bruijn index")
    elif tag == "sort":
        if len(tree) != 2 or not _valid_level(tree[1]):
            _malformed("sort needs one valid universe level")
    elif tag == "c":
        if (len(tree) != 3 or not _valid_name(tree[1])
                or not isinstance(tree[2], list)
                or not all(_valid_level(level) for level in tree[2])):
            _malformed("c needs a name and a list of universe levels")
    elif tag == "nat":
        if len(tree) != 2 or not _is_int(tree[1]) or tree[1] < 0:
            _malformed("nat needs one non-negative integer")
    elif tag == "str":
        if len(tree) != 2 or not isinstance(tree[1], str):
            _malformed("str needs one string")
    elif tag == "@":
        if len(tree) != 3:
            _malformed("@ needs a function and an argument")
        _validate(tree[1], allow_holes=allow_holes)
        _validate(tree[2], allow_holes=allow_holes)
    elif tag in ("pi", "lam"):
        # binder_kind is the exporter's BinderInfo code, 0..3.
        if len(tree) != 4 or not _is_int(tree[1]) or not 0 <= tree[1] <= 3:
            _malformed(f"{tag} needs a binder kind in 0..3, domain, body")
        _validate(tree[2], allow_holes=allow_holes)
        _validate(tree[3], allow_holes=allow_holes)
    elif tag == "let":
        if len(tree) != 5 or not isinstance(tree[1], bool):
            _malformed("let needs a nondep flag, domain, value, body")
        _validate(tree[2], allow_holes=allow_holes)
        _validate(tree[3], allow_holes=allow_holes)
        _validate(tree[4], allow_holes=allow_holes)
    elif tag == "proj":
        if (len(tree) != 4 or not _valid_name(tree[1])
                or not _is_int(tree[2]) or tree[2] < 0):
            _malformed("proj needs a name, non-negative index, and term")
        _validate(tree[3], allow_holes=allow_holes)
    else:
        _malformed(f"unknown tag {tag!r}")


def _has_out_of_scope(tree, depth, internal=0):
    """True if a de Bruijn index escapes the binders around ``tree``.

    ``depth`` counts binders surrounding the subtree; ``internal``
    counts binders inside it on the path to each variable. The let
    domain and value sit outside the let binder; only the body is
    under it. Assumes _validate passed.
    """
    tag = tree[0]
    if tag == "v":
        return tree[1] >= depth + internal
    if tag == "@":
        return (_has_out_of_scope(tree[1], depth, internal)
                or _has_out_of_scope(tree[2], depth, internal))
    if tag in ("pi", "lam"):
        return (_has_out_of_scope(tree[2], depth, internal)
                or _has_out_of_scope(tree[3], depth, internal + 1))
    if tag == "let":
        return (_has_out_of_scope(tree[2], depth, internal)
                or _has_out_of_scope(tree[3], depth, internal)
                or _has_out_of_scope(tree[4], depth, internal + 1))
    if tag == "proj":
        return _has_out_of_scope(tree[3], depth, internal)
    return False


def _free_var_refusal(tree, depth, internal=0):
    """Refusal code if ``tree`` as a substitution image is not closed.

    A free variable of the image (index at or above the image's own
    binder depth) either names a binder surrounding the hole, which
    the substitution would capture, or escapes past every surrounding
    binder. Either way the image is not a closed term that can be
    stored once and substituted at the hole.
    """
    tag = tree[0]
    if tag == "v":
        if tree[1] < internal:
            return None
        return "capture" if tree[1] - internal < depth else "out-of-scope"
    if tag == "@":
        children = ((tree[1], internal), (tree[2], internal))
    elif tag in ("pi", "lam"):
        children = ((tree[2], internal), (tree[3], internal + 1))
    elif tag == "let":
        children = ((tree[2], internal), (tree[3], internal),
                    (tree[4], internal + 1))
    elif tag == "proj":
        children = ((tree[3], internal),)
    else:
        return None
    for child, child_internal in children:
        refusal = _free_var_refusal(child, depth, child_internal)
        if refusal is not None:
            return refusal
    return None


def _binder(tree):
    return _tag(tree) in ("pi", "lam")


def _variable_head(tree):
    """An application whose head is a bound variable is higher-order here."""
    node = tree
    if _tag(node) != "@":
        return False
    while _tag(node) == "@" and len(node) >= 2:
        node = node[1]
    return _tag(node) == "v"


def _has_variable_head(tree):
    if _variable_head(tree):
        return True
    tag = tree[0]
    if tag == "@":
        return _has_variable_head(tree[1]) or _has_variable_head(tree[2])
    if tag in ("pi", "lam"):
        return _has_variable_head(tree[2]) or _has_variable_head(tree[3])
    if tag == "let":
        return (_has_variable_head(tree[2]) or _has_variable_head(tree[3])
                or _has_variable_head(tree[4]))
    if tag == "proj":
        return _has_variable_head(tree[3])
    return False


def _unsupported(left, right):
    if _variable_head(left) or _variable_head(right):
        return "variable in head position"
    left_binder = _binder(left)
    right_binder = _binder(right)
    if left_binder or right_binder:
        if _tag(left) != _tag(right):
            return "incompatible binders"
        if len(left) != 4 or len(right) != 4 or left[1] != right[1]:
            return "incompatible binder telescope"
    return None


def substitute(template, theta):
    """Replace holes, returning a fresh tree (no aliasing of inputs).

    Only child positions are traversed; name/level/index metadata is
    carried through untouched (a ``["hole", name]``-shaped name tree
    in metadata is a name, not a hole). Malformed composite/hole
    shapes raise ``ValueError`` instead of silently leaving a hole
    unsubstituted; an unknown hole name raises ``KeyError``.
    """
    if not isinstance(template, list) or not template \
            or not isinstance(template[0], str):
        raise ValueError(f"malformed template: {template!r:.80}")
    tag = template[0]
    if tag == "hole":
        if len(template) != 2 or not isinstance(template[1], str) \
                or not template[1]:
            raise ValueError("malformed hole")
        if template[1] not in theta:
            raise KeyError(template[1])
        return copy.deepcopy(theta[template[1]])
    arity = {"@": 3, "pi": 4, "lam": 4, "let": 5, "proj": 4}.get(tag)
    if arity is not None:
        if len(template) != arity:
            raise ValueError(f"malformed {tag}: arity {len(template)}")
        children = {"@": (1, 2), "pi": (2, 3), "lam": (2, 3),
                    "let": (2, 3, 4), "proj": (3,)}[tag]
        out = copy.deepcopy(template)
        for i in children:
            out[i] = substitute(template[i], theta)
        return out
    if tag in _FIRST_ORDER:
        return copy.deepcopy(template)
    raise ValueError(f"unknown template tag {tag!r}")


def _reconstructs(template, substitutions, originals):
    try:
        if len(substitutions) != len(originals) or not originals:
            return False
        for theta, original in zip(substitutions, originals):
            if substitute(template, theta) != original:
                return False
    except (KeyError, TypeError, ValueError, RecursionError):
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


def _hole(left, right, holes, thetas, reuse, left_to_right, right_to_left,
          depth, context, *, bijective_holes=False):
    for side in (left, right):
        refusal = _free_var_refusal(side, depth)
        if refusal == "capture":
            raise _Refuse("capture",
                          "substitution captures a surrounding binder")
        if refusal == "out-of-scope":
            raise _Refuse("out-of-scope",
                          "de Bruijn index escapes every surrounding binder")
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
    # Reuse is keyed by context as well as by the ordered pair: the
    # same mismatch under a different binder telescope, in a let
    # value rather than its body, or inside a different projection
    # is a different hole with its own type obligation, not one hole
    # conflated across incompatible contexts. Application position
    # alone does not split a hole.
    pair_key = _term_key([context, left, right])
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


def _walk(left, right, holes, thetas, reuse, left_to_right, right_to_left,
          depth, context, *, bijective_holes=False):
    # Unsupported shapes refuse even when both sides are identical:
    # an exact copy of a variable-headed application is still outside
    # the fragment, not a proposed schema.
    reason = _unsupported(left, right)
    if reason is not None:
        raise _Refuse("unsupported-higher-order", reason)
    if left == right:
        if _has_variable_head(left):
            raise _Refuse("unsupported-higher-order",
                          "variable in head position")
        if _has_out_of_scope(left, depth):
            raise _Refuse("out-of-scope",
                          "de Bruijn index escapes every surrounding binder")
        return left
    left_tag = _tag(left)
    right_tag = _tag(right)
    if left_tag == right_tag == "@":
        if (left[1] != right[1] and _tag(left[1]) in _FIRST_ORDER
                and _tag(right[1]) in _FIRST_ORDER):
            raise _Refuse("incompatible-types",
                          "function positions differ")
        return ["@",
                _walk(left[1], right[1], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, context,
                      bijective_holes=bijective_holes),
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, context,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag and left_tag in ("pi", "lam"):
        dom_context = context + [[left_tag + "-dom", left[1]]]
        body_context = context + [[left_tag, left[1], left[2], right[2]]]
        return [left_tag, left[1],
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, dom_context,
                      bijective_holes=bijective_holes),
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth + 1, body_context,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag == "let":
        if left[1] != right[1]:
            raise _Refuse("unsupported-fragment",
                          "incompatible let telescope")
        dom_context = context + [["let-dom", left[1]]]
        val_context = context + [["let-val", left[1], left[2], right[2]]]
        body_context = context + [["let", left[1], left[2], right[2],
                                   left[3], right[3]]]
        return ["let", left[1],
                _walk(left[2], right[2], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, dom_context,
                      bijective_holes=bijective_holes),
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, val_context,
                      bijective_holes=bijective_holes),
                _walk(left[4], right[4], holes, thetas, reuse,
                      left_to_right, right_to_left, depth + 1, body_context,
                      bijective_holes=bijective_holes)]
    if left_tag == right_tag == "proj":
        if left[1] != right[1] or left[2] != right[2]:
            raise _Refuse("unsupported-fragment",
                          "incompatible projection")
        proj_context = context + [["proj", left[1], left[2]]]
        return ["proj", left[1], left[2],
                _walk(left[3], right[3], holes, thetas, reuse,
                      left_to_right, right_to_left, depth, proj_context,
                      bijective_holes=bijective_holes)]
    if left_tag not in _FIRST_ORDER or right_tag not in _FIRST_ORDER:
        raise _Refuse("unsupported-fragment",
                      f"tag {left_tag!r}/{right_tag!r} is outside the fragment")
    return _hole(left, right, holes, thetas, reuse, left_to_right,
                 right_to_left, depth, context,
                 bijective_holes=bijective_holes)


def anti_unify(left, right, *, bijective_holes=False):
    """Propose one template and two substitutions, or a refusal.

    Inputs must be well-formed, closed trees in this fragment;
    malformed shapes and de Bruijn indices escaping every surrounding
    binder refuse instead of reconstructing. The same ordered
    mismatch in the same binder/projection context reuses one hole;
    the same mismatch in an incompatible context gets its own hole.
    Distinct ordered mismatches get distinct holes by default, so a
    repeated term on one side may map to different images through
    different holes; ``bijective_holes=True`` restores the strict
    one-term/one-image guard in both directions. Hole names are
    allocated in deterministic left-to-right traversal order
    (domain before body, let domain/value before body).

    Not a least-general claim (see module docstring). Every hole
    carries an unresolved type obligation; ``reconstructs`` checks
    syntactic rebuilding only, not typed elaboration. Returned
    template/substitutions are copies, unaliased from the inputs.
    """
    holes = []
    thetas = [{}, {}]
    try:
        _validate(left)
        _validate(right)
        template = _walk(left, right, holes, thetas, {}, {}, {}, 0, [],
                         bijective_holes=bijective_holes)
    except _Refuse as exc:
        return _refused(exc.code, exc.detail, discovered=True)
    except RecursionError:
        return _refused("malformed-tree",
                        "tree is nested too deeply to check",
                        discovered=True)
    substitutions = [copy.deepcopy(thetas[0]), copy.deepcopy(thetas[1])]
    template = copy.deepcopy(template)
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


def _hole_occurrences(template, depth=0):
    """(name, surrounding binder depth) per hole, traversal order."""
    tag = template[0]
    if tag == "hole":
        return [(template[1], depth)]
    if tag == "@":
        return (_hole_occurrences(template[1], depth)
                + _hole_occurrences(template[2], depth))
    if tag in ("pi", "lam"):
        return (_hole_occurrences(template[2], depth)
                + _hole_occurrences(template[3], depth + 1))
    if tag == "let":
        return (_hole_occurrences(template[2], depth)
                + _hole_occurrences(template[3], depth)
                + _hole_occurrences(template[4], depth + 1))
    if tag == "proj":
        return _hole_occurrences(template[3], depth)
    return []


def supplied_generator_control(template, substitutions, originals):
    """Accept a generator the caller supplied.

    This does not search for a generator. The template, substitutions,
    and originals must be well-formed and closed, every hole must be
    substituted by a closed term at each of its occurrence depths (no
    capture, no escaping index, no variable-headed application in
    template, images, or originals), and reconstruction is computed
    from ``substitute``. Syntactic reconstruction only, not typed
    elaboration. Malformed/out-of-scope input refuses.
    """
    try:
        if (not isinstance(substitutions, (list, tuple))
                or not isinstance(originals, (list, tuple))
                or len(originals) < 2
                or len(substitutions) != len(originals)):
            raise _Refuse("malformed-tree",
                          "need one substitution per original, at least two")
        _validate(template, allow_holes=True)
        if _has_variable_head(template):
            raise _Refuse("unsupported-higher-order",
                          "variable in head position")
        if _has_out_of_scope(template, 0):
            raise _Refuse("out-of-scope",
                          "de Bruijn index escapes every surrounding binder")
        for original in originals:
            _validate(original)
            if _has_variable_head(original):
                raise _Refuse("unsupported-higher-order",
                              "variable in head position")
            if _has_out_of_scope(original, 0):
                raise _Refuse(
                    "out-of-scope",
                    "de Bruijn index escapes every surrounding binder")
        occurrences = _hole_occurrences(template)
        hole_names = []
        for name, _depth in occurrences:
            if name not in hole_names:
                hole_names.append(name)
        for theta in substitutions:
            if not isinstance(theta, dict):
                raise _Refuse("malformed-tree",
                              "each substitution must be a mapping")
            if set(theta) != set(hole_names):
                raise _Refuse(
                    "malformed-tree",
                    "substitution must name exactly the template holes")
            for value in theta.values():
                _validate(value)
                if _has_variable_head(value):
                    raise _Refuse("unsupported-higher-order",
                                  "variable in head position")
            for name, depth in occurrences:
                refusal = _free_var_refusal(theta[name], depth)
                if refusal == "capture":
                    raise _Refuse(
                        "capture",
                        "substitution captures a surrounding binder")
                if refusal == "out-of-scope":
                    raise _Refuse(
                        "out-of-scope",
                        "de Bruijn index escapes every surrounding binder")
    except _Refuse as exc:
        return _refused(exc.code, exc.detail, discovered=False)
    except RecursionError:
        return _refused("malformed-tree",
                        "tree is nested too deeply to check",
                        discovered=False)
    if not _reconstructs(template, substitutions, originals):
        return _refused(
            "reconstruction-failed",
            "supplied substitution did not reconstruct the original",
            discovered=False)
    return {
        "status": "accepted",
        "refusal": None,
        "detail": "",
        "template": copy.deepcopy(template),
        "substitutions": [copy.deepcopy(dict(theta))
                          for theta in substitutions],
        "holes": [{"name": name, "type": None,
                   "type_obligation": "unresolved"}
                  for name in hole_names],
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": relation_is_unconditional_symmetric(
            "shared statement schema"),
        "reconstructs": True,
        "discovered": False,
        "certified": False,
        "type_obligations_certified": False,
    }

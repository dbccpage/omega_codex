"""Finite obstruction search for a proposed report (MUSE-IR-001 slice 4).

AuthorityEffect: None.  Given a finite carrier ``X`` and a report
``N : X -> R``, look for ``x, y`` merged by ``N`` (``N x = N y``) but separated
by a protected demand (spec section 3 step 5).  The first reproducible
counterexample per demand class is stored with its witness data; a passing
search claims only the scope of its enumeration, which is recorded.

Demand classes:

- ``classification``: a comparison ``E`` with ``not E x y`` on a merged pair
  (the merged direction of ``N x = N y <-> E x y``; the reverse direction is
  out of scope here and noted as such).
- ``protected-observation``: a readout ``q`` with ``q x != q y``.  Equivalently
  no decoder ``d`` with ``d (N x) = q x`` exists on the finite carrier.
- ``reconstruction``: the same test for the reconstruction target.
- ``transformation``: a permitted total ``T : X -> X`` with
  ``N (T x) != N (T y)`` -- adequacy on starting data does not suffice.
- ``composition``: a total ``star : X x X -> X`` and a context ``z`` with
  ``N (x star z) != N (y star z)`` or ``N (z star x) != N (z star y)``.
  The one-sided context form is complete for the combine demand
  ``m (N x, N y) = N (x star y)``: if ``N (x star y) != N (x' star y')``
  with ``N x = N x'`` and ``N y = N y'``, then one of the two context
  comparisons at ``y`` / ``x'`` already differs.
- ``lawful-response``: lawful-response sets ``S(x)`` whose *joint*
  intersection over a whole fiber ``N^-1(r)`` is empty.  Pair tests suffice
  for single-valued disagreements but can miss three-way failure, so the
  fiber test is joint; the witness is a greedily minimised subfamily with
  empty intersection, with pairwise-intersection status recorded.

Deterministic order: pairs in carrier order (``i < j``), demands in declared
order within a class; fibers by first member.  "First" means first in that
order.  All functions must be total on ``X`` (transformations and composition
must land back in ``X``); partial or ill-typed inputs are rejected, never
silently completed.
"""
from __future__ import annotations

import itertools
import json
from dataclasses import dataclass, field


def _jsonable(value):
    if isinstance(value, tuple):
        return [_jsonable(v) for v in value]
    if isinstance(value, (set, frozenset)):
        return [_jsonable(v) for v in sorted(value, key=repr)]
    if isinstance(value, dict):
        return {(k if isinstance(k, str) else repr(k)): _jsonable(v)
                for k, v in value.items()}
    if isinstance(value, list):
        return [_jsonable(v) for v in value]
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    return repr(value)


def _carrier(X):
    X = list(X)
    seen = set()
    for x in X:
        try:
            hash(x)
        except TypeError:
            raise ValueError(f"carrier element not hashable: {x!r}") from None
        if x in seen:
            raise ValueError(f"duplicate carrier element: {x!r}")
        seen.add(x)
    return X


def _total_function(X, fn, what, codomain=None):
    """Normalise a mapping/callable to a dict total on X.

    ``codomain`` (a set) additionally requires every value to lie in it.
    """
    if hasattr(fn, "items"):
        table = dict(fn.items())
        missing = [x for x in X if x not in table]
        extra = [k for k in table if k not in set(X)]
        if missing:
            raise ValueError(f"{what} is partial; missing {missing!r}")
        if extra:
            raise ValueError(f"{what} has keys outside the carrier: {extra!r}")
    elif callable(fn):
        table = {x: fn(x) for x in X}
    else:
        raise ValueError(f"{what} must be a mapping or callable")
    for x, value in table.items():
        try:
            hash(value)
        except TypeError:
            raise ValueError(f"{what}({x!r}) not hashable: {value!r}") from None
        if codomain is not None and value not in codomain:
            raise ValueError(
                f"{what}({x!r}) = {value!r} lies outside the carrier; "
                "transformations must be total on X")
    return table


@dataclass
class ObstructionResult:
    counterexamples: list          # first per demand class, witness dicts
    demands_checked: list          # per-demand pass/fail summary
    scope: dict                    # enumeration sizes + scope statement

    @property
    def obstructed(self):
        return bool(self.counterexamples)

    def by_class(self, demand_class):
        return next((c for c in self.counterexamples
                     if c["demand_class"] == demand_class), None)

    def as_dict(self):
        return _jsonable({
            "counterexamples": self.counterexamples,
            "demands_checked": self.demands_checked,
            "scope": self.scope,
        })

    def to_json(self):
        return json.dumps(self.as_dict(), indent=2, ensure_ascii=False) + "\n"


def find_obstructions(X, report, *, protected=None, reconstruction=None,
                      transformations=None, composition=None,
                      lawful_responses=None, comparison=None):
    """Search merged pairs / fibers for separation by each demand class.

    ``protected`` / ``transformations``: ``{name: mapping-or-callable}``.
    ``reconstruction``: ``(name, fn)`` or a one-entry dict.  ``composition``:
    ``(name, star)`` where ``star`` is a callable ``(x, y) -> z`` or a
    mapping keyed by ``(x, y)``.  ``lawful_responses``: mapping/callable
    ``x -> iterable of lawful responses``.  ``comparison``: ``(name, E)``
    with ``E`` a callable ``(x, y) -> bool`` or a set of related pairs.
    """
    X = _carrier(X)
    X_set = set(X)
    N = _total_function(X, report, "report")
    protected = {name: _total_function(X, fn, f"protected observation {name!r}")
                 for name, fn in (protected or {}).items()}
    transformations = {
        name: _total_function(X, fn, f"transformation {name!r}", codomain=X_set)
        for name, fn in (transformations or {}).items()}

    recon_name = recon = None
    if reconstruction is not None:
        if hasattr(reconstruction, "items"):
            [(recon_name, recon_fn)] = list(reconstruction.items())
        else:
            recon_name, recon_fn = reconstruction
        recon = _total_function(X, recon_fn, f"reconstruction target {recon_name!r}")

    comp_name = star = None
    if composition is not None:
        comp_name, star_fn = composition
        if hasattr(star_fn, "items"):
            table = dict(star_fn.items())
            star = {}
            for a in X:
                for b in X:
                    if (a, b) not in table:
                        raise ValueError(
                            f"composition {comp_name!r} is partial; "
                            f"missing {(a, b)!r}")
                    star[(a, b)] = table[(a, b)]
        elif callable(star_fn):
            star = {(a, b): star_fn(a, b) for a in X for b in X}
        else:
            raise ValueError("composition must be a mapping or callable")
        for pair, value in star.items():
            if value not in X_set:
                raise ValueError(
                    f"composition {comp_name!r}{pair!r} = {value!r} lies "
                    "outside the carrier")

    lawful = None
    if lawful_responses is not None:
        if hasattr(lawful_responses, "items"):
            missing = [x for x in X if x not in lawful_responses]
            extra = [k for k in lawful_responses if k not in X_set]
            if missing:
                raise ValueError(f"lawful responses partial; missing {missing!r}")
            if extra:
                raise ValueError(
                    f"lawful responses have keys outside the carrier: {extra!r}")
            raw = {x: lawful_responses[x] for x in X}
        elif callable(lawful_responses):
            raw = {x: lawful_responses(x) for x in X}
        else:
            raise ValueError("lawful_responses must be a mapping or callable")
        lawful = {x: frozenset(raw[x]) for x in X}

    comp_E_name = related = None
    if comparison is not None:
        comp_E_name, E = comparison
        if callable(E):
            related = {(a, b) for a in X for b in X if E(a, b)}
        else:
            related = set(E)

    fibers = {}
    for x in X:
        fibers.setdefault(N[x], []).append(x)
    merged_pairs = [(x, y) for i, x in enumerate(X) for y in X[i + 1:]
                    if N[x] == N[y]]

    checks = {"merged_pairs": len(merged_pairs), "fibers": len(fibers)}
    found = {}       # demand_class -> counterexample (first only)
    demand_status = {}  # (class, name) -> bool obstructed

    def record(demand_class, name, witness):
        demand_status[(demand_class, name)] = True
        if demand_class not in found:
            found[demand_class] = {
                "demand_class": demand_class, "demand_name": name,
                "witness": witness}

    # Pair demands, pair-major order.
    pair_checks = 0
    for x, y in merged_pairs:
        base = {"x": x, "y": y, "report": N[x]}
        if related is not None:
            pair_checks += 1
            if (x, y) not in related:
                record("classification", comp_E_name,
                       {**base, "related": False})
        for name, q in protected.items():
            pair_checks += 1
            if q[x] != q[y]:
                record("protected-observation", name,
                       {**base, "q_x": q[x], "q_y": q[y],
                        "decoder_consequence":
                            "no decoder d with d(N(x)) = q(x) on this carrier"})
        if recon is not None:
            pair_checks += 1
            if recon[x] != recon[y]:
                record("reconstruction", recon_name,
                       {**base, "target_x": recon[x], "target_y": recon[y],
                        "decoder_consequence":
                            "no decoder d with d(N(x)) = target(x) on this carrier"})
        for name, T in transformations.items():
            pair_checks += 1
            if N[T[x]] != N[T[y]]:
                record("transformation", name,
                       {**base, "T_x": T[x], "T_y": T[y],
                        "report_T_x": N[T[x]], "report_T_y": N[T[y]]})
        if star is not None:
            for z in X:
                pair_checks += 2
                if N[star[(x, z)]] != N[star[(y, z)]]:
                    record("composition", comp_name,
                           {**base, "context": z, "side": "right",
                            "x_star_context": star[(x, z)],
                            "y_star_context": star[(y, z)],
                            "report_x_star": N[star[(x, z)]],
                            "report_y_star": N[star[(y, z)]],
                            "decoder_consequence":
                                "no combine map m with m(N(x), N(z)) = "
                                "N(x star z) on this carrier"})
                    break
                if N[star[(z, x)]] != N[star[(z, y)]]:
                    record("composition", comp_name,
                           {**base, "context": z, "side": "left",
                            "context_star_x": star[(z, x)],
                            "context_star_y": star[(z, y)],
                            "report_x_star": N[star[(z, x)]],
                            "report_y_star": N[star[(z, y)]],
                            "decoder_consequence":
                                "no combine map m with m(N(z), N(x)) = "
                                "N(z star x) on this carrier"})
                    break
    checks["pair_demand_checks"] = pair_checks

    # Lawful-response joint intersection, fiber by fiber.
    fiber_checks = 0
    if lawful is not None:
        for report_value, members in fibers.items():
            fiber_checks += 1
            joint = set.intersection(*(set(lawful[m]) for m in members)) \
                if members else set()
            if joint:
                continue
            # Greedy minimisation: drop members while the intersection of
            # the rest stays empty.  Deterministic in carrier order.
            witness_members = list(members)
            for m in list(witness_members):
                rest = [w for w in witness_members if w != m]
                if rest and not set.intersection(*(set(lawful[w]) for w in rest)):
                    witness_members = rest
            pairwise = all(
                lawful[a] & lawful[b]
                for i, a in enumerate(witness_members)
                for b in witness_members[i + 1:])
            record("lawful-response", "lawful_responses", {
                "report": report_value,
                "fiber": list(members),
                "witness_members": witness_members,
                "lawful_sets": {repr(m): sorted(lawful[m], key=repr)
                                for m in witness_members},
                "joint_intersection": [],
                "pairwise_intersections_nonempty": pairwise,
                "note": ("joint intersection over the fiber is empty; no "
                         "single lawful response serves every member"
                         + ("; pairwise intersections are all nonempty, so "
                            "pair tests miss this failure" if pairwise else "")),
            })
    checks["fiber_checks"] = fiber_checks

    declared = ([("classification", comp_E_name)] if related is not None else []) \
        + [("protected-observation", n) for n in protected] \
        + ([("reconstruction", recon_name)] if recon is not None else []) \
        + [("transformation", n) for n in transformations] \
        + ([("composition", comp_name)] if star is not None else []) \
        + ([("lawful-response", "lawful_responses")] if lawful is not None else [])
    demands_checked = [{
        "demand_class": cls, "demand_name": name,
        "obstructed": bool(demand_status.get((cls, name))),
    } for cls, name in declared]

    scope = {
        "carrier_size": len(X),
        "fibers": {repr(r): list(members) for r, members in fibers.items()},
        "enumeration": checks,
        "finite_search_scope": (
            f"exhaustive over {len(merged_pairs)} merged pair(s) in a "
            f"carrier of {len(X)} element(s) and {fiber_checks} fiber "
            "joint-intersection check(s); a pass establishes the demands "
            "only on this enumeration, not beyond it"),
        "out_of_scope": [
            "classification reverse direction (E x y but N x != N y)",
            "elements, transformations, and contexts outside the carrier",
        ],
    }
    # Stable class order as declared, not discovery order.
    ordered = []
    for cls, _name in declared:
        if cls in found and found[cls] not in ordered:
            ordered.append(found[cls])
    return ObstructionResult(counterexamples=ordered,
                             demands_checked=demands_checked, scope=scope)


# --------------------------------------------------------------------------
# LLR partition-word append example (spec section 2 concrete test)
# --------------------------------------------------------------------------

def partition_word(values):
    """First-occurrence labelling: [7] -> (0,), [8, 7] -> (0, 1)."""
    labels = {}
    word = []
    for value in values:
        if value not in labels:
            labels[value] = len(labels)
        word.append(labels[value])
    return tuple(word)


def exhaustive_function_check(cases, codomain, cap=1_000_000):
    """Enumerate every function domain -> codomain; count those meeting cases.

    ``cases`` is a list of ``(input, required_output)`` pairs.  Returns the
    enumeration size and the number of satisfying functions.  Raises if the
    function space exceeds ``cap`` -- an exhaustive claim must actually
    enumerate.
    """
    domain = []
    for inp, _out in cases:
        if inp not in domain:
            domain.append(inp)
    codomain = list(codomain)
    total = len(codomain) ** len(domain)
    if total > cap:
        raise ValueError(
            f"function space {len(codomain)}^{len(domain)} = {total} "
            f"exceeds exhaustive cap {cap}")
    satisfying = 0
    for outputs in itertools.product(codomain, repeat=len(domain)):
        table = dict(zip(domain, outputs))
        if all(table[inp] == out for inp, out in cases):
            satisfying += 1
    return {"domain": domain, "codomain": codomain,
            "functions_enumerated": total, "functions_satisfying": satisfying}


def llr_append_example(labels=(7, 8), append_label=7):
    """The [7]/[8] append obstruction, as a finite reproducible record.

    Words of ``[7]`` and ``[8]`` are both ``[0]``; after appending ``7`` they
    become ``[0, 0]`` and ``[0, 1]``.  Hence no append decoder on words alone
    exists: exhaustive enumeration over all word functions on the finite set
    of words involved finds none satisfying both requirements.
    """
    sequences = [(label,) for label in labels]
    words = {seq: partition_word(seq) for seq in sequences}
    after = {seq: partition_word(seq + (append_label,)) for seq in sequences}
    merged = len(set(words.values())) == 1
    separated = len(set(after.values())) == len(sequences)

    word_set = sorted(set(words.values()) | set(after.values()))
    # A word-level append decoder is a function (word, appended label) -> word.
    cases = [((words[seq], append_label), after[seq]) for seq in sequences]
    decoder_domain = [(w, label) for w in word_set for label in labels]
    # Enumerate over the full finite domain, not just constrained inputs:
    total = len(word_set) ** len(decoder_domain)
    satisfying = 0
    for outputs in itertools.product(word_set, repeat=len(decoder_domain)):
        table = dict(zip(decoder_domain, outputs))
        if all(table[inp] == out for inp, out in cases):
            satisfying += 1

    obstruction = find_obstructions(
        sequences, words,
        protected={f"word_after_append_{append_label}": after})
    return {
        "sequences": [list(s) for s in sequences],
        "partition_words": {repr(list(s)): list(words[s]) for s in sequences},
        "append_label": append_label,
        "words_after_append": {repr(list(s)): list(after[s]) for s in sequences},
        "merged_by_word": merged,
        "separated_after_append": separated,
        "append_decoder_on_words_alone": {
            "exists": satisfying > 0,
            "domain": [[list(w), label] for w, label in decoder_domain],
            "codomain_words": [list(w) for w in word_set],
            "functions_enumerated": total,
            "functions_satisfying": satisfying,
            "required": [[[list(inp[0]), inp[1]], list(out)]
                         for inp, out in cases],
            "note": ("same decoder input "
                     f"({list(words[sequences[0]])}, {append_label}) would "
                     "need two different outputs"
                     if merged and separated else ""),
        },
        "obstruction": obstruction.as_dict(),
        "scope": ("finite example over the listed sequences/words only; the "
                  "general injectivity requirement for every singleton "
                  "append is the existing Aleph theorem, not reproved here"),
    }


def find_obstructions_result(*args, **kwargs):
    """ROP wrapper returning `Result[ObstructionResult, DomainError]`."""
    from ..domain.rop import DomainError, Err, Ok

    try:
        return Ok(find_obstructions(*args, **kwargs))
    except (TypeError, ValueError, KeyError) as exc:
        return Err(DomainError(code="invalid-obstruction-input", detail=str(exc), failure_class="F04"))

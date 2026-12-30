"""Exact integer checker for the three-vertex cochain obstruction.

The triangle is the complex already used by
``fm/lean/Math/AlgebraicTopology/FiniteCochain.lean``. Vertex potentials,
edge differences, and the cycle residual are integers. A local lift is a
potential for one edge. A global potential is one triple whose differences
reproduce every edge. AuthorityEffect: None.
"""

from __future__ import annotations

from aleph_ir.domain.lift_forget import fiber_of_report, lift_decision
from aleph_ir.domain.llr_oracle import canonical, decode, property_results


REFERENCE_VALUES = (7, 9, 7)
REFERENCE = ([1, 0, 1], [9, 7])

CANDIDATES = (
    (([0, 1, 0], [7, 9]), "alternate_order_that_decodes"),
    (([1, 0, 1], [7, 9]), "reference_word_with_reversed_dictionary"),
    (([1, 0, 1], [9, 7, 42]), "unused_dictionary_slot"),
    (([2, 0, 2], [9, 42, 7]), "unused_slot_and_shifted_index"),
    (([2, 0, 2], [9, 7]), "index_outside_dictionary"),
    (([1, 0], [9, 7]), "dropped_final_occurrence"),
    (([1, 0, 1, 0], [9, 7]), "extra_occurrence"),
)


def d0(potential):
    v0, v1, v2 = potential
    return (v1 - v0, v2 - v1, v0 - v2)


def d1(edges):
    return edges[0] + edges[1] + edges[2]


def local_lifts(edges):
    """One potential pair per edge. The pairs need not agree on a vertex."""
    return tuple((0, edge) for edge in edges)


def global_potential(edges):
    """Return one potential when the residual is zero, else None."""
    if d1(edges) != 0:
        return None
    return (0, edges[0], edges[0] + edges[1])


def classify_candidate(word, dictionary, values=REFERENCE_VALUES):
    reasons = []
    if (word, dictionary) == REFERENCE:
        reasons.append("equal_to_reference")
    else:
        reasons.append("distinct_from_reference")
    props = property_results(word, dictionary, list(values))
    for name, ok in props.items():
        if not ok:
            reasons.append("fails_" + name)
    decoded = decode(word, dictionary)
    reasons.append("decodes" if decoded == list(values) else "does_not_decode")
    return tuple(reasons)


def cochain_report(edges):
    lifts = local_lifts(edges)
    potential = global_potential(edges)
    return {
        "edges": edges,
        "local_lifts": lifts,
        "every_edge_has_a_local_lift": all(
            head - tail == edge for (tail, head), edge in zip(lifts, edges)
        ),
        "cycle_residual": d1(edges),
        "global_potential": potential,
        "global_potential_reproduces_edges": (
            potential is not None and d0(potential) == edges
        ),
    }


def anchored(tail):
    """Closing edge first, as in ``Aleph.AnchoredCycle.anchored`` for ``n = 2``."""
    first, second = tail
    return (-(first + second), first, second)


def cycle_index_translation(edges):
    """Map a cocycle's potential edges onto the anchored index order.

    ``d0(0, e01, e01 + e12)`` stores the closing edge last. ``anchored``
    stores that same closing edge first. The identity on coordinates does
    not carry one presentation onto the other.
    """
    if d1(edges) != 0:
        return None
    potential = global_potential(edges)
    by_potential = d0(potential)
    closing_first = anchored((edges[0], edges[1]))
    return {
        "potential_edges": by_potential,
        "anchored_edges": closing_first,
        "identity_index_agrees": by_potential == closing_first,
        "rotate_left_agrees": (
            (closing_first[1], closing_first[2], closing_first[0]) == by_potential
        ),
    }


def obligations_diverge():
    """Concrete rows the three presentations do not identify."""
    circulation = cochain_report((1, 1, 1))
    cocycle = cochain_report((1, 1, -2))
    literal = canonical([1, 1, 1])
    fiber = fiber_of_report((0, 1), lambda item: item, 1)
    refused_lift = lift_decision(None)
    return {
        "circulation_has_local_lifts": circulation["every_edge_has_a_local_lift"],
        "circulation_residual": circulation["cycle_residual"],
        "circulation_has_global_potential": circulation["global_potential"] is not None,
        "cocycle_potential": cocycle["global_potential"],
        "cocycle_edges": d0(cocycle["global_potential"]),
        "last_literal_of_edge_values": literal,
        "last_literal_is_not_the_residual": literal != (3, [3]),
        "singleton_fiber_outcome": fiber.outcome,
        "uncompelled_lift_performed": refused_lift.performed,
    }


def check() -> dict:
    if canonical(list(REFERENCE_VALUES)) != REFERENCE:
        raise SystemExit("reference word moved")
    classified = []
    distinct = 0
    for (word, dictionary), label in CANDIDATES:
        reasons = classify_candidate(word, dictionary)
        distinct += 1
        if "distinct_from_reference" not in reasons:
            raise SystemExit((label, reasons))
        if "equal_to_reference" in reasons:
            raise SystemExit((label, reasons))
        expected_fail = {
            "alternate_order_that_decodes": set(),
            "reference_word_with_reversed_dictionary": {"fails_decode"},
            "unused_dictionary_slot": {"fails_slots"},
            "unused_slot_and_shifted_index": {"fails_slots"},
            "index_outside_dictionary": {"fails_decode", "fails_bounds"},
            "dropped_final_occurrence": {"fails_length", "fails_decode"},
            "extra_occurrence": {"fails_length", "fails_decode"},
        }[label]
        if expected_fail - set(reasons):
            raise SystemExit((label, reasons, expected_fail))
        classified.append({"label": label, "word": word, "dictionary": dictionary,
                           "reasons": reasons})
    if distinct != 7:
        raise SystemExit(distinct)
    circulation = cochain_report((1, 1, 1))
    if not circulation["every_edge_has_a_local_lift"]:
        raise SystemExit("local lift missing")
    if circulation["global_potential"] is not None or circulation["cycle_residual"] != 3:
        raise SystemExit(circulation)
    cocycle = cochain_report((1, 1, -2))
    if cocycle["cycle_residual"] != 0 or cocycle["global_potential"] != (0, 1, 2):
        raise SystemExit(cocycle)
    if d0((0, 1, 2)) != (1, 1, -2):
        raise SystemExit("potential does not reproduce the cocycle")
    diverged = obligations_diverge()
    if not diverged["circulation_has_local_lifts"]:
        raise SystemExit(diverged)
    if diverged["circulation_has_global_potential"]:
        raise SystemExit(diverged)
    if diverged["singleton_fiber_outcome"] != "singleton":
        raise SystemExit(diverged)
    if diverged["uncompelled_lift_performed"]:
        raise SystemExit(diverged)
    if not diverged["last_literal_is_not_the_residual"]:
        raise SystemExit(diverged)
    shifted = cycle_index_translation((1, 1, -2))
    if shifted["identity_index_agrees"] or not shifted["rotate_left_agrees"]:
        raise SystemExit(shifted)
    if shifted["potential_edges"] != (1, 1, -2):
        raise SystemExit(shifted)
    if shifted["anchored_edges"] != (-2, 1, 1):
        raise SystemExit(shifted)
    if cycle_index_translation((1, 1, 1)) is not None:
        raise SystemExit("a nonzero residual is not an anchored cochain")
    return {
        "reference": REFERENCE,
        "candidates": classified,
        "distinct_from_reference": distinct,
        "circulation": circulation,
        "cocycle": {
            "edges": (1, 1, -2),
            "potential": cocycle["global_potential"],
            "residual": cocycle["cycle_residual"],
        },
        "divergence": diverged,
        "index_translation": shifted,
    }


def report_lines(report=None) -> list[str]:
    """`check()` as report lines (no I/O; the entrypoint
    `domain_reference_checks cochain` prints them)."""
    report = check() if report is None else report
    lines = [
        "mode exact-integer",
        "authority_effect none",
        f"distinct_from_reference {report['distinct_from_reference']}",
        f"circulation_residual {report['circulation']['cycle_residual']}",
        f"circulation_global_potential {report['circulation']['global_potential']}",
        f"cocycle_potential {report['cocycle']['potential']}",
    ]
    for row in report["candidates"]:
        lines.append(f"candidate {row['label']} {' '.join(row['reasons'])}")
    lines.append("RESULT pass")
    return lines

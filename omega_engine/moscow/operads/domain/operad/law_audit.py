"""Finite associativity-table checks; no authority or general-law claim."""

from __future__ import annotations

import re
from typing import Any

from .associativity_finding import AssociativityFinding
from .law_outcome import LawOutcome
from .operad_audit_error import OperadAuditError


LEFT_PATTERN = re.compile(
    r"^\(\s*(?P<theta>\S+)\s+o_(?P<i>\d+)\s+(?P<phi>\S+)\s*\)\s+o_(?P<k>\d+)\s+(?P<psi>\S+)\s*$"
)
#: `theta o_i (phi o_j psi)`
RIGHT_PATTERN = re.compile(
    r"^(?P<theta>\S+)\s+o_(?P<i>\d+)\s+\(\s*(?P<phi>\S+)\s+o_(?P<j>\d+)\s+(?P<psi>\S+)\s*\)\s*$"
)


def _parse_paths(law: dict[str, Any]) -> tuple[str, int, str, int, str]:
    """Recover `(theta, i, phi, j, psi)` from the two declared path strings.

    Both are parsed and cross-checked. A law whose two sides name different
    operations is not an associativity instance at all, and reading only one
    side would let that through.
    """
    if not isinstance(law, dict):
        raise OperadAuditError("INVALID_LAW", f"law must be a dict, got {law!r}")
    left_text, right_text = law.get("left_composite"), law.get("right_composite")
    if type(left_text) is not str:
        raise OperadAuditError("UNPARSEABLE_LEFT", repr(left_text))
    if type(right_text) is not str:
        raise OperadAuditError("UNPARSEABLE_RIGHT", repr(right_text))
    if "verified_equal_id" in law and (type(law["verified_equal_id"]) is not str or not law["verified_equal_id"].strip()):
        raise OperadAuditError("INVALID_LAW", f"verified_equal_id must be a non-empty string, got {law['verified_equal_id']!r}")
    left = LEFT_PATTERN.match(left_text)
    right = RIGHT_PATTERN.match(right_text)
    if left is None:
        raise OperadAuditError("UNPARSEABLE_LEFT", left_text)
    if right is None:
        raise OperadAuditError("UNPARSEABLE_RIGHT", right_text)

    for field in ("theta", "phi", "psi"):
        if left.group(field) != right.group(field):
            raise OperadAuditError(
                "PATHS_DISAGREE",
                f"{field}: left names {left.group(field)!r}, "
                f"right names {right.group(field)!r}",
            )
    i_left = int(left.group("i"))
    i_right = int(right.group("i"))
    if i_left != i_right:
        raise OperadAuditError(
            "PATHS_DISAGREE", f"slot i: left {i_left}, right {i_right}"
        )

    j = int(right.group("j"))
    k = int(left.group("k"))
    if k != i_left + j:
        raise OperadAuditError(
            "INDEX_SHIFT",
            f"the law asserts o_{k} on the left, but the operad axiom shifts "
            f"phi's slot to i + j = {i_left} + {j} = {i_left + j}",
        )
    return left.group("theta"), i_left, left.group("phi"), j, left.group("psi")


def composition_table(matrix: dict[str, Any]) -> dict[tuple[str, int, str], str]:
    """`(outer, slot, inner) -> composite id`, from the declared compositions."""
    if not isinstance(matrix, dict) or not isinstance(matrix.get("compositions", []), list):
        raise OperadAuditError("INVALID_MATRIX", "compositions must be a list")
    table: dict[tuple[str, int, str], str] = {}
    for entry in matrix.get("compositions", []):
        if not isinstance(entry, dict):
            raise OperadAuditError("INVALID_COMPOSITION", f"composition entry must be a dict: {entry!r}")
        outer, raw_slot, inner, comp = entry.get("outer"), entry.get("slot"), entry.get("inner"), entry.get("composite_id")
        if type(raw_slot) is not int or raw_slot < 0:
            raise OperadAuditError("INVALID_SLOT", f"slot must be non-negative int, got {raw_slot!r}")
        if not all(type(v) is str and v for v in (outer, inner, comp)):
            raise OperadAuditError("INVALID_COMPOSITION", f"composition identifiers must be non-empty strings: {entry!r}")
        key = (outer, raw_slot, inner)
        if key in table:
            raise OperadAuditError(
                "DUPLICATE_COMPOSITION",
                f"duplicate composition declaration for key {key!r} ({outer} o_{raw_slot} {inner}): {table[key]!r} vs {comp!r}",
            )
        table[key] = comp
    return table


def evaluate_law(law: dict[str, Any], table: dict[tuple[str, int, str], str]) -> AssociativityFinding:
    """Walk both association paths and compare (`UNVERIFIABLE` when an intermediate is missing)."""
    theta, i, phi, j, psi = _parse_paths(law)
    declared, lc, rc = law.get("verified_equal_id", ""), law.get("left_composite", ""), law.get("right_composite", "")
    compose = lambda outer, slot, inner: None if outer is None or inner is None else table.get((outer, slot, inner))
    left_inner = compose(theta, i, phi)
    left = compose(left_inner, i + j, psi)
    right_inner = compose(phi, j, psi)
    right = compose(theta, i, right_inner)

    if left is None or right is None:
        unregistered = []
        if left_inner is None:
            unregistered.append(f"{theta} o_{i} {phi}")
        elif left is None:
            unregistered.append(f"{left_inner} o_{i + j} {psi}")
        if right_inner is None:
            unregistered.append(f"{phi} o_{j} {psi}")
        elif right is None:
            unregistered.append(f"{theta} o_{i} {right_inner}")
        return AssociativityFinding(lc, rc, declared, LawOutcome.UNVERIFIABLE, left, right, "unregistered composition(s): " + "; ".join(unregistered))

    if left != right:
        return AssociativityFinding(lc, rc, declared, LawOutcome.REFUTED, left, right, f"paths diverge: left={left}, right={right}")
    if declared and left != declared:
        return AssociativityFinding(lc, rc, declared, LawOutcome.REFUTED, left, right, f"both paths compute {left}, but the law declares verified_equal_id={declared}")
    return AssociativityFinding(lc, rc, declared, LawOutcome.CONFIRMED, left, right, f"both paths compute {left}")


__all__ = [
    "AssociativityFinding",
    "LEFT_PATTERN",
    "LawOutcome",
    "OperadAuditError",
    "RIGHT_PATTERN",
    "_parse_paths",
    "composition_table",
    "evaluate_law",
]

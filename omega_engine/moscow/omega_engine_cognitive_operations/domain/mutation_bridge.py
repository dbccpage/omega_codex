"""Mutation bridge: a test suite read as a finite institution. AuthorityEffect: None.

Definitions (plan section 4.1). The institution arithmetic is owned by the Rust
kernel `omega_wdp::mutation_suite` over `omega_wdp::institution`; this module
enumerates mutants and transports the kill matrix, and never recomputes a count:

* carrier `D_f`: point 0 is the original program `P0`, points 1..k are its
  mutants, enumerated in a stable order;
* a member presentation is one test, a table `D_f -> {0 pass, 1 fail}`;
* `class_count`: number of distinct signatures (columns of member values) over `D_f`;
* redundancy `r(x, y)`: number of member positions whose values at `x` and `y` differ;
* a mutant `Mi` is killed iff `P0` and `Mi` have different signatures, that is iff
  `r(P0, Mi) > 0`; the Rust `pq_exact` direction says some single test separates them.

Everything here is pure: no file, process or clock access; the native kernel is a
supplied port. Counts are integers and ratios are `Fraction`. Status of every native
number: VERIFIED_FINITE on exactly the mutants of the carrier it is given, never a
claim about unseen mutants.
"""

from __future__ import annotations

import ast
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Protocol

from omega_engine_cognitive_operations.domain.probe import vacuous_test_functions

OPERATOR_SET_ID = "mutation-operators/v1"
CMP_FLIP = "CMP_FLIP"
CONST_OFF_BY_ONE = "CONST_OFF_BY_ONE"
BOOL_NEGATE = "BOOL_NEGATE"
RETURN_NONE = "RETURN_NONE"
OPERATORS: tuple[str, ...] = (CMP_FLIP, CONST_OFF_BY_ONE, BOOL_NEGATE, RETURN_NONE)

MAX_MUTANT_CAP = 20
"""Hard bound: the exact cover table has 2^cap entries."""

_CMP_SWAP: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
    ast.Lt: ast.GtE,
    ast.GtE: ast.Lt,
    ast.LtE: ast.Gt,
    ast.Gt: ast.LtE,
    ast.Is: ast.IsNot,
    ast.IsNot: ast.Is,
    ast.In: ast.NotIn,
    ast.NotIn: ast.In,
}


class BridgeRefusal(ValueError):
    """Typed refusal: the input is outside the declared bounds."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


@dataclass(frozen=True, slots=True)
class Site:
    """One place an operator applies. `ordinal` indexes `ast.walk` order of the tree."""

    operator: str
    line: int
    col: int
    ordinal: int
    variant: int
    detail: str


@dataclass(frozen=True, slots=True)
class Mutant:
    index: int
    site: Site
    source: str


def _excluded_ids(tree: ast.AST) -> frozenset[int]:
    """Annotation and decorator subtrees are not mutated."""
    skip: set[int] = set()

    def mark(node: ast.AST | None) -> None:
        if node is None:
            return
        for sub in ast.walk(node):
            skip.add(id(sub))

    for node in ast.walk(tree):
        if isinstance(node, ast.arg):
            mark(node.annotation)
        elif isinstance(node, ast.AnnAssign):
            mark(node.annotation)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            mark(node.returns)
            for deco in node.decorator_list:
                mark(deco)
        elif isinstance(node, ast.ClassDef):
            for deco in node.decorator_list:
                mark(deco)
            for kw in node.keywords:
                mark(kw)
    return frozenset(skip)


def enumerate_sites(source: str) -> tuple[Site, ...]:
    """All operator sites of `source`, sorted by (line, col, operator, ordinal, variant)."""
    tree = ast.parse(source)
    skip = _excluded_ids(tree)
    sites: list[Site] = []
    for ordinal, node in enumerate(ast.walk(tree)):
        if id(node) in skip:
            continue
        line = getattr(node, "lineno", 0)
        col = getattr(node, "col_offset", 0)
        if isinstance(node, ast.Compare):
            for variant, op in enumerate(node.ops):
                swapped = _CMP_SWAP[type(op)]
                sites.append(
                    Site(CMP_FLIP, line, col, ordinal, variant, f"{type(op).__name__}->{swapped.__name__}")
                )
        elif isinstance(node, ast.Constant):
            if type(node.value) is int:
                sites.append(
                    Site(CONST_OFF_BY_ONE, line, col, ordinal, 0, f"{node.value}->{node.value + 1}")
                )
            elif type(node.value) is bool:
                sites.append(
                    Site(BOOL_NEGATE, line, col, ordinal, 0, f"{node.value}->{not node.value}")
                )
        elif isinstance(node, ast.BoolOp):
            other = "Or" if isinstance(node.op, ast.And) else "And"
            sites.append(
                Site(BOOL_NEGATE, line, col, ordinal, 0, f"{type(node.op).__name__}->{other}")
            )
        elif isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            sites.append(Site(BOOL_NEGATE, line, col, ordinal, 0, "drop-not"))
        elif isinstance(node, ast.Return):
            value = node.value
            if value is not None and not (isinstance(value, ast.Constant) and value.value is None):
                sites.append(Site(RETURN_NONE, line, col, ordinal, 0, "return-value->None"))
    order = {name: i for i, name in enumerate(OPERATORS)}
    return tuple(
        sorted(sites, key=lambda s: (s.line, s.col, order[s.operator], s.ordinal, s.variant))
    )


def _replace_child(root: ast.AST, target: ast.AST, replacement: ast.AST) -> None:
    for parent in ast.walk(root):
        for name, value in ast.iter_fields(parent):
            if value is target:
                setattr(parent, name, replacement)
                return
            if isinstance(value, list):
                for i, item in enumerate(value):
                    if item is target:
                        value[i] = replacement
                        return
    raise BridgeRefusal("TARGET_NOT_FOUND", "mutation target has no parent")


def apply_site(source: str, site: Site) -> str:
    """The mutated source text for one site. Deterministic: `ast.unparse` of the edit."""
    tree = ast.parse(source)
    nodes = list(ast.walk(tree))
    if site.ordinal >= len(nodes):
        raise BridgeRefusal("SITE_OUT_OF_RANGE", f"ordinal {site.ordinal}")
    node = nodes[site.ordinal]
    if site.operator == CMP_FLIP and isinstance(node, ast.Compare):
        node.ops[site.variant] = _CMP_SWAP[type(node.ops[site.variant])]()
    elif site.operator == CONST_OFF_BY_ONE and isinstance(node, ast.Constant):
        node.value = int(node.value) + 1
    elif site.operator == BOOL_NEGATE and isinstance(node, ast.Constant):
        node.value = not node.value
    elif site.operator == BOOL_NEGATE and isinstance(node, ast.BoolOp):
        node.op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
    elif site.operator == BOOL_NEGATE and isinstance(node, ast.UnaryOp):
        _replace_child(tree, node, node.operand)
    elif site.operator == RETURN_NONE and isinstance(node, ast.Return):
        node.value = ast.Constant(value=None)
    else:
        raise BridgeRefusal("SITE_MISMATCH", f"{site.operator} at ordinal {site.ordinal}")
    ast.fix_missing_locations(tree)
    return ast.unparse(tree) + "\n"


def select_capped(count: int, cap: int) -> tuple[int, ...]:
    """Indices kept when `count` sites exceed `cap`: `i * count // cap`, evenly spread."""
    if cap < 1 or cap > MAX_MUTANT_CAP:
        raise BridgeRefusal("CAP_OUT_OF_BOUNDS", f"cap {cap} not in 1..{MAX_MUTANT_CAP}")
    if count <= cap:
        return tuple(range(count))
    return tuple(i * count // cap for i in range(cap))


def build_mutants(source: str, cap: int) -> tuple[tuple[Mutant, ...], int, int]:
    """Mutants of `source` (at most `cap`), the number of sites, the number dropped as
    duplicates or uncompilable. Mutant indices are 1..k (0 is the original)."""
    sites = enumerate_sites(source)
    baseline = ast.unparse(ast.parse(source)) + "\n"
    kept: list[Mutant] = []
    seen: set[str] = {baseline}
    dropped = 0
    for pos in select_capped(len(sites), cap):
        site = sites[pos]
        text = apply_site(source, site)
        try:
            compile(text, "<mutant>", "exec")
        except SyntaxError:
            dropped += 1
            continue
        if text in seen:
            dropped += 1
            continue
        seen.add(text)
        kept.append(Mutant(len(kept) + 1, site, text))
    return tuple(kept), len(sites), dropped


# ---------------------------------------------------------------- native suite analysis

SUITE_REQUEST_SCHEMA = "omega.wdp.mutation-suite-request.v1"
SUITE_RESPONSE_SCHEMA = "omega.wdp.mutation-suite-analysis.v1"


class SuiteKernelPort(Protocol):
    """The native `wdp_mutation_suite_analyse` operation, supplied by an outer layer.

    Returns the native analysis mapping, or raises `BridgeRefusal` with the native code.
    """

    def analyse(self, request: Mapping[str, Any]) -> Mapping[str, Any]: ...


@dataclass(frozen=True, slots=True)
class SuiteAnalysis:
    """The native analysis of one suite over one carrier, retained as returned."""

    n_points: int
    test_ids: tuple[str, ...]
    columns: tuple[tuple[int, ...], ...]
    prices: tuple[int, ...]
    class_count: int
    killed: tuple[int, ...]
    surviving: tuple[int, ...]
    redundancy_by_mutant: tuple[int, ...]
    ease_cost: int
    ease_witness: tuple[int, ...]
    constant_members: tuple[int, ...]
    removal_neutral_members: tuple[int, ...]
    class_count_without: tuple[int, ...]
    native_mutation_score: Fraction
    native_ease_ratio: Fraction

    def mutation_score(self) -> Fraction:
        return self.native_mutation_score

    def ease_ratio(self) -> Fraction:
        """Least cover price over the price of the whole suite."""
        return self.native_ease_ratio


def _ints(reply: Mapping[str, Any], key: str) -> tuple[int, ...]:
    values = reply.get(key)
    if type(values) is not list or any(type(v) is not int for v in values):
        raise BridgeRefusal("NATIVE_REPLY_INVALID", f"{key} is not a list of integers")
    return tuple(values)


def _int(reply: Mapping[str, Any], key: str) -> int:
    value = reply.get(key)
    if type(value) is not int:
        raise BridgeRefusal("NATIVE_REPLY_INVALID", f"{key} is not an integer")
    return value


def _ratio(reply: Mapping[str, Any], key: str) -> Fraction:
    value = reply.get(key)
    if type(value) is not str:
        raise BridgeRefusal("NATIVE_REPLY_INVALID", f"{key} is not an exact ratio string")
    return Fraction(value)


def analyse_suite(
    test_ids: tuple[str, ...],
    columns: tuple[tuple[int, ...], ...],
    prices: tuple[int, ...],
    n_points: int,
    *,
    kernel: SuiteKernelPort,
) -> SuiteAnalysis:
    """Send the kill matrix to the native kernel and retain its exact answer."""
    reply = kernel.analyse({
        "schema": SUITE_REQUEST_SCHEMA,
        "test_ids": list(test_ids),
        "columns": [list(c) for c in columns],
        "prices": list(prices),
        "n_points": n_points,
    })
    if reply.get("schema") != SUITE_RESPONSE_SCHEMA or reply.get("authority_effect") != "None":
        raise BridgeRefusal("NATIVE_REPLY_INVALID", "unexpected schema or authority")
    if _int(reply, "n_points") != n_points:
        raise BridgeRefusal("NATIVE_REPLY_INVALID", "the reply is for another carrier")
    return SuiteAnalysis(
        n_points, tuple(test_ids), tuple(tuple(c) for c in columns), tuple(prices),
        _int(reply, "class_count"), _ints(reply, "killed"), _ints(reply, "surviving"),
        _ints(reply, "redundancy_by_mutant"), _int(reply, "ease_cost"),
        _ints(reply, "ease_witness"), _ints(reply, "constant_members"),
        _ints(reply, "removal_neutral_members"), _ints(reply, "class_count_without"),
        _ratio(reply, "mutation_score"), _ratio(reply, "ease_ratio"),
    )


# ---------------------------------------------------------------- probe agreement


def _function_key(test_id: str) -> str:
    """`path::Class::name[param]` -> `name`."""
    tail = test_id.split("::")[-1]
    return tail.split("[", 1)[0]


def probe_agreement(analysis: SuiteAnalysis, test_source: str) -> dict[str, object]:
    """Compare the syntactic vacuous-test probe with the semantic classCount reading.

    The plan's criterion: a test is flagged vacuous iff removing it leaves `classCount`
    unchanged on `D_f`. Both readings are computed per member:

    * `probe_flag`: its function is reported by `vacuous_test_functions` (no assert, or
      only constant-true / `is not None` asserts);
    * `removal_neutral`: `class_count` without the member equals `class_count` with it;
    * `constant`: the member's column is constant on `D_f`.

    A disagreement is any member where `probe_flag != removal_neutral`.
    """
    tree = ast.parse(test_source)
    flagged = {name for name, _ in vacuous_test_functions(tree)}
    rows: list[dict[str, object]] = []
    disagreements: list[dict[str, object]] = []
    for i, tid in enumerate(analysis.test_ids):
        probe_flag = _function_key(tid) in flagged
        neutral = i in analysis.removal_neutral_members
        constant = i in analysis.constant_members
        row: dict[str, object] = {
            "test": tid,
            "probe_flag": probe_flag,
            "removal_neutral": neutral,
            "constant_on_carrier": constant,
        }
        rows.append(row)
        if probe_flag != neutral:
            if neutral and constant:
                kind = "constant_on_carrier_but_probe_silent"
            elif neutral:
                kind = "duplicate_separation_but_probe_silent"
            else:
                kind = "probe_flag_but_separates"
            disagreements.append({"test": tid, "kind": kind})
    return {
        "members": rows,
        "disagreements": disagreements,
        "agree": not disagreements,
        "probe_flagged": sum(1 for r in rows if r["probe_flag"]),
        "removal_neutral": len(analysis.removal_neutral_members),
        "constant_on_carrier": len(analysis.constant_members),
    }

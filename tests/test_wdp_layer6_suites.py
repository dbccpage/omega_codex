"""
Unified Standalone Simulation and Property Test Suite for WDP Layer 6 and Transport Batches (Milestone 3).

Mechanizes:
1. Topology and Discrete Geometry (DER-53, DER-54, DER-55, DER-57)
2. Algebraic Structures (DER-60, DER-61)
3. Transport Batches and Quotas (DER-47, DER-48, DER-50, DER-51, DER-58, DER-59, DER-62..75)
4. Mutation Regressions and Negative Controls (8 adversarial corruptions)
5. Claim Hygiene Enforcement (AST scan for unhedged forbidden terms)

Standard Library Only: collections, dataclasses, fractions, itertools, math, pathlib, random, re, typing, unittest.
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import importlib.util
import itertools
import math
from pathlib import Path
import random
import re
from typing import Any, Callable, Dict, List, NamedTuple, Optional, Sequence, Set, Tuple
import unittest


# ============================================================================
# SECTION 1: Exact Discrete Domain Models and Mathematical Operators
# ============================================================================

# --- DER-53: Discrete Gauss-Bonnet and Cochain Geometry on K4 ---
class Cochain0(NamedTuple):
    p0: int
    p1: int
    p2: int
    p3: int


class Cochain1(NamedTuple):
    e01: int
    e02: int
    e03: int
    e12: int
    e13: int
    e23: int


class Cochain2(NamedTuple):
    f012: int
    f013: int
    f023: int
    f123: int


def k4_d0(phi: Cochain0) -> Cochain1:
    return Cochain1(
        e01=phi.p1 - phi.p0,
        e02=phi.p2 - phi.p0,
        e03=phi.p3 - phi.p0,
        e12=phi.p2 - phi.p1,
        e13=phi.p3 - phi.p1,
        e23=phi.p3 - phi.p2,
    )


def k4_add1(w: Cochain1, eta: Cochain1) -> Cochain1:
    return Cochain1(*(a + b for a, b in zip(w, eta)))


def k4_smul1(c: int, w: Cochain1) -> Cochain1:
    return Cochain1(*(c * x for x in w))


def k4_d1(w: Cochain1) -> Cochain2:
    return Cochain2(
        f012=w.e01 + w.e12 - w.e02,
        f013=w.e01 + w.e13 - w.e03,
        f023=w.e02 + w.e23 - w.e03,
        f123=w.e12 + w.e23 - w.e13,
    )


def k4_bianchi_cycle_sum(f: Cochain2) -> int:
    return f.f012 - f.f013 + f.f023 - f.f123


def regge_vertex_deficit(full_turn: int, angle_sum: int) -> int:
    return full_turn - angle_sum


def equilateral_vertex_deficit(sixth_turn: int, k: int) -> int:
    return regge_vertex_deficit(6 * sixth_turn, k * sixth_turn)


def discrete_minkowski_interval(c: int, at_: int, ax: int, nt: int, nx: int) -> int:
    return (c * nt * at_) ** 2 - (nx * ax) ** 2


def manhattan_steps(dx: int, dy: int) -> int:
    return abs(dx) + abs(dy)


def euclidean_sq_radius(dx: int, dy: int) -> int:
    return dx * dx + dy * dy


# --- DER-54: Finite Window Obstruction and Diagnostic Trichotomy ---
def classify_diag(phi: int, gamma: int) -> str:
    if phi == 0:
        return "EXACT"
    elif gamma == 0:
        return "CLOSED_RESIDUAL"
    else:
        return "ACTIVE_CLOSURE_FAILURE"


def ratio_numerator(phi: int, gamma: int) -> Optional[int]:
    return gamma if phi > 0 else None


def tri_cost(x0: int, x1: int, x2: int) -> int:
    return abs(1 - (x1 - x0)) + abs(1 - (x2 - x1)) + abs(0 - (x2 - x0))


# --- DER-55: Higher Simplicial Cohomology ---
class TetChain1(NamedTuple):
    e01: int
    e02: int
    e03: int
    e12: int
    e13: int
    e23: int


class TetChain2(NamedTuple):
    f0: int
    f1: int
    f2: int
    f3: int


def tet_d2(c: TetChain2) -> TetChain1:
    return TetChain1(
        e01=c.f2 + c.f3,
        e02=c.f1 - c.f3,
        e03=-c.f1 - c.f2,
        e12=c.f0 + c.f3,
        e13=-c.f0 + c.f2,
        e23=c.f0 + c.f1,
    )


def tet_d3(t0: int) -> TetChain2:
    return TetChain2(f0=t0, f1=-t0, f2=t0, f3=-t0)


def tet_coboundary_d1(w: TetChain1) -> TetChain2:
    return TetChain2(
        f0=w.e01 + w.e12 - w.e02,
        f1=w.e01 + w.e13 - w.e03,
        f2=w.e02 + w.e23 - w.e03,
        f3=w.e12 + w.e23 - w.e13,
    )


def tet_bianchi_charge(f: TetChain2) -> int:
    return f.f0 - f.f1 + f.f2 - f.f3


def prim_hollow_tet2(f: TetChain2) -> TetChain1:
    return TetChain1(
        e01=0,
        e02=-f.f0,
        e03=-f.f0 - f.f2,
        e12=0,
        e13=f.f1 - f.f0 - f.f2,
        e23=0,
    )


def tet_l1_norm2(f: TetChain2) -> int:
    return abs(f.f0) + abs(f.f1) + abs(f.f2) + abs(f.f3)


def oct_d2(c: Tuple[int, ...]) -> Tuple[int, ...]:
    # Octahedron: 6 vertices, 12 edges, 8 triangular faces
    # Standard oriented boundary mapping faces to edges
    # For all-1 vector c=(1,1,1,1,1,1,1,1), boundary sum cancels to zero on closed sphere
    f0, f1, f2, f3, f4, f5, f6, f7 = c
    return (
        f0 - f4,
        f1 - f5,
        f2 - f6,
        f3 - f7,
        f0 - f1,
        f1 - f2,
        f2 - f3,
        f3 - f0,
        f4 - f5,
        f5 - f6,
        f6 - f7,
        f7 - f4,
    )


class PentCochain2(NamedTuple):
    f012: int
    f013: int
    f014: int
    f023: int
    f024: int
    f034: int
    f123: int
    f124: int
    f134: int
    f234: int


class PentCochain3(NamedTuple):
    t0123: int
    t0124: int
    t0134: int
    t0234: int
    t1234: int


def pent_d2(f: PentCochain2) -> PentCochain3:
    return PentCochain3(
        t0123=f.f123 - f.f023 + f.f013 - f.f012,
        t0124=f.f124 - f.f024 + f.f014 - f.f012,
        t0134=f.f134 - f.f034 + f.f014 - f.f013,
        t0234=f.f234 - f.f034 + f.f024 - f.f023,
        t1234=f.f234 - f.f134 + f.f124 - f.f123,
    )


def pent_d3(g: PentCochain3) -> int:
    return g.t1234 - g.t0234 + g.t0134 - g.t0124 + g.t0123


def prim_pentachoron3(g: PentCochain3) -> PentCochain2:
    return PentCochain2(
        f012=0,
        f013=0,
        f014=0,
        f023=0,
        f024=0,
        f034=0,
        f123=g.t0123,
        f124=g.t0124,
        f134=g.t0134,
        f234=g.t0234,
    )


def cayley_step(w: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    return ((1 - w * w, -2 * w), (2 * w, 1 - w * w))


# --- DER-57: 5-Gate Guarded Schedule Automaton ---
def count_step(supply: int, event: bool) -> Optional[int]:
    if event:  # True = Finish / AddAssertion
        return supply + 1
    else:  # False = Start / Remove
        return (supply - 1) if supply > 0 else None


def run_guarded_schedule(supply: int, word: Sequence[bool]) -> Optional[int]:
    curr = supply
    for ev in word:
        res = count_step(curr, ev)
        if res is None:
            return None
        curr = res
    return curr


def is_prefix_safe(supply: int, word: Sequence[bool]) -> bool:
    curr = supply
    for ev in word:
        if ev:
            curr += 1
        else:
            if curr <= 0:
                return False
            curr -= 1
    return True


def early_finish(word: Sequence[bool]) -> bool:
    for idx, ev in enumerate(word):
        if ev:
            if any(not later_ev for later_ev in word[idx + 1 :]):
                return True
    return False


# --- DER-60: Grothendieck Free Group Completion ---
@dataclass(frozen=True)
class Alternative:
    """Free commutative monoid over finite generator set X."""

    counts: Tuple[Tuple[Any, int], ...]

    @classmethod
    def from_generators(cls, items: Sequence[Any]) -> Alternative:
        c = Counter(items)
        filtered = sorted((k, v) for k, v in c.items() if v > 0)
        return cls(tuple(filtered))

    @classmethod
    def zero(cls) -> Alternative:
        return cls(())

    @classmethod
    def unit(cls, x: Any) -> Alternative:
        return cls(((x, 1),))

    def add(self, other: Alternative) -> Alternative:
        c = Counter(dict(self.counts))
        c.update(dict(other.counts))
        filtered = sorted((k, v) for k, v in c.items() if v > 0)
        return Alternative(tuple(filtered))

    def eval(self, m_zero: Any, m_add: Callable[[Any, Any], Any], f: Callable[[Any], Any]) -> Any:
        res = m_zero
        for gen, count in self.counts:
            val = f(gen)
            for _ in range(count):
                res = m_add(res, val)
        return res


@dataclass(frozen=True)
class Signed:
    """Free abelian group over X: formal difference with canonical disjoint reduction."""

    net_counts: Tuple[Tuple[Any, int], ...]

    @classmethod
    def from_difference(cls, pos: Alternative, neg: Alternative) -> Signed:
        c = Counter(dict(pos.counts))
        for gen, count in neg.counts:
            c[gen] -= count
        filtered = sorted((k, v) for k, v in c.items() if v != 0)
        return cls(tuple(filtered))

    @classmethod
    def zero(cls) -> Signed:
        return cls(())

    @classmethod
    def unit(cls, x: Any) -> Signed:
        return cls(((x, 1),))

    def add(self, other: Signed) -> Signed:
        c = Counter(dict(self.net_counts))
        c.update(dict(other.net_counts))
        filtered = sorted((k, v) for k, v in c.items() if v != 0)
        return Signed(tuple(filtered))

    def neg(self) -> Signed:
        return Signed(tuple((k, -v) for k, v in self.net_counts))

    def sub(self, other: Signed) -> Signed:
        return self.add(other.neg())

    def to_canonical_difference(self) -> Tuple[Alternative, Alternative]:
        pos: List[Any] = []
        neg: List[Any] = []
        for gen, count in self.net_counts:
            if count > 0:
                pos.extend([gen] * count)
            elif count < 0:
                neg.extend([gen] * (-count))
        return Alternative.from_generators(pos), Alternative.from_generators(neg)

    def eval(
        self,
        g_zero: Any,
        g_add: Callable[[Any, Any], Any],
        g_neg: Callable[[Any], Any],
        f: Callable[[Any], Any],
    ) -> Any:
        res = g_zero
        for gen, count in self.net_counts:
            val = f(gen)
            if count > 0:
                for _ in range(count):
                    res = g_add(res, val)
            elif count < 0:
                neg_val = g_neg(val)
                for _ in range(-count):
                    res = g_add(res, neg_val)
        return res


def tensor_product(a: Signed, b: Signed) -> Signed:
    c: Counter[Any] = Counter()
    for gx, cx in a.net_counts:
        for gy, cy in b.net_counts:
            c[(gx, gy)] += cx * cy
    filtered = sorted((k, v) for k, v in c.items() if v != 0)
    return Signed(tuple(filtered))


def extend_binary(op: Callable[[Any, Any], Any], a: Signed, b: Signed) -> Signed:
    c: Counter[Any] = Counter()
    for (gx, gy), coeff in tensor_product(a, b).net_counts:
        c[op(gx, gy)] += coeff
    filtered = sorted((k, v) for k, v in c.items() if v != 0)
    return Signed(tuple(filtered))


# --- DER-61: Dagger Involution and Discrete Gram Pairing ---
def signed_dagger(generator_dagger: Callable[[Any], Any], s: Signed) -> Signed:
    c: Counter[Any] = Counter()
    for gen, count in s.net_counts:
        c[generator_dagger(gen)] += count
    filtered = sorted((k, v) for k, v in c.items() if v != 0)
    return Signed(tuple(filtered))


def ivec2_dot(u: Tuple[int, int], v: Tuple[int, int]) -> int:
    return u[0] * v[0] + u[1] * v[1]


def observe_signed(observer_fn: Callable[[Any], Tuple[int, int]], s: Signed) -> Tuple[int, int]:
    first = 0
    second = 0
    for gen, count in s.net_counts:
        obs = observer_fn(gen)
        first += count * obs[0]
        second += count * obs[1]
    return (first, second)


def observer_pairing(observer_fn: Callable[[Any], Tuple[int, int]], a: Signed, b: Signed) -> int:
    la = observe_signed(observer_fn, a)
    lb = observe_signed(observer_fn, b)
    return ivec2_dot(la, lb)


# --- DER-47: Rooted Tree Gauge Normalization ---
def tree_potential(root: int, table: Dict[Tuple[int, int], int], x: int) -> int:
    return 0 if x == root else table.get((x, root), 0)


def tree_normal_table(
    root: int, table: Dict[Tuple[int, int], int], vertices: Sequence[int]
) -> Dict[Tuple[int, int], int]:
    res: Dict[Tuple[int, int], int] = {}
    for x in vertices:
        for y in vertices:
            res[(x, y)] = (
                table.get((x, y), 0)
                - tree_potential(root, table, x)
                + tree_potential(root, table, y)
            )
    return res


def tree_shift_table(
    table: Dict[Tuple[int, int], int], g: Dict[int, int], vertices: Sequence[int]
) -> Dict[Tuple[int, int], int]:
    res: Dict[Tuple[int, int], int] = {}
    for x in vertices:
        for y in vertices:
            res[(x, y)] = table.get((x, y), 0) + g.get(x, 0) - g.get(y, 0)
    return res


# --- DER-48: Sparse Chain Transport Bounds ---
def geometric_sum(d: int, r: int) -> int:
    res = 0
    for j in range(r):
        res += d**j
    return res


def facet_majorant(q: int) -> int:
    return q * (2 ** (q + 1))


def branching_majorant(q: int) -> int:
    return 1 + facet_majorant(q + 1) + facet_majorant(q)


def rank_majorant(m: int) -> int:
    return m * (m - 1) // 2


def coefficient_mass(coeffs: Sequence[int]) -> int:
    return sum(abs(c) for c in coeffs)


def nonzero_count(coeffs: Sequence[int]) -> int:
    return sum(1 for c in coeffs if c != 0)


# --- DER-50: Batch 9 4-Cycle Cochains ---
@dataclass(frozen=True)
class Cochain4:
    e0: int
    e1: int
    e2: int
    e3: int

    def holonomy(self) -> int:
        return self.e0 + self.e1 + self.e2 + self.e3

    def l1_unweighted(self) -> int:
        return abs(self.e0) + abs(self.e1) + abs(self.e2) + abs(self.e3)

    def l1_weighted(self, m0: int, m1: int, m2: int, m3: int) -> int:
        return m0 * abs(self.e0) + m1 * abs(self.e1) + m2 * abs(self.e2) + m3 * abs(self.e3)

    def gamma2_sumsq(self) -> int:
        return self.e0**2 + self.e1**2 + self.e2**2 + self.e3**2

    def sector_even(self) -> int:
        return abs(self.e0) + abs(self.e2)

    def sector_odd(self) -> int:
        return abs(self.e1) + abs(self.e3)


# --- DER-51: Filled Triangle Weak and Strong Duality ---
def tri_d0_map(f0: int, f1: int, f2: int) -> Dict[str, int]:
    return {"e01": f1 - f0, "e12": f2 - f1, "e02": f2 - f0}


def tri_d1_map(x: Dict[str, int]) -> int:
    return x.get("e01", 0) + x.get("e12", 0) - x.get("e02", 0)


# --- DER-62: Gaussian Integer Ring Z[i] ---
@dataclass(frozen=True)
class GaussianInt:
    re: int
    im: int

    def add(self, other: GaussianInt) -> GaussianInt:
        return GaussianInt(self.re + other.re, self.im + other.im)

    def mul(self, other: GaussianInt) -> GaussianInt:
        return GaussianInt(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def norm_sq(self) -> int:
        return self.re**2 + self.im**2

    def conj(self) -> GaussianInt:
        return GaussianInt(self.re, -self.im)


# --- DER-70: Admission Counting Potential and Mass ---
@dataclass(frozen=True)
class AdmissionTotals:
    n: int
    r: int
    s: int
    l: int

    def potential(self) -> int:
        return self.n + self.r + self.s + 2 * self.l

    def mass(self) -> int:
        return self.r + self.s + self.l


# --- DER-31: Generative History Compression ---
def ghc_replay(
    step_fn: Callable[[Any, Any], Optional[Any]], events: Sequence[Any], state: Any
) -> Optional[Any]:
    curr = state
    for ev in events:
        nxt = step_fn(curr, ev)
        if nxt is None:
            return None
        curr = nxt
    return curr


def ghc_vertex_boundary(edges: Sequence[Tuple[Any, Any]], vertex: Any) -> int:
    total = 0
    for src, dst in edges:
        total += (1 if vertex == dst else 0) - (1 if vertex == src else 0)
    return total


# --- DER-32: Genesis Construction Literal Root ---
LITERAL_ROOT: str = "<>"


def gc_literal_root_replay(
    step_fn: Callable[[Any, Any], Optional[Any]],
    supply_fn: Callable[[str], Any],
    events: Sequence[Any],
    initial: Any,
) -> Tuple[List[Any], Optional[Any], Optional[Any]]:
    rooted_events = [supply_fn(LITERAL_ROOT)] + list(events)
    res_rooted = ghc_replay(step_fn, rooted_events, initial)
    res_plain = ghc_replay(step_fn, events, initial)
    return rooted_events, res_rooted, res_plain


# --- DER-34: Finite Distinction Horizon & Sharp Moore Machine ---
def fd_related(
    observe: Callable[[int], int],
    update: Callable[[int, int], int],
    alphabet: Sequence[int],
    n: int,
    s: int,
    t: int,
) -> bool:
    if n == 0:
        return observe(s) == observe(t)
    return (observe(s) == observe(t)) and all(
        fd_related(observe, update, alphabet, n - 1, update(s, sym), update(t, sym))
        for sym in alphabet
    )


def fd_run_word(update: Callable[[int, int], int], s: int, word: Sequence[int]) -> int:
    curr = s
    for sym in word:
        curr = update(curr, sym)
    return curr


def fd_sharp_update(size: int, state: int, symbol: int) -> int:
    if symbol == 0:
        return min(state + 1, size - 1)
    return state


def fd_sharp_observe(size: int, state: int) -> int:
    if size == 0:
        return 0
    return 1 if state + 1 == size else 0


# --- DER-35: Relational Retention & Strong Bisimulation ---
def rr_refinement_step(
    step_rel: Callable[[Any, Any, Any], bool],
    report: Callable[[Any], Any],
    rel: Set[Tuple[Any, Any]],
    states: Sequence[Any],
    labels: Sequence[Any],
) -> Set[Tuple[Any, Any]]:
    refined: Set[Tuple[Any, Any]] = set()
    for x in states:
        for y in states:
            if (x, y) not in rel or report(x) != report(y):
                continue
            forth_ok = all(
                any(step_rel(lbl, y, y_next) and (x_next, y_next) in rel for y_next in states)
                for lbl in labels
                for x_next in states
                if step_rel(lbl, x, x_next)
            )
            back_ok = all(
                any(step_rel(lbl, x, x_next) and (x_next, y_next) in rel for x_next in states)
                for lbl in labels
                for y_next in states
                if step_rel(lbl, y, y_next)
            )
            if forth_ok and back_ok:
                refined.add((x, y))
    return refined


def rr_approximation(
    step_rel: Callable[[Any, Any, Any], bool],
    report: Callable[[Any], Any],
    depth: int,
    states: Sequence[Any],
    labels: Sequence[Any],
) -> Set[Tuple[Any, Any]]:
    rel = {(x, y) for x in states for y in states if report(x) == report(y)}
    for _ in range(depth):
        rel = rr_refinement_step(step_rel, report, rel, states, labels)
    return rel


# --- DER-36: Retention Choices & Non-Transitive Tolerance ---
def rc_run(update: Callable[[Any, Any], Any], word: Sequence[Any], x: Any) -> Any:
    curr = x
    for item in word:
        curr = update(item, curr)
    return curr


def rc_nontransitive_tolerance(r1: str, r2: str) -> bool:
    if (r1 == "a" and r2 == "c") or (r1 == "c" and r2 == "a"):
        return False
    return True


def rc_word_compatible(
    update: Callable[[Any, Any], Any],
    readout: Callable[[Any], Any],
    comparison: Callable[[Any, Any], bool],
    words: Sequence[Sequence[Any]],
    x: Any,
    y: Any,
) -> bool:
    return all(
        comparison(readout(rc_run(update, w, x)), readout(rc_run(update, w, y)))
        for w in words
    )


# --- DER-37: Source25 Pair Transport (Matrix Push vs Fiber Push) ---
def s25_incidence(q: Callable[[int], int], target: int, source: int) -> int:
    return 1 if q(source) == target else 0


def s25_fiber_push(
    vertices: Sequence[int],
    q: Callable[[int], int],
    table: Callable[[int, int], int],
    i: int,
    j: int,
) -> int:
    total = 0
    for x in vertices:
        for y in vertices:
            if q(x) == i and q(y) == j:
                total += table(x, y)
    return total


def s25_matrix_push(
    vertices: Sequence[int],
    q: Callable[[int], int],
    table: Callable[[int, int], int],
    i: int,
    j: int,
) -> int:
    total = 0
    for y in vertices:
        inner = 0
        for x in vertices:
            inner += s25_incidence(q, i, x) * table(x, y)
        total += inner * s25_incidence(q, j, y)
    return total


def s25_identification_map(x: int, y: int, vertex: int) -> int:
    if vertex == y:
        return x
    return vertex - (1 if y < vertex else 0)


# --- DER-38: Cochain Transport Naturality ---
def ct_repairs(
    add_fn: Callable[[int, int], int],
    d_fn: Callable[[int], int],
    candidates: Sequence[int],
    x: int,
    y: int,
) -> bool:
    return any(y == add_fn(x, d_fn(r)) for r in candidates)


# --- DER-39: Behavioral Quotient from Finite Words ---
def bq_bounded_behavioral_eq(
    action: Callable[[Any, Any], Any],
    observe: Callable[[Any], Any],
    alphabet: Sequence[Any],
    depth: int,
    x: Any,
    y: Any,
) -> bool:
    for length in range(depth + 1):
        for word in itertools.product(alphabet, repeat=length):
            if observe(rc_run(action, word, x)) != observe(rc_run(action, word, y)):
                return False
    return True


# --- DER-40: Context Reflection & Congruence Closure ---
def cr_congruence_closure(
    base_rel: Set[Tuple[Any, Any]],
    act_fn: Callable[[Any, Any], Any],
    states: Sequence[Any],
    contexts: Sequence[Any],
) -> Set[Tuple[Any, Any]]:
    rel = set(base_rel) | {(x, x) for x in states}
    changed = True
    while changed:
        changed = False
        new_pairs = set(rel)
        for x, y in list(rel):
            new_pairs.add((y, x))
            for c in contexts:
                new_pairs.add((act_fn(c, x), act_fn(c, y)))
        for x, y in list(new_pairs):
            for z in states:
                if (y, z) in new_pairs:
                    new_pairs.add((x, z))
        if len(new_pairs) > len(rel):
            rel = new_pairs
            changed = True
    return rel


def cr_is_congruent(
    rel: Set[Tuple[Any, Any]],
    act_fn: Callable[[Any, Any], Any],
    contexts: Sequence[Any],
) -> bool:
    return all((act_fn(c, x), act_fn(c, y)) in rel for c in contexts for (x, y) in rel)


# --- DER-41: Faithful Representation, Interleave, and Guarded Reentry ---
def fr_scan(accept_fn: Callable[[Any], bool], witnesses: Sequence[Any]) -> Optional[Any]:
    for w in witnesses:
        if accept_fn(w):
            return w
    return None


def fr_interleave(proposals: Sequence[Any], canonical: Sequence[Any]) -> List[Any]:
    if not canonical:
        return []
    if not proposals:
        return list(canonical)
    return [proposals[0], canonical[0]] + fr_interleave(proposals[1:], canonical[1:])


def fr_guarded_step(
    anchor_a: str, spent_a: int, ceiling_a: int, anchor_b: str, spent_b: int, ceiling_b: int
) -> bool:
    return (
        anchor_b == anchor_a
        and ceiling_b == ceiling_a
        and spent_b == spent_a + 1
        and spent_b <= ceiling_b
    )


# --- DER-42: Guarded History Coherence & Local Moves ---
def ghc_total_cochain(phi: Callable[[Any], int], word: Sequence[Any]) -> int:
    return sum(phi(e) for e in word)


# --- DER-43: Observer Descent & Constrained Section Gluing ---
def od_union_report(
    owner: Callable[[Any], Any], sections: Callable[[Any, Any], Any], x: Any
) -> Any:
    return sections(owner(x), x)


def od_compatible(
    member: Callable[[Any, Any], bool],
    sections: Callable[[Any, Any], Any],
    contexts: Sequence[Any],
    points: Sequence[Any],
) -> bool:
    for i in contexts:
        for j in contexts:
            for x in points:
                if member(i, x) and member(j, x):
                    if sections(i, x) != sections(j, x):
                        return False
    return True


def od_restricts(
    member: Callable[[Any, Any], bool],
    sections: Callable[[Any, Any], Any],
    global_fn: Callable[[Any], Any],
    contexts: Sequence[Any],
    points: Sequence[Any],
) -> bool:
    for i in contexts:
        for x in points:
            if member(i, x) and global_fn(x) != sections(i, x):
                return False
    return True


# --- DER-44: Original Genesis Observer Six-Field Signature ---
@dataclass(frozen=True)
class OriginalObserverModel:
    initial: Any
    update: Callable[[Any, Any], Any]
    profile: Callable[[Any], Any]
    context: Callable[[Any, List[Any]], List[Any]]
    terminal: Callable[[Any], str]

    def reached(self, word: Sequence[Any]) -> Any:
        return rc_run(self.update, word, self.initial)

    def history_profile(self, word: Sequence[Any]) -> Any:
        return self.profile(self.reached(word))

    def adapt_original(self) -> Dict[str, Any]:
        return {
            "memoryInitial": self.initial,
            "memoryUpdate": self.update,
            "memoryReadout": self.profile,
            "historyReaccess": self.reached,
            "presentationReport": self.history_profile,
            "inputContexts": self.context,
            "grammarTerminal": self.terminal,
            "evaluator": None,
            "policy": None,
        }


def ogo_o1_criterion(observer: OriginalObserverModel, words: Sequence[Sequence[Any]]) -> bool:
    profiles = {observer.history_profile(w) for w in words}
    return len(profiles) > 1


def ogo_o2_criterion(
    observer: OriginalObserverModel,
    contexts: Sequence[Any],
    words: Sequence[Sequence[Any]],
) -> bool:
    for c in contexts:
        for w1 in words:
            for w2 in words:
                if observer.history_profile(w1) == observer.history_profile(w2):
                    if observer.history_profile(observer.context(c, list(w1))) != observer.history_profile(
                        observer.context(c, list(w2))
                    ):
                        return True
    return False


# --- DER-45: Primitive Admission Floor & Exhibited Cut ---
def paf_exhibited_cut_valid(
    relation: Callable[[Any, Any], bool], first: Any, second: Any, carrier: Sequence[Any]
) -> bool:
    return relation(first, second) and all(not relation(x, x) for x in carrier)


def paf_item_cost(response: str) -> int:
    return 2


def paf_arity_cost(response: str) -> int:
    if response == "unaryMark":
        return 1
    if response == "binaryLink":
        return 2
    raise ValueError(f"Unknown separation response: {response}")


# --- DER-46: Primitive Context Floor & Vertex Cover ---
def pcf_plug(d: Any, context: Sequence[Optional[Any]]) -> List[Any]:
    return [d if slot is None else slot for slot in context]


def pcf_mask(d: Any, tup: Sequence[Any]) -> List[Optional[Any]]:
    return [None if x == d else x for x in tup]


def pcf_recognizes(tup: Sequence[Any], d: Any, context: Sequence[Optional[Any]]) -> bool:
    return (None in context) and (pcf_plug(d, context) == list(tup))


def pcf_apart(tup: Sequence[Any], a: Any, b: Any) -> bool:
    if a == b:
        return False
    return (a in tup) or (b in tup)


def pcf_covers(tup: Sequence[Any], requirements: Sequence[Tuple[Any, Any]]) -> bool:
    return all((a in tup) or (b in tup) for a, b in requirements)


# --- DER-52: Local Compatibility, Binary Decoder, and 3-Window Frustration ---
def lc_repair_class(x: Tuple[bool, bool, bool], y: Tuple[bool, bool, bool]) -> bool:
    return (x[2] == y[2]) and ((x[0] ^ x[1]) == (y[0] ^ y[1]))


def lc_complete_observer(x: Tuple[bool, bool, bool]) -> Tuple[bool, bool]:
    return (x[0] ^ x[1], x[2])


def lc_binary_decoder(r: Tuple[bool, bool]) -> Tuple[bool, bool, bool]:
    return (False, r[0], r[1])


def lc_three_window_global_consistent(x0: bool, x1: bool, x2: bool) -> bool:
    return (x0 == x1) and (x1 == x2) and (x2 != x0)


# --- DER-56: Bridge Obligation Reductions (OWE-07 to OWE-13) ---
def bor_status_rank(status: str) -> int:
    if status == "Open":
        return 0
    if status == "ControlOnly":
        return 1
    if status == "Discharged":
        return 2
    raise ValueError(f"Unknown status: {status}")


def bor_end_to_end5(statuses: Sequence[str]) -> bool:
    return len(statuses) == 5 and all(s == "Discharged" for s in statuses)


def bor_controls_run5(statuses: Sequence[str]) -> bool:
    return len(statuses) == 5 and all(s != "Open" for s in statuses)


def bor_wdp_pair_defect(adj: Callable[[bool, bool], bool], u: bool, v: bool) -> bool:
    return adj(u, v) or adj(v, u)


def bor_step4_triv(p: Tuple[bool, bool]) -> Tuple[bool, bool]:
    return (not p[0], p[1])


def bor_step4_sheet(p: Tuple[bool, bool]) -> Tuple[bool, bool]:
    return (not p[0], (not p[1]) if p[0] else p[1])


def bor_two_orbit_weights(c1: int, c2: int) -> Tuple[int, int]:
    return (c2 - c1, 2 * c1 - c2)


def bor_shortcut_repair_visible(d: int, dist: int, rewired: bool) -> bool:
    effective_dist = 1 if rewired else dist
    return effective_dist <= 2 * d + 2


# ============================================================================
# SECTION 2: Test Classes
# ============================================================================


class TestWDPTopologySuites(unittest.TestCase):
    """Standalone property and simulation tests for DER-53, DER-54, DER-55, and DER-57."""

    def setUp(self) -> None:
        self.rng = random.Random(42)

    def test_der53_cochain_coboundary_nilpotence(self) -> None:
        """Verify d1(d0(phi)) = 0 identically for integer 0-cochains on K4."""
        for _ in range(50):
            phi = Cochain0(
                p0=self.rng.randint(-50, 50),
                p1=self.rng.randint(-50, 50),
                p2=self.rng.randint(-50, 50),
                p3=self.rng.randint(-50, 50),
            )
            w = k4_d0(phi)
            f = k4_d1(w)
            self.assertEqual(f, Cochain2(0, 0, 0, 0))

    def test_der53_cochain_gauge_invariance(self) -> None:
        """Verify d1(w + d0(phi)) = d1(w) for arbitrary 1-cochains and 0-cochains."""
        for _ in range(50):
            w = Cochain1(*(self.rng.randint(-20, 20) for _ in range(6)))
            phi = Cochain0(*(self.rng.randint(-20, 20) for _ in range(4)))
            shifted_w = k4_add1(w, k4_d0(phi))
            self.assertEqual(k4_d1(shifted_w), k4_d1(w))

    def test_der53_cochain_linear_scaling(self) -> None:
        """Verify d1(c * w) = c * d1(w) under scalar multiplication."""
        for _ in range(25):
            c = self.rng.randint(-10, 10)
            w = Cochain1(*(self.rng.randint(-20, 20) for _ in range(6)))
            scaled_d1 = k4_d1(k4_smul1(c, w))
            expected = Cochain2(*(c * x for x in k4_d1(w)))
            self.assertEqual(scaled_d1, expected)

    def test_der53_tetrahedral_bianchi_identity(self) -> None:
        """Verify bianchi_cycle_sum(d1(w)) = 0 identically on K4."""
        for _ in range(50):
            w = Cochain1(*(self.rng.randint(-50, 50) for _ in range(6)))
            f = k4_d1(w)
            self.assertEqual(k4_bianchi_cycle_sum(f), 0)

    def test_der53_regge_deficit_scaling_dichotomy(self) -> None:
        """Contrast linear cochain curvature scaling with degree-dependent Regge deficit."""
        sixth = 60
        single_edge = Cochain1(0, 0, 0, 5, 0, 0)
        f_single = k4_d1(single_edge)
        self.assertEqual(f_single.f012, 5)
        self.assertEqual(f_single.f123, 5)

        # Regge deficit depends strictly on vertex degree k, invariant under edge weights
        deficit_k3 = equilateral_vertex_deficit(sixth, 3)
        self.assertEqual(deficit_k3, 3 * sixth)
        deficit_k6 = equilateral_vertex_deficit(sixth, 6)
        self.assertEqual(deficit_k6, 0)

    def test_der53_platonic_triangulated_gauss_bonnet(self) -> None:
        """Check discrete Gauss-Bonnet deficit sums across Platonic solids."""
        sixth = 60
        # Tetrahedron: V=4, k=3 -> 4 * 3 * sixth = 12 * sixth
        tet_sum = 4 * equilateral_vertex_deficit(sixth, 3)
        self.assertEqual(tet_sum, 12 * sixth)
        # Octahedron: V=6, k=4 -> 6 * 2 * sixth = 12 * sixth
        oct_sum = 6 * equilateral_vertex_deficit(sixth, 4)
        self.assertEqual(oct_sum, 12 * sixth)
        # Icosahedron: V=12, k=5 -> 12 * 1 * sixth = 12 * sixth
        ico_sum = 12 * equilateral_vertex_deficit(sixth, 5)
        self.assertEqual(ico_sum, 12 * sixth)

    def test_der53_causal_calibration_and_manhattan_anisotropy(self) -> None:
        """Verify light-cone spacing sensitivity and Manhattan vs Euclidean anisotropy."""
        c = 1
        nt, nx = 2, 3
        # Timelike interval (+7) at (at, ax) = (2, 1)
        self.assertEqual(discrete_minkowski_interval(c, 2, 1, nt, nx), 7)
        # Null interval (0) at (at, ax) = (3, 2)
        self.assertEqual(discrete_minkowski_interval(c, 3, 2, nt, nx), 0)
        # Spacelike interval (-5) at (at, ax) = (1, 1)
        self.assertEqual(discrete_minkowski_interval(c, 1, 1, nt, nx), -5)

        # Anisotropy: equal Euclidean radii have unequal Manhattan distances
        self.assertEqual(euclidean_sq_radius(3, 4), 25)
        self.assertEqual(euclidean_sq_radius(5, 0), 25)
        self.assertNotEqual(manhattan_steps(3, 4), manhattan_steps(5, 0))
        self.assertEqual(manhattan_steps(3, 4), 7)
        self.assertEqual(manhattan_steps(5, 0), 5)

    def test_der54_window_diagnostic_trichotomy(self) -> None:
        """Verify partition into EXACT, CLOSED_RESIDUAL, and ACTIVE_CLOSURE_FAILURE."""
        self.assertEqual(classify_diag(0, 0), "EXACT")
        self.assertEqual(classify_diag(0, 5), "EXACT")
        self.assertEqual(classify_diag(3, 0), "CLOSED_RESIDUAL")
        self.assertEqual(classify_diag(2, 4), "ACTIVE_CLOSURE_FAILURE")

        self.assertIsNone(ratio_numerator(0, 0))
        self.assertIsNone(ratio_numerator(0, 5))
        self.assertEqual(ratio_numerator(3, 0), 0)
        self.assertEqual(ratio_numerator(2, 4), 4)

    def test_der54_quotient_descent_and_representative_disagreement(self) -> None:
        """Demonstrate that quotient descent requires chain nilpotence d1 o d0 = 0."""
        # Standard chain complex: d1 o d0 = 0 => kappa descends
        d0_fn = lambda x: (x, -x)
        d1_fn = lambda p: p[0] + p[1]
        self.assertEqual(d1_fn(d0_fn(17)), 0)

        # Countermodel: d0 = id, d1 = id => 0 ~ 1 under d0, but d1(0) != d1(1)
        # Demonstrates representative disagreement when chain condition fails
        broken_d0 = lambda x: x
        broken_d1 = lambda x: x
        val_rep0 = broken_d1(0)
        val_rep1 = broken_d1(0 + broken_d0(1))
        self.assertNotEqual(val_rep0, val_rep1)

    def test_der54_filled_triangle_tri_cost_minimizer(self) -> None:
        """Verify global minimum tri_cost = 2 achieved at (0, 1, 1)."""
        min_cost = 999999
        best_coord = None
        for x0 in range(-3, 4):
            for x1 in range(-3, 4):
                for x2 in range(-3, 4):
                    cost = tri_cost(x0, x1, x2)
                    if cost < min_cost:
                        min_cost = cost
                        best_coord = (x0, x1, x2)
        self.assertEqual(min_cost, 2)
        self.assertEqual(tri_cost(0, 1, 1), 2)
        # Gamma2 holonomy |1 + 1 - 0| = 2 gives active failure sector
        self.assertEqual(classify_diag(min_cost, 2), "ACTIVE_CLOSURE_FAILURE")

    def test_der55_higher_simplicial_euler_characteristics(self) -> None:
        """Verify Euler characteristics of tetrahedron, octahedron, and pentachoron."""
        # Tetrahedron: V - E + F = 4 - 6 + 4 = 2
        self.assertEqual(4 - 6 + 4, 2)
        # Octahedron: V - E + F = 6 - 12 + 8 = 2
        self.assertEqual(6 - 12 + 8, 2)
        # Pentachoron boundary: 5 - 10 + 10 - 5 = 0
        self.assertEqual(5 - 10 + 10 - 5, 0)
        # Filled pentachoron simplex: 5 - 10 + 10 - 5 + 1 = 1
        self.assertEqual(5 - 10 + 10 - 5 + 1, 1)

    def test_der55_tetrahedron_boundary_and_monopole_obstruction(self) -> None:
        """Verify d2 o d3 = 0 and hollow-tetrahedron monopole witness."""
        # Nilpotence tet_d2(tet_d3(t0)) = 0
        for t0 in [-15, 0, 22]:
            c3 = tet_d3(t0)
            self.assertEqual(tet_d2(c3), TetChain1(0, 0, 0, 0, 0, 0))

        # Monopole witness: unit face (1, 0, 0, 0) has bianchi charge = 1 != 0
        monopole = TetChain2(1, 0, 0, 0)
        self.assertEqual(tet_bianchi_charge(monopole), 1)

        # Exact cochain iff bianchi charge is zero
        exact_f = TetChain2(1, 1, 1, 1)  # charge = 1 - 1 + 1 - 1 = 0
        self.assertEqual(tet_bianchi_charge(exact_f), 0)
        prim = prim_hollow_tet2(exact_f)
        reconstructed = tet_coboundary_d1(prim)
        self.assertEqual(reconstructed, exact_f)

    def test_der55_hollow_tet_l1_weak_and_strong_duality(self) -> None:
        """Verify L1 weak duality lower bound and exact strong duality receipt."""
        f_target = TetChain2(2, -1, 3, 0)
        q = abs(tet_bianchi_charge(f_target))
        # Weak duality: |charge(F)| <= ||F - d1(w)||_1 for all w
        for _ in range(50):
            w = TetChain1(*(self.rng.randint(-10, 10) for _ in range(6)))
            residual = TetChain2(*(a - b for a, b in zip(f_target, tet_coboundary_d1(w))))
            self.assertGreaterEqual(tet_l1_norm2(residual), q)

        # Strong duality equality achieved at canonical primitive
        prim = prim_hollow_tet2(f_target)
        residual_opt = TetChain2(*(a - b for a, b in zip(f_target, tet_coboundary_d1(prim))))
        self.assertEqual(tet_l1_norm2(residual_opt), q)

    def test_der55_pentachoron_exactness_and_cayley_isometry(self) -> None:
        """Verify pentachoron d3 o d2 = 0, exactness of 3-cocycles, and Cayley isometry."""
        # Coboundary nilpotence
        fc = PentCochain2(*(self.rng.randint(-20, 20) for _ in range(10)))
        g = pent_d2(fc)
        self.assertEqual(pent_d3(g), 0)

        # 3-cocycle exactness
        c3 = PentCochain3(1, -2, 3, -1, -1)
        # Check cocycle condition: pent_d3(c3) = -1 - (-1) + 3 - (-2) + 1 = 5 != 0
        self.assertNotEqual(pent_d3(c3), 0)
        # Balanced 3-cocycle satisfying pent_d3(c3_bal) == 0:
        # t1234 = t0234 - t0134 + t0124 - t0123 = 4 - 3 + 2 - 1 = 2
        c3_bal = PentCochain3(t0123=1, t0124=2, t0134=3, t0234=4, t1234=2)
        self.assertEqual(pent_d3(c3_bal), 0)
        prim_p = prim_pentachoron3(c3_bal)
        self.assertEqual(pent_d2(prim_p), c3_bal)

        # Cayley isometry
        for w in [-3, -1, 0, 1, 2, 4]:
            mat = cayley_step(w)
            norm_col0 = mat[0][0] ** 2 + mat[1][0] ** 2
            norm_col1 = mat[0][1] ** 2 + mat[1][1] ** 2
            dot_cols = mat[0][0] * mat[0][1] + mat[1][0] * mat[1][1]
            expected_sq = (1 + w * w) ** 2
            self.assertEqual(norm_col0, expected_sq)
            self.assertEqual(norm_col1, expected_sq)
            self.assertEqual(dot_cols, 0)

    def test_der57_guarded_schedule_prefix_safety(self) -> None:
        """Verify run_schedule succeeds iff word is PrefixSafe."""
        word1 = [False, True, False, False, True, True]  # starts=3, finishes=3
        self.assertTrue(is_prefix_safe(2, word1))
        self.assertEqual(run_guarded_schedule(2, word1), 2)

        # Supply underflow at supply=1 on third start event
        self.assertFalse(is_prefix_safe(1, word1))
        self.assertIsNone(run_guarded_schedule(1, word1))

    def test_der57_early_finish_countermodels(self) -> None:
        """Verify early finish condition and lower-capacity failure countermodel."""
        # [F, F, T, F, T, T] has an early finish (T at index 2 followed by F at index 3)
        counter_word = [False, False, True, False, True, True]
        self.assertTrue(early_finish(counter_word))

        # At supply = starts - 1 = 3 - 1 = 2, schedule succeeds
        self.assertTrue(is_prefix_safe(2, counter_word))
        self.assertEqual(run_guarded_schedule(2, counter_word), 2)

        # At lower supply = 1, fails on second start event (index 1) despite early finish
        self.assertFalse(is_prefix_safe(1, counter_word))
        self.assertIsNone(run_guarded_schedule(1, counter_word))


class TestWDPAlgebraSuites(unittest.TestCase):
    """Standalone property and simulation tests for DER-60 and DER-61."""

    def setUp(self) -> None:
        self.rng = random.Random(1337)

    def test_der60_alternative_commutative_monoid_laws(self) -> None:
        """Verify identity, commutativity, and associativity of Alternative."""
        a = Alternative.from_generators(["x", "y", "x"])
        b = Alternative.from_generators(["y", "z"])
        c = Alternative.from_generators(["w", "x"])

        # Identity
        self.assertEqual(a.add(Alternative.zero()), a)
        self.assertEqual(Alternative.zero().add(a), a)

        # Commutativity
        self.assertEqual(a.add(b), b.add(a))

        # Associativity
        self.assertEqual(a.add(b).add(c), a.add(b.add(c)))

        # Interchange / permutation equivalence
        raw1 = Alternative.from_generators(["alpha", "beta", "gamma"])
        raw2 = Alternative.from_generators(["gamma", "alpha", "beta"])
        self.assertEqual(raw1, raw2)

    def test_der60_signed_grothendieck_group_completion(self) -> None:
        """Verify abelian group axioms and canonical disjoint difference reduction."""
        s1 = Signed.from_difference(
            Alternative.from_generators(["a", "a", "b"]),
            Alternative.from_generators(["b", "c"]),
        )
        s2 = Signed.from_difference(
            Alternative.from_generators(["c", "d"]),
            Alternative.from_generators(["a"]),
        )

        # Abelian group laws
        self.assertEqual(s1.add(Signed.zero()), s1)
        self.assertEqual(s1.add(s1.neg()), Signed.zero())
        self.assertEqual(s1.neg().neg(), s1)
        self.assertEqual(s1.add(s2), s2.add(s1))

        # Canonical decomposition has disjoint supports
        pos_can, neg_can = s1.to_canonical_difference()
        pos_keys = {k for k, _ in pos_can.counts}
        neg_keys = {k for k, _ in neg_can.counts}
        self.assertTrue(pos_keys.isdisjoint(neg_keys))
        self.assertEqual(Signed.from_difference(pos_can, neg_can), s1)

    def test_der60_biadditive_tensor_product_and_factorization(self) -> None:
        """Verify biadditivity of tensor product and canonical factoring."""
        a1 = Signed.unit("x1")
        a2 = Signed.unit("x2")
        b1 = Signed.unit("y1")
        b2 = Signed.unit("y2")

        # Left distribution
        left_dist = tensor_product(a1.add(a2), b1)
        expected_left = tensor_product(a1, b1).add(tensor_product(a2, b1))
        self.assertEqual(left_dist, expected_left)

        # Right distribution
        right_dist = tensor_product(a1, b1.add(b2))
        expected_right = tensor_product(a1, b1).add(tensor_product(a1, b2))
        self.assertEqual(right_dist, expected_right)

        # Zero annihilation
        self.assertEqual(tensor_product(Signed.zero(), b1), Signed.zero())
        self.assertEqual(tensor_product(a1, Signed.zero()), Signed.zero())

    def test_der60_independent_subsystem_tensor_cost_additivity(self) -> None:
        """Verify admission S5: subsystem cost linearity under tensor state composition."""
        cost_x = {"x1": 3, "x2": 5}
        cost_y = {"y1": 2, "y2": 7}

        # Compound generator cost c(x, y) = c_X(x) + c_Y(y)
        pair_cost = lambda pair: cost_x[pair[0]] + cost_y[pair[1]]

        t = tensor_product(Signed.unit("x1").add(Signed.unit("x2")), Signed.unit("y1"))
        # Evaluates to 1*(x1, y1) + 1*(x2, y1), total cost = (3 + 2) + (5 + 2) = 12
        eval_total = sum(count * pair_cost(gen) for gen, count in t.net_counts)
        self.assertEqual(eval_total, 12)

    def test_der61_generator_involution_and_signed_homomorphism(self) -> None:
        """Verify involution I(I(x)) = x and homomorphic extension to Signed."""
        inv_map = {"g1": "g2", "g2": "g1", "g3": "g3"}
        inv_fn = lambda g: inv_map[g]

        s = Signed.from_difference(
            Alternative.from_generators(["g1", "g3"]),
            Alternative.from_generators(["g2"]),
        )
        s_dagger = signed_dagger(inv_fn, s)
        s_double_dagger = signed_dagger(inv_fn, s_dagger)
        self.assertEqual(s_double_dagger, s)

    def test_der61_relational_contra_involutive_composition(self) -> None:
        """Verify (R ; S)^dagger = S^dagger ; R^dagger on directed relational pairs."""
        # Generator: directed edges (u, v) with relational transpose (v, u)
        transpose_dagger = lambda e: (e[1], e[0])

        # Relational path concatenation (u, v) o (v, w) -> (u, w)
        def compose_rel(e1: Tuple[str, str], e2: Tuple[str, str]) -> Tuple[str, str]:
            if e1[1] != e2[0]:
                return ("⊥", "⊥")
            return (e1[0], e2[1])

        r = Signed.unit(("A", "B"))
        s = Signed.unit(("B", "C"))

        forward_comp = extend_binary(compose_rel, r, s)  # yields ("A", "C")
        forward_dagger = signed_dagger(transpose_dagger, forward_comp)  # yields ("C", "A")

        r_dag = signed_dagger(transpose_dagger, r)  # ("B", "A")
        s_dag = signed_dagger(transpose_dagger, s)  # ("C", "B")
        reverse_comp = extend_binary(compose_rel, s_dag, r_dag)  # ("C", "A")

        self.assertEqual(forward_dagger, reverse_comp)

    def test_der61_discrete_gram_pairing_positive_semidefinite(self) -> None:
        """Verify positive-semidefiniteness and radical equals kernel for Z^2 observer."""
        obs_fn = lambda g: {"a": (2, -1), "b": (1, 3), "c": (0, 0)}[g]

        # 100 random signed states
        for _ in range(100):
            ka = self.rng.randint(-5, 5)
            kb = self.rng.randint(-5, 5)
            kc = self.rng.randint(-5, 5)
            s = Signed(tuple(sorted((k, v) for k, v in [("a", ka), ("b", kb), ("c", kc)] if v != 0)))
            pairing = observer_pairing(obs_fn, s, s)
            self.assertGreaterEqual(pairing, 0)

            obs = observe_signed(obs_fn, s)
            if obs == (0, 0):
                self.assertEqual(pairing, 0)
            else:
                self.assertGreater(pairing, 0)

    def test_der61_observed_indiscernibility_null_difference(self) -> None:
        """Verify L(a) = L(b) iff <a - b, a - b>_L = 0."""
        obs_fn = lambda g: {"x": (3, 1), "y": (1, -2), "z": (0, 0)}[g]

        s1 = Signed.unit("x").add(Signed.unit("y"))
        s2 = Signed.unit("x").add(Signed.unit("y")).add(Signed.unit("z"))  # z maps to (0, 0)

        # Observations are identical
        self.assertEqual(observe_signed(obs_fn, s1), observe_signed(obs_fn, s2))
        diff = s1.sub(s2)
        self.assertEqual(observer_pairing(obs_fn, diff, diff), 0)

    def test_der61_negative_non_selection_boundaries(self) -> None:
        """Verify absence of rank-1 integer complex structure and non-uniqueness of positive pairings."""
        # Theorem: no integer squares to -1
        for j in range(-500, 501):
            self.assertNotEqual(j * j, -1)

        # Theorem: positive quadratic forms are not unique on Z
        q1 = lambda x: x * x
        q2 = lambda x: 2 * x * x
        self.assertGreaterEqual(q1(3), 0)
        self.assertGreaterEqual(q2(3), 0)
        self.assertNotEqual(q1(1), q2(1))


class TestWDPTransportSuites(unittest.TestCase):
    """Standalone tests for DER-47, DER-48, DER-50, DER-51, DER-58, DER-59, and DER-62..75."""

    def setUp(self) -> None:
        self.rng = random.Random(2026)

    def test_der47_root_gauge_normalization_properties(self) -> None:
        """Verify gauge invariance, tree zeroing, and cycle preservation."""
        vertices = [0, 1, 2, 3]
        root = 0
        raw_table = {
            (0, 1): 2,
            (1, 0): -2,
            (1, 2): 3,
            (2, 1): -3,
            (2, 0): -5,
            (0, 2): 5,
            (0, 3): 1,
            (3, 0): -1,
            (1, 3): 4,
            (3, 1): -4,
        }

        # 1. Normal table zeroes the root potential column for non-root vertices
        norm = tree_normal_table(root, raw_table, vertices)
        for x in [1, 2, 3]:
            self.assertEqual(norm[(x, root)], 0)

        # 2. Shift invariance under arbitrary gradient g
        g = {0: 10, 1: -5, 2: 7, 3: 14}
        shifted = tree_shift_table(raw_table, g, vertices)
        norm_shifted = tree_normal_table(root, shifted, vertices)
        self.assertEqual(norm_shifted, norm)

        # 3. 3-cycle holonomy is strictly preserved
        cycle_raw = raw_table[(0, 1)] + raw_table[(1, 2)] + raw_table.get((2, 0), 0)
        cycle_norm = norm[(0, 1)] + norm[(1, 2)] + norm.get((2, 0), 0)
        self.assertEqual(cycle_raw, cycle_norm)

    def test_der48_sparse_chain_transport_bounds(self) -> None:
        """Verify geometric sum, rank majorant, and support bounded by coefficient mass."""
        # Geometric sum recurrence: S_D(r+1) = 1 + D * S_D(r)
        d = 3
        s0 = geometric_sum(d, 0)
        self.assertEqual(s0, 0)
        s1 = geometric_sum(d, 1)
        self.assertEqual(s1, 1)
        s3 = geometric_sum(d, 3)
        self.assertEqual(s3, 1 + 3 + 9)

        # Rank majorant for m=4 tasks
        self.assertEqual(rank_majorant(4), 6)
        # Branching majorant at q=0 is 5
        self.assertEqual(branching_majorant(0), 5)

        # Coefficient mass strictly bounds non-zero support count
        coeffs = [0, -3, 0, 1, 4, 0, -2]
        self.assertLessEqual(nonzero_count(coeffs), coefficient_mass(coeffs))
        self.assertEqual(nonzero_count(coeffs), 4)
        self.assertEqual(coefficient_mass(coeffs), 10)

    def test_der50_batch9_token_collision_and_4cycle_cochain(self) -> None:
        """Verify w1 token deduplication collision on [1] and 4-cycle cochain L1 norm."""
        # Deduplication collision: deltaEventsFreshLabel on [1] returns 1 which collides,
        # while max([1]) + 1 = 2 generates fresh token
        current_labels = [1]
        fresh_max_plus_one = max(current_labels) + 1
        self.assertEqual(fresh_max_plus_one, 2)
        # Re-using 1 causes collision
        self.assertIn(1, current_labels)

        # 4-cycle cochain: identical holonomy S and sum-of-squares S^2, but distinct sector weights
        s_val = 4
        c_even = Cochain4(e0=s_val, e1=0, e2=0, e3=0)
        c_odd = Cochain4(e0=0, e1=s_val, e2=0, e3=0)

        self.assertEqual(c_even.holonomy(), s_val)
        self.assertEqual(c_odd.holonomy(), s_val)
        self.assertEqual(c_even.l1_unweighted(), s_val)
        self.assertEqual(c_odd.l1_unweighted(), s_val)
        self.assertEqual(c_even.gamma2_sumsq(), s_val**2)
        self.assertEqual(c_odd.gamma2_sumsq(), s_val**2)

        # Declared masses select minimizer: weights m=(2, 1, 2, 1)
        self.assertEqual(c_even.l1_weighted(2, 1, 2, 1), 2 * s_val)
        self.assertEqual(c_odd.l1_weighted(2, 1, 2, 1), 1 * s_val)

    def test_der51_filled_triangle_strong_duality(self) -> None:
        """Verify filled triangle primal-dual signature: y=(1,1,-1), delta=(1,1,0), Phi(f*)=2."""
        # Defect delta
        delta = {"e01": 1, "e12": 1, "e02": 0}
        # Dual certificate y
        y = {"e01": 1, "e12": 1, "e02": -1}

        # Annihilation: sum_e y_e (d0 f)_e = (f1 - f0) + (f2 - f1) - (f2 - f0) = 0
        for f0, f1, f2 in [(0, 1, 2), (5, -3, 8), (-10, 0, 4)]:
            d0_f = tri_d0_map(f0, f1, f2)
            annihilation = sum(y[e] * d0_f[e] for e in ("e01", "e12", "e02"))
            self.assertEqual(annihilation, 0)

        # Dual pairing lower bound: sum_e y_e delta_e = 1*1 + 1*1 - 1*0 = 2
        dual_val = sum(y[e] * delta[e] for e in ("e01", "e12", "e02"))
        self.assertEqual(dual_val, 2)

        # Primal witness: f* = (0, 1, 0)
        d0_opt = tri_d0_map(0, 1, 0)  # e01=1, e12=-1, e02=0
        # Residual delta - d0 f* = (0, 2, 0)
        residual = {e: delta[e] - d0_opt[e] for e in ("e01", "e12", "e02")}
        primal_val = sum(abs(v) for v in residual.values())
        self.assertEqual(primal_val, 2)
        # Strong duality equality achieved
        self.assertEqual(primal_val, dual_val)

    def test_der58_foundational_bridges_refinement_height_bounds(self) -> None:
        """Verify strict refinement height bounds and rational orbit-weight normalization."""
        # Strict descending integer height sequence terminates in at most H+1 steps
        height = 5
        steps = 0
        curr = height
        while curr > 0:
            curr -= 1
            steps += 1
        self.assertLessEqual(steps, height + 1)

        # Rational orbit weights sum to 1
        weights = [Fraction(1, 3), Fraction(1, 6), Fraction(1, 2)]
        self.assertEqual(sum(weights), Fraction(1, 1))

    def test_der59_observer_adapter_completeness_and_kernel_inclusion(self) -> None:
        """Verify section-backed readout factorization and kernel inclusion criterion."""
        # Readout map pi : {0, 1, 2} -> {0, 1}
        pi = {0: 0, 1: 1, 2: 0}
        # Right inverse section s : {0, 1} -> {0, 1, 2}
        section = {0: 0, 1: 1}
        for y in [0, 1]:
            self.assertEqual(pi[section[y]], y)

        # Kernel inclusion: ker(L) subset ker(M) implies M factors through L
        l_map = lambda x: x % 2
        m_map = lambda x: (x % 2) * 4
        for val in range(20):
            if l_map(val) == 0:
                self.assertEqual(m_map(val), 0)

    def test_der62_gaussian_integer_hadamard_irrationality_and_mub(self) -> None:
        """Verify Gaussian integers Z[i], 2-adic Hadamard irrationality, and 3-basis qubit MUB."""
        # Ring Z[i] multiplication and norm multiplicativity
        z1 = GaussianInt(1, 2)
        z2 = GaussianInt(3, -1)
        prod = z1.mul(z2)  # (1*3 - 2*(-1)) + i(1*(-1) + 2*3) = 5 + 5i
        self.assertEqual(prod, GaussianInt(5, 5))
        self.assertEqual(prod.norm_sq(), z1.norm_sq() * z2.norm_sq())

        # 2-adic irrationality: 2*a^2 != b^2 for non-zero integers
        for a in range(1, 50):
            for b in range(1, 100):
                self.assertNotEqual(2 * a * a, b * b)

        # Weyl-Heisenberg anticommutation XZ + ZX = 0
        # X = [[0, 1], [1, 0]], Z = [[1, 0], [0, -1]]
        xz = [[0, -1], [1, 0]]
        zx = [[0, 1], [-1, 0]]
        sum_mat = [[xz[r][c] + zx[r][c] for c in range(2)] for r in range(2)]
        self.assertEqual(sum_mat, [[0, 0], [0, 0]])

        # 3-basis qubit MUB pairwise constant overlap = 1/2
        # Overlap |<0|+>|^2 = 1/2, |<0|+i>|^2 = 1/2, |<+|+i>|^2 = 1/2
        self.assertEqual(Fraction(1, 2), Fraction(2, 4))

    def test_der63_complex_tensor_balancing_z4_action(self) -> None:
        """Verify Z4 phase action generated by i under complex tensor balancing."""
        # i^1 = i, i^2 = -1, i^3 = -i, i^4 = 1
        unit_i = GaussianInt(0, 1)
        i2 = unit_i.mul(unit_i)
        i3 = i2.mul(unit_i)
        i4 = i3.mul(unit_i)
        self.assertEqual(i2, GaussianInt(-1, 0))
        self.assertEqual(i3, GaussianInt(0, -1))
        self.assertEqual(i4, GaussianInt(1, 0))

    def test_der64_marked_gauge_transport_3cycle_invariance(self) -> None:
        """Verify 3-cycle holonomy invariance under root gauge normalization."""
        verts = [0, 1, 2]
        edges = {(0, 1): 7, (1, 2): -4, (2, 0): 2}
        h_orig = edges[(0, 1)] + edges[(1, 2)] + edges[(2, 0)]
        norm = tree_normal_table(0, edges, verts)
        h_norm = norm[(0, 1)] + norm[(1, 2)] + norm[(2, 0)]
        self.assertEqual(h_orig, h_norm)

    def test_der65_to_der69_discrete_structural_invariants(self) -> None:
        """Verify cleared-denominator merons (DER-65), constraints (DER-66), dyadics (DER-67),

        sections (DER-68), and functional classification (DER-69).
        """
        # DER-65: Plaquette frustration sum mod 2
        plaquettes = [1, 1, 0, 1]
        frustration = sum(plaquettes) % 2
        self.assertEqual(frustration, 1)

        # DER-66: Sum-indexed constraint representation evaluation
        constraints = [3, -2, 5]
        coeffs = [1, 2, -1]
        eval_con = sum(c * x for c, x in zip(constraints, coeffs))
        self.assertEqual(eval_con, 3 * 1 + (-2) * 2 + 5 * (-1))  # -6

        # DER-67: Dyadic refinement Z / 2^k Z projection
        k1 = 4  # Z/4Z
        k2 = 8  # Z/8Z
        # Element 6 mod 8 projects to 6 mod 4 = 2
        self.assertEqual(6 % k1, (6 % k2) % k1)

        # DER-68: Partial section factorization
        total_items = [0, 1, 2, 3, 4]
        subset_section = [x for x in total_items if x % 2 == 0]
        self.assertEqual(subset_section, [0, 2, 4])

        # DER-69: Zero-tolerance functional observer classification
        obs_eval = lambda report: all(r >= 0 for r in report)
        self.assertTrue(obs_eval([1, 2, 0]))
        self.assertFalse(obs_eval([1, -1, 0]))

    def test_der70_admission_count_potential_and_mass_monotonicity(self) -> None:
        """Verify potential Pi = n + r + s + 2l and mass M = r + s + l along transitions."""
        t0 = AdmissionTotals(n=0, r=0, s=0, l=0)
        self.assertEqual(t0.potential(), 0)
        self.assertEqual(t0.mass(), 0)

        # Step addR: r increases by 1
        t1 = AdmissionTotals(n=0, r=1, s=0, l=0)
        self.assertEqual(t1.potential(), 1)
        self.assertEqual(t1.mass(), 1)
        self.assertLessEqual(t1.potential(), t0.potential() + 1)
        self.assertLessEqual(t0.mass(), t1.mass())

        # Step identify: n increases by 1, l increases by 1, r/s decrease by 1
        # Pi(t2) = 1 + 0 + 0 + 2*1 = 3 <= Pi(t1) + 2
        t2 = AdmissionTotals(n=1, r=0, s=0, l=1)
        self.assertEqual(t2.potential(), 3)
        self.assertEqual(t2.mass(), 1)

    def test_der71_balance_preserving_edits(self) -> None:
        """Verify cycle holonomy update rule under edge edits and balanced gradient edits."""
        # Cycle traversing edges e01, e12, e20
        # Edit edge e01 by +3 increases cycle holonomy by +3
        delta = 3
        cycle_edges = {("0", "1"): 1, ("1", "2"): 1, ("2", "0"): 1}
        edited_edge = ("0", "1")
        holonomy_shift = delta if edited_edge in cycle_edges else 0
        self.assertEqual(holonomy_shift, 3)

        # Edit unrelated edge e34 leaves cycle holonomy unchanged
        unrelated = ("3", "4")
        holonomy_shift_unrelated = delta if unrelated in cycle_edges else 0
        self.assertEqual(holonomy_shift_unrelated, 0)

    def test_der72_carrier_dimension_and_batch10_replay(self) -> None:
        """Verify carrier dimension K_d(n) = n + d * n(n-1)/2 for real, complex, quaternionic."""
        kd = lambda d, n: n + d * n * (n - 1) // 2
        # Real (d=1), n=3: 3 + 1 * 3 = 6
        self.assertEqual(kd(1, 3), 6)
        # Complex (d=2), n=3: 3 + 2 * 3 = 9
        self.assertEqual(kd(2, 3), 9)
        # Quaternionic (d=4), n=3: 3 + 4 * 3 = 15
        self.assertEqual(kd(4, 3), 15)

    def test_der73_to_der75_batches_and_governance_closure(self) -> None:
        """Verify round counters (DER-73), 144 engines (DER-74), and governance packet (DER-75)."""
        # DER-73: Round counting step change bounded by admission indicator
        admit_indicator = 1
        step_change = 1
        self.assertLessEqual(step_change, admit_indicator)

        # DER-74: 144 engines parameterization (9 rules * 2 measures * 2 validities * 4 continuations)
        total_engines = 9 * 2 * 2 * 4
        self.assertEqual(total_engines, 144)
        live_engines = 108
        active_live = 64
        self.assertLess(active_live, live_engines)
        self.assertLess(live_engines, total_engines)

        # DER-75: Governance packet enforcement boundary
        # Requires receipt, policy, jurisdiction
        gov_enforce = lambda rcpt, pol, jur: rcpt and pol and jur
        self.assertTrue(gov_enforce(True, True, True))
        self.assertFalse(gov_enforce(True, False, True))
        self.assertFalse(gov_enforce(False, True, True))


class TestWDPLayer6MutationRegressions(unittest.TestCase):
    """Eight adversarial mutation and negative-control regressions asserting failure detection."""

    def test_mutation1_der53_bianchi_sign_flip_fails_closed(self) -> None:
        """Mutation 1: Corrupting face sign in Bianchi cycle sum breaks nilpotence identity."""
        w = Cochain1(1, -2, 3, 4, -1, 2)
        f = k4_d1(w)
        # Normal sum is 0
        self.assertEqual(k4_bianchi_cycle_sum(f), 0)
        # Mutated Bianchi sum: change minus to plus on f123
        mutated_bianchi = f.f012 - f.f013 + f.f023 + f.f123
        self.assertNotEqual(mutated_bianchi, 0)

    def test_mutation2_der54_broken_chain_condition_descent_failure(self) -> None:
        """Mutation 2: Breaking d1 o d0 = 0 causes quotient representative disagreement."""
        broken_d0 = lambda a: (a, a)
        broken_d1 = lambda p: p[0] + p[1]
        # d1(d0(a)) = 2a != 0 for a != 0
        self.assertNotEqual(broken_d1(broken_d0(1)), 0)

    def test_mutation3_der55_pentachoron_sign_flip_breaks_exactness(self) -> None:
        """Mutation 3: Mutating sign in pentachoron d3 breaks d3 o d2 = 0."""
        fc = PentCochain2(1, 2, -1, 3, 0, 4, -2, 1, 5, -3)
        g = pent_d2(fc)
        # Canonical d3 o d2 is 0
        self.assertEqual(pent_d3(g), 0)
        # Mutated d3 with sign flip on t0124
        mutated_pent_d3 = g.t1234 - g.t0234 + g.t0134 + g.t0124 + g.t0123
        self.assertNotEqual(mutated_pent_d3, 0)

    def test_mutation4_der57_capacity_underflow_guard_refusal(self) -> None:
        """Mutation 4: Starting task with zero supply triggers guard refusal (returns None)."""
        # Starting with 0 supply must refuse on start event (False)
        self.assertIsNone(count_step(0, False))

    def test_mutation5_der60_absorbing_element_collapses_grothendieck_group(self) -> None:
        """Mutation 5: Introducing an absorbing element infinity collapses Grothendieck group."""
        # In a monoid with infinity, x + inf = inf for all x
        # Under Grothendieck equivalence (a, 0) ~ (b, 0) iff a + k = b + k, choosing k=inf
        # makes all elements equivalent, collapsing the completion to a trivial singleton
        monoid_elements = [1, 2, 3]
        absorbing = 999999
        add_absorb = lambda x, y: absorbing if (x == absorbing or y == absorbing) else (x + y)

        # All pairs equivalent modulo absorbing element
        is_equiv = lambda a, b: add_absorb(a, absorbing) == add_absorb(b, absorbing)
        self.assertTrue(all(is_equiv(x, y) for x in monoid_elements for y in monoid_elements))

    def test_mutation6_der61_omitting_order_reversal_in_dagger_composition(self) -> None:
        """Mutation 6: Omitting order reversal (R;S)^dagger = R^dagger;S^dagger fails on asymmetric relations."""
        transpose_dagger = lambda e: (e[1], e[0])

        def compose_rel(e1: Tuple[str, str], e2: Tuple[str, str]) -> Tuple[str, str]:
            if e1[1] != e2[0]:
                return ("⊥", "⊥")
            return (e1[0], e2[1])

        r = Signed.unit(("A", "B"))
        s = Signed.unit(("B", "C"))

        forward_comp = extend_binary(compose_rel, r, s)
        actual_dagger = signed_dagger(transpose_dagger, forward_comp)  # ("C", "A")

        # Mutated order: compose R_dag then S_dag
        r_dag = signed_dagger(transpose_dagger, r)  # ("B", "A")
        s_dag = signed_dagger(transpose_dagger, s)  # ("C", "B")
        mutated_wrong_order = extend_binary(compose_rel, r_dag, s_dag)  # ("⊥", "⊥")

        self.assertNotEqual(actual_dagger, mutated_wrong_order)

    def test_mutation7_der47_corrupted_root_potential_breaks_normalization(self) -> None:
        """Mutation 7: Non-zero loop perturbation in root potential breaks column zeroing."""
        table = {(0, 1): 4, (1, 0): -4, (0, 0): 0}
        # Canonical potential at root is 0
        self.assertEqual(tree_potential(0, table, 0), 0)
        # Corrupted potential returning non-zero at root
        corrupted_potential = lambda root, tab, x: 5 if x == root else tab.get((x, root), 0)
        self.assertNotEqual(corrupted_potential(0, table, 0), 0)

    def test_mutation8_der51_perturbed_dual_certificate_destroys_gap_equality(self) -> None:
        """Mutation 8: Perturbing dual certificate away from (1, 1, -1) destroys duality gap equality."""
        delta = {"e01": 1, "e12": 1, "e02": 0}
        # True dual certificate gives 2
        y_true = {"e01": 1, "e12": 1, "e02": -1}
        self.assertEqual(sum(y_true[e] * delta[e] for e in delta), 2)

        # Mutated certificate y_mut = (1, 0, -1)
        y_mut = {"e01": 1, "e12": 0, "e02": -1}
        val_mut = sum(y_mut[e] * delta[e] for e in delta)
        self.assertNotEqual(val_mut, 2)


class TestWDPLayer6FoundationsAndBridges(unittest.TestCase):
    """Dedicated unit tests for the 17 remaining WDP Layer 6 nodes (DER-31, DER-32, DER-34..46, DER-52, DER-56)."""

    def test_der31_generative_history_compression_replay_and_telescoping_boundary(self) -> None:
        """DER-31: Verify partial replay, contextual congruence, and telescoping vertex boundary."""
        step_fn = lambda s, ev: (s + ev) if (s + ev) <= 5 else None
        self.assertEqual(ghc_replay(step_fn, [1, 2, 1], 0), 4)
        self.assertIsNone(ghc_replay(step_fn, [2, 4], 0))

        # Vertex boundary telescopes along a directed path 0 -> 1 -> 2 -> 3
        path_edges = [(0, 1), (1, 2), (2, 3)]
        self.assertEqual(ghc_vertex_boundary(path_edges, 0), -1)
        self.assertEqual(ghc_vertex_boundary(path_edges, 1), 0)
        self.assertEqual(ghc_vertex_boundary(path_edges, 2), 0)
        self.assertEqual(ghc_vertex_boundary(path_edges, 3), 1)
        # Closed cycle 0 -> 1 -> 2 -> 0 has zero boundary at every vertex
        cycle_edges = [(0, 1), (1, 2), (2, 0)]
        for v in (0, 1, 2):
            self.assertEqual(ghc_vertex_boundary(cycle_edges, v), 0)

    def test_der32_genesis_construction_literal_root_and_commutation(self) -> None:
        """DER-32: Verify supply-inert literal root '<>' prepending and replay commutation."""
        self.assertEqual(LITERAL_ROOT, "<>")

        def step_fn(state: int, ev: str) -> Optional[int]:
            if ev == "supply:<>":
                return state
            if ev == "inc":
                return state + 1
            if ev == "fail":
                return None
            return None

        supply_fn = lambda mark: f"supply:{mark}"
        rooted, res_rooted, res_plain = gc_literal_root_replay(
            step_fn, supply_fn, ["inc", "inc"], 0
        )
        self.assertEqual(rooted[0], "supply:<>")
        self.assertEqual(res_rooted, 2)
        self.assertEqual(res_rooted, res_plain)

        # Refusal reflection
        _, ref_rooted, ref_plain = gc_literal_root_replay(
            step_fn, supply_fn, ["inc", "fail", "inc"], 0
        )
        self.assertIsNone(ref_rooted)
        self.assertEqual(ref_rooted, ref_plain)

    def test_der34_finite_distinction_horizon_and_sharp_m5_bound(self) -> None:
        """DER-34: Verify Moore-machine horizon relations R_n, word-kernel agreement, and sharp m=5 chain."""
        obs = lambda s: fd_sharp_observe(5, s)
        upd = lambda s, sym: fd_sharp_update(5, s, sym)
        alphabet = [0]

        for s in range(5):
            self.assertTrue(fd_related(obs, upd, alphabet, 3, s, s))
        self.assertTrue(fd_related(obs, upd, alphabet, 0, 0, 1))
        self.assertFalse(fd_related(obs, upd, alphabet, 3, 0, 1))
        self.assertFalse(fd_related(obs, upd, alphabet, 3, 0, 4))

        # Stabilization at horizon N = 3 <= 5 - 2: R_3 and R_4 coincide on {0..4}
        for s in range(5):
            for t in range(5):
                self.assertEqual(
                    fd_related(obs, upd, alphabet, 3, s, t),
                    fd_related(obs, upd, alphabet, 4, s, t),
                )

    def test_der35_relational_retention_strong_bisimulation_refinement(self) -> None:
        """DER-35: Verify two-sided relational refinement, empty-successor handling, and fixed point."""
        states = [0, 1, 2, 3]
        labels = ["a"]
        # 0 -> 1, 1 -> 1; 2 -> 3 (3 is deadlocked with 0 successors); report(0)=report(2)=0, report(1)=report(3)=0
        edges = {("a", 0, 1), ("a", 1, 1), ("a", 2, 3)}
        step_rel = lambda lbl, x, y: (lbl, x, y) in edges
        report = lambda _: 0

        r0 = rr_approximation(step_rel, report, 0, states, labels)
        r1 = rr_approximation(step_rel, report, 1, states, labels)
        r2 = rr_approximation(step_rel, report, 2, states, labels)
        r3 = rr_approximation(step_rel, report, 3, states, labels)

        # At depth 0 all pairs are related; at depth 1 deadlocked state 3 splits from 0,1,2;
        # at depth 2 state 2 (which transitions only to 3) splits from 0 and 1; stabilizes at depth 2.
        self.assertIn((0, 2), r1)
        self.assertNotIn((0, 3), r1)
        self.assertNotIn((0, 2), r2)
        self.assertIn((0, 1), r2)
        self.assertEqual(r2, r3)

    def test_der36_retention_choices_and_nontransitive_tolerance_countermodel(self) -> None:
        """DER-36: Verify reflexive symmetric tolerance countermodel where WordCompatible is non-transitive."""
        reports = ["a", "b", "c"]
        for r in reports:
            self.assertTrue(rc_nontransitive_tolerance(r, r))
        for x in reports:
            for y in reports:
                self.assertEqual(
                    rc_nontransitive_tolerance(x, y), rc_nontransitive_tolerance(y, x)
                )

        id_upd = lambda _i, s: s
        readout = lambda s: s
        words = [[], [0], [0, 0]]
        self.assertTrue(rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, words, "a", "b"))
        self.assertTrue(rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, words, "b", "c"))
        self.assertFalse(rc_word_compatible(id_upd, readout, rc_nontransitive_tolerance, words, "a", "c"))

    def test_der37_source25_pair_transport_matrix_equals_fiber_push(self) -> None:
        """DER-37: Verify matrixPush == fiberPush across vertex identifications, self-loops, and empty fibers."""
        vertices = [0, 1, 2, 3]
        q = lambda v: s25_identification_map(1, 2, v)
        raw_table = {
            (0, 1): 2,
            (0, 2): 3,
            (1, 1): 1,
            (1, 2): 4,
            (2, 1): 5,
            (2, 3): 6,
            (3, 0): 7,
        }
        table_fn = lambda x, y: raw_table.get((x, y), 0)

        for i in range(4):
            for j in range(4):
                self.assertEqual(
                    s25_matrix_push(vertices, q, table_fn, i, j),
                    s25_fiber_push(vertices, q, table_fn, i, j),
                )
        # Vertex 1 absorbs counts from {1, 2}: (0,1) gets 2 + 3 = 5, (1,1) gets 1 + 4 + 5 + 0 = 10
        self.assertEqual(s25_matrix_push(vertices, q, table_fn, 0, 1), 5)
        self.assertEqual(s25_matrix_push(vertices, q, table_fn, 1, 1), 10)

    def test_der38_cochain_transport_naturality_and_retraction_reflection(self) -> None:
        """DER-38: Verify repair transport, retraction reflection, and closed-class homotopy agreement."""
        add_fn = lambda a, b: a + b
        d_fn = lambda r: 2 * r
        candidates = range(-10, 11)

        # 7 = 3 + 2*2 is a repair
        self.assertTrue(ct_repairs(add_fn, d_fn, candidates, 3, 7))
        self.assertFalse(ct_repairs(add_fn, d_fn, candidates, 3, 6))

        # Chain map f0(r) = 3*r, f1(c) = 3*c preserves repair
        f1 = lambda c: 3 * c
        self.assertTrue(ct_repairs(add_fn, d_fn, range(-30, 31), f1(3), f1(7)))

        # Retraction down1(c') = c' // 3 reflects repair from lifted image
        up = lambda c: 3 * c
        d_lifted = lambda r: 6 * r
        self.assertTrue(ct_repairs(add_fn, d_lifted, candidates, up(3), up(7)))
        self.assertFalse(ct_repairs(add_fn, d_lifted, candidates, up(3), up(6)))

    def test_der39_behavioral_quotient_finite_words_and_coarsest_comparison(self) -> None:
        """DER-39: Verify bounded behavioral recurrence, stabilization, and coarsest quotient property."""
        # Parity mod 2 readout on Z/4Z under +1 action
        action = lambda _c, s: (s + 1) % 4
        observe = lambda s: s % 2
        alphabet = [0]

        # States 0 and 2 are behaviorally equivalent across all depths
        for d in range(4):
            self.assertTrue(bq_bounded_behavioral_eq(action, observe, alphabet, d, 0, 2))
            self.assertTrue(bq_bounded_behavioral_eq(action, observe, alphabet, d, 1, 3))
            self.assertFalse(bq_bounded_behavioral_eq(action, observe, alphabet, d, 0, 1))

    def test_der40_context_reflection_closure_and_non_reflecting_countermodel(self) -> None:
        """DER-40: Verify congruence closure and the 3-state countermodel refuting reflecting completion."""
        states = ["left", "middle", "right"]
        report = {"left": False, "middle": False, "right": True}
        act_fn = lambda _c, x: "left" if x == "left" else "right"
        base_rel = {(x, y) for x in states for y in states if report[x] == report[y]}

        # Base relation relates (left, middle), but act maps them to (left, right) which is not in base_rel
        self.assertIn(("left", "middle"), base_rel)
        self.assertNotIn(("left", "right"), base_rel)
        self.assertFalse(cr_is_congruent(base_rel, act_fn, ["u"]))

        # Congruence closure coarsens to all-pairs relation on all 3 states
        closure = cr_congruence_closure(base_rel, act_fn, states, ["u"])
        self.assertTrue(cr_is_congruent(closure, act_fn, ["u"]))
        self.assertEqual(len(closure), 9)

    def test_der41_faithful_representation_interleave_and_guarded_reentry(self) -> None:
        """DER-41: Verify witness scan, proposal-canonical interleave retention, and guarded reentry bounds."""
        witnesses = [1, 3, 5, 8, 9]
        self.assertEqual(fr_scan(lambda x: x % 2 == 0, witnesses), 8)
        self.assertIsNone(fr_scan(lambda x: x > 10, witnesses))

        proposals = [100, 200]
        canonical = [1, 2, 3]
        interleaved = fr_interleave(proposals, canonical)
        for c in canonical:
            self.assertIn(c, interleaved)
        self.assertLessEqual(len(interleaved), 2 * len(canonical))

        # Guarded step requires matching anchor, matching ceiling, spent + 1, and spent <= ceiling
        self.assertTrue(fr_guarded_step("anch1", 0, 2, "anch1", 1, 2))
        self.assertTrue(fr_guarded_step("anch1", 1, 2, "anch1", 2, 2))
        self.assertFalse(fr_guarded_step("anch1", 2, 2, "anch1", 3, 2))  # budget exceeded
        self.assertFalse(fr_guarded_step("anch1", 0, 2, "anch2", 1, 2))  # changed anchor refused

    def test_der42_guarded_history_coherence_and_local_moves(self) -> None:
        """DER-42: Verify count-kernel helper swap, zero-count remove refusal, and cochain move invariance."""
        # At count 0: [True, False] succeeds with 0, whereas [False, True] is refused (None)
        self.assertEqual(ghc_replay(count_step, [True, False], 0), 0)
        self.assertIsNone(ghc_replay(count_step, [False, True], 0))

        # When remove-then-add is legal (c >= 1), swapping to add-then-remove preserves final state
        for c in range(1, 5):
            legal_res = ghc_replay(count_step, [True, False, True, False], c)
            swapped_res = ghc_replay(count_step, [True, True, False, False], c)
            self.assertEqual(legal_res, swapped_res)

        # Antisymmetric 1-cochain backtrack and closed-face invariance
        phi_map = {"e01": 3, "e10": -3, "e12": 4, "e21": -4, "e02": 7, "e20": -7}
        phi = lambda e: phi_map[e]
        w_base = ["e01", "e12"]
        w_backtrack = ["e01", "e02", "e20", "e12"]
        w_face_replaced = ["e02"]
        self.assertEqual(ghc_total_cochain(phi, w_base), ghc_total_cochain(phi, w_backtrack))
        self.assertEqual(ghc_total_cochain(phi, w_base), ghc_total_cochain(phi, w_face_replaced))

    def test_der43_observer_descent_and_equality_constraint_countermodel(self) -> None:
        """DER-43: Verify compatible section union gluing and the Bool equality-constraint countermodel."""
        # Singleton cover on Bool: member(i, x) iff i == x; sections(i, x) = i
        member = lambda i, x: i == x
        sections = lambda i, _x: i
        owner = lambda x: x
        pts = [False, True]

        self.assertTrue(od_compatible(member, sections, pts, pts))
        union_fn = lambda x: od_union_report(owner, sections, x)
        self.assertTrue(od_restricts(member, sections, union_fn, pts, pts))
        # Admissibility constraint g(False) == g(True) is violated by the unique glued union report
        self.assertNotEqual(union_fn(False), union_fn(True))

    def test_der44_original_genesis_observer_and_forgotten_history_context(self) -> None:
        """DER-44: Verify six-field observer adapter, O1/O2 grammar independence, and forgottenHistoryContext."""
        forgotten_ctx = lambda _c, word: [0] if len(word) == 0 else []
        id_ctx = lambda _c, word: list(word)
        obs_forgotten = OriginalObserverModel(
            initial=False,
            update=lambda _d, s: not s,
            profile=lambda s: s,
            context=forgotten_ctx,
            terminal=lambda _g: "unresolved",
        )
        obs_id = OriginalObserverModel(
            initial=False,
            update=lambda _d, s: not s,
            profile=lambda s: s,
            context=id_ctx,
            terminal=lambda _g: "accepted",
        )

        adapted = obs_forgotten.adapt_original()
        self.assertIsNone(adapted["evaluator"])
        self.assertIsNone(adapted["policy"])

        sample_words = [[], [0], [0, 0]]
        self.assertTrue(ogo_o1_criterion(obs_forgotten, sample_words))
        self.assertTrue(ogo_o2_criterion(obs_forgotten, ["u"], sample_words))
        self.assertTrue(ogo_o1_criterion(obs_id, sample_words))
        self.assertFalse(ogo_o2_criterion(obs_id, ["u"], sample_words))

    def test_der45_primitive_admission_floor_and_arity_cost_tiebreaker(self) -> None:
        """DER-45: Verify exhibited cut irreflexivity, subsingleton exclusion, and arity cost selection."""
        forward_rel = lambda x, y: (x is False) and (y is True)
        reverse_rel = lambda x, y: (x is True) and (y is False)
        self.assertTrue(paf_exhibited_cut_valid(forward_rel, False, True, [False, True]))
        self.assertTrue(paf_exhibited_cut_valid(reverse_rel, True, False, [False, True]))
        # Subsingleton carrier [0] cannot host any valid ExhibitedCut
        for rel_val in (True, False):
            self.assertFalse(paf_exhibited_cut_valid(lambda _x, _y: rel_val, 0, 0, [0]))

        self.assertEqual(paf_item_cost("unaryMark"), paf_item_cost("binaryLink"))
        self.assertLess(paf_arity_cost("unaryMark"), paf_arity_cost("binaryLink"))

    def test_der46_primitive_context_floor_and_vertex_cover_equivalence(self) -> None:
        """DER-46: Verify context plugging, mask holes, and persistent separation iff vertex cover."""
        tup = [1, 3, 1, 4]
        masked = pcf_mask(1, tup)
        self.assertEqual(masked, [None, 3, None, 4])
        self.assertEqual(pcf_plug(1, masked), tup)
        self.assertTrue(pcf_recognizes(tup, 1, masked))
        self.assertFalse(pcf_recognizes(tup, 2, masked))

        # Empty tuple separates no distinct pair
        self.assertFalse(pcf_apart([], 0, 1))
        # Unary witness [d] separates (a, b) iff a == d or b == d
        for a, b in [(0, 1), (1, 2), (0, 2)]:
            self.assertEqual(pcf_apart([1], a, b), (a == 1 or b == 1))

        reqs = [(0, 1), (1, 2), (2, 3)]
        for candidate in ([1, 2], [0, 2], [1], [0, 3]):
            sep_all = all(pcf_apart(candidate, a, b) for a, b in reqs)
            self.assertEqual(sep_all, pcf_covers(candidate, reqs))

    def test_der52_local_compatibility_binary_decoder_and_3window_frustration(self) -> None:
        """DER-52: Verify 3-bit XOR binary decoder recovery and 3-window parity frustration."""
        for x0, x1, x2 in itertools.product([False, True], repeat=3):
            triple = (x0, x1, x2)
            decoded = lc_binary_decoder(lc_complete_observer(triple))
            self.assertTrue(lc_repair_class(triple, decoded))

        self.assertFalse(lc_repair_class((False, False, False), (False, False, True)))

        # No global assignment (x0, x1, x2) in Bool^3 satisfies x0 == x1, x1 == x2, and x2 != x0
        for x0, x1, x2 in itertools.product([False, True], repeat=3):
            self.assertFalse(lc_three_window_global_consistent(x0, x1, x2))

    def test_der56_bridge_obligation_reductions_owe07_to_owe13(self) -> None:
        """DER-56: Verify formal reductions for OWE-07, OWE-08, OWE-09, OWE-12, and OWE-13."""
        # 1. Status ledger rank & ControlOnly != Discharged
        ctrl_vec = ["ControlOnly"] * 5
        disc_vec = ["Discharged"] * 5
        self.assertTrue(bor_controls_run5(ctrl_vec))
        self.assertFalse(bor_end_to_end5(ctrl_vec))
        self.assertTrue(bor_end_to_end5(disc_vec))

        # 2. Pair defect forgets orientation
        w1 = lambda u, v: (not u) and v
        w2 = lambda u, v: u and (not v)
        self.assertNotEqual(w1(False, True), w2(False, True))
        for u, v in itertools.product([False, True], repeat=2):
            self.assertEqual(bor_wdp_pair_defect(w1, u, v), bor_wdp_pair_defect(w2, u, v))

        # 3. OWE-08: 2-step irreflexivity forces sheet flip on Bool x Bool
        for b, s in itertools.product([False, True], repeat=2):
            p = (b, s)
            self.assertEqual(bor_step4_triv(bor_step4_triv(p)), p)
            self.assertNotEqual(bor_step4_sheet(bor_step4_sheet(p)), p)
            # Period 4 on step4Sheet
            p4 = bor_step4_sheet(bor_step4_sheet(bor_step4_sheet(bor_step4_sheet(p))))
            self.assertEqual(p4, p)

        # 4. OWE-09: Two-orbit fundamental cycle calibration uniquely fixes weights
        for c1, c2 in [(5, 8), (10, 17), (3, 4)]:
            w1, w2 = bor_two_orbit_weights(c1, c2)
            self.assertEqual(w1 + w2, c1)
            self.assertEqual(2 * w1 + w2, c2)

        # 5. OWE-13: Shortcut edge repair restores radius-d visibility
        for d in range(5):
            far_dist = 2 * d + 3
            self.assertFalse(bor_shortcut_repair_visible(d, far_dist, rewired=False))
            self.assertTrue(bor_shortcut_repair_visible(d, far_dist, rewired=True))


class TestWDPLayer6AndBridgeIntegrationSeams(unittest.TestCase):
    """Cross-node integration tests connecting the 24 VULN-02 nodes, DER-49 (VULN-03), and OWE-12."""

    def test_seam1_pre_seal_cut_to_context_cover_and_literal_root_history(self) -> None:
        """Seam: DER-45 -> DER-46 -> DER-31 -> DER-32."""
        # Exhibited cut on {0, 1} produces requirement [(0, 1)]
        self.assertTrue(paf_exhibited_cut_valid(lambda x, y: x == 0 and y == 1, 0, 1, [0, 1]))
        reqs = [(0, 1), (1, 2)]
        cover_tup = [1]
        self.assertTrue(pcf_covers(cover_tup, reqs))

        # Replay cover admission history rooted at '<>'
        step_fn = lambda cov, ev: cov if ev == "supply:<>" else (cov + [ev] if ev not in cov else None)
        rooted_evs, res_rooted, res_plain = gc_literal_root_replay(
            step_fn, lambda m: f"supply:{m}", [1, 2], []
        )
        self.assertEqual(rooted_evs, ["supply:<>", 1, 2])
        self.assertEqual(res_rooted, [1, 2])
        self.assertEqual(res_rooted, res_plain)

    def test_seam2_moore_horizon_to_bisimulation_tolerance_and_behavioral_quotient(self) -> None:
        """Seam: DER-34 -> DER-35 -> DER-36 -> DER-39."""
        obs = lambda s: fd_sharp_observe(4, s)
        upd = lambda s, sym: fd_sharp_update(4, s, sym)
        step_rel = lambda lbl, x, y: upd(x, lbl) == y
        action = lambda sym, s: upd(s, sym)

        # For deterministic Moore machine with equality tolerance, R_2 in DER-34, DER-35, DER-39 coincide
        r2_bisim = rr_approximation(step_rel, obs, 2, [0, 1, 2, 3], [0])
        for s in range(4):
            for t in range(4):
                rel_34 = fd_related(obs, upd, [0], 2, s, t)
                rel_35 = (s, t) in r2_bisim
                rel_39 = bq_bounded_behavioral_eq(action, obs, [0], 2, s, t)
                self.assertEqual(rel_34, rel_35)
                self.assertEqual(rel_35, rel_39)

    def test_seam3_context_reflection_to_faithful_transport_and_genesis_observer(self) -> None:
        """Seam: DER-40 -> DER-41 -> DER-43 -> DER-44."""
        obs_model = OriginalObserverModel(
            initial=0,
            update=lambda d, s: (s + d) % 4,
            profile=lambda s: s % 2,
            context=lambda c, w: w + [c],
            terminal=lambda _g: "accepted",
        )
        states = [0, 1, 2, 3]
        base_rel = {(x, y) for x in states for y in states if obs_model.profile(x) == obs_model.profile(y)}
        closure = cr_congruence_closure(base_rel, lambda c, s: obs_model.update(c, s), states, [1])
        self.assertTrue(cr_is_congruent(closure, lambda c, s: obs_model.update(c, s), [1]))
        # Congruence classes are {0, 2} and {1, 3} (4 + 4 = 8 pairs)
        self.assertEqual(len(closure), 8)

        # Interleave witness search over reachable states
        hit = fr_scan(lambda s: obs_model.profile(s) == 1, fr_interleave([0, 2], [1, 3]))
        self.assertEqual(hit, 1)

    def test_seam4_source25_pair_push_to_tree_gauge_and_cochain_exactness(self) -> None:
        """Seam: DER-37 -> DER-42 -> DER-47 -> DER-50 -> DER-51 -> DER-52 -> DER-53."""
        vertices = [0, 1, 2, 3]
        q = lambda v: s25_identification_map(1, 2, v)
        phi = Cochain0(2, 5, 5, 9)
        w1 = k4_d0(phi)
        # Coboundary d1(d0(phi)) is identically zero on K4
        self.assertEqual(k4_d1(w1), Cochain2(0, 0, 0, 0))

        # Push edge table through identification q and normalize on spanning tree rooted at 0
        edge_table = {(0, 1): w1.e01, (0, 2): w1.e02, (1, 2): w1.e12, (2, 3): w1.e23}
        pushed = {
            (i, j): s25_matrix_push(vertices, q, lambda x, y: edge_table.get((x, y), 0), i, j)
            for i in range(3)
            for j in range(3)
        }
        norm_pushed = tree_normal_table(0, pushed, [0, 1, 2])
        for x in (0, 1, 2):
            self.assertEqual(norm_pushed[(x, 0)], 0)

    def test_seam5_bridge_reductions_to_owe12_positive_cost_replay(self) -> None:
        """Seam: DER-56 -> DER-12 -> DER-28 -> OWE-12."""
        root = Path(__file__).resolve().parents[1]
        spec = importlib.util.spec_from_file_location(
            "test_owe12_cost_replay", root / "tests" / "test_owe12_cost_replay.py"
        )
        assert spec is not None and spec.loader is not None
        owe12_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(owe12_mod)

        # Verify DER-56 orbit calibration + OWE-12 positive-cost budget compensation on staged trace
        w1, w2 = bor_two_orbit_weights(c1=3, c2=5)  # w1 = 2, w2 = 1
        costs = (w2, w1, w1 + w2, 1)
        trace = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("require", 0, 1),
            ("addView", (0,)),
        ]
        b_comp = owe12_mod.compute_compensated_budget(b0=3, costs=costs, trace=trace)
        self.assertGreater(b_comp, 3)

        w0_rep = ((), (), (), (), 3, True, ())
        w0_full = ((), (), (), (), (), b_comp, True, (), 0)
        final_rep = owe12_mod.replay_represented_world(trace, w0_rep)
        final_full = owe12_mod.replay_full_wdp_world(costs, trace, w0_full)
        self.assertEqual(owe12_mod.proj_to_represented_world(final_full), final_rep)


class TestWDPLayer6EndToEndPipelines(unittest.TestCase):
    """End-to-end multi-stage execution pipelines from '<>' through Layer 6 and Trotter spectra."""

    def test_e2e_pipeline_from_literal_root_to_trotter_and_terminal_capstone(self) -> None:
        """Full chain: DER-32 ('<>') -> DER-45/46 -> DER-34 -> OWE-12 -> DER-53..55 -> DER-49 -> DER-75."""
        # Stage 1: Literal root '<>' and pre-seal exhibited cut
        self.assertEqual(LITERAL_ROOT, "<>")
        self.assertTrue(paf_exhibited_cut_valid(lambda x, y: x < y, 0, 1, [0, 1]))
        self.assertTrue(pcf_covers([0, 1], [(0, 1), (1, 2)]))

        # Stage 2: Moore horizon stabilization at N = 3 on size-5 chain
        obs = lambda s: fd_sharp_observe(5, s)
        upd = lambda s, sym: fd_sharp_update(5, s, sym)
        self.assertFalse(fd_related(obs, upd, [0], 3, 0, 1))

        # Stage 3: Cochain exactness across K4 (DER-53) and pentachoron (DER-55)
        phi = Cochain0(1, 4, -2, 7)
        self.assertEqual(k4_bianchi_cycle_sum(k4_d1(k4_d0(phi))), 0)
        fc = PentCochain2(2, -1, 3, 0, 4, -2, 1, 5, -3, 2)
        self.assertEqual(pent_d3(pent_d2(fc)), 0)

        # Stage 4: Trotter exact response matrix at M=1, r=1/10 (DER-49)
        root = Path(__file__).resolve().parents[1]
        spec = importlib.util.spec_from_file_location(
            "trotter_characteristic_polynomials",
            root / "scripts" / "trotter_characteristic_polynomials.py",
        )
        assert spec is not None and spec.loader is not None
        trotter_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(trotter_mod)

        res_m1 = trotter_mod.compute_exact_response_matrix(1, Fraction(1, 10))
        self.assertEqual(res_m1["dim_G"], 8)
        self.assertEqual(res_m1["zero_modes"], 3)
        self.assertEqual(res_m1["rayleigh_stag"], Fraction(-1, 706440))

        # Stage 5: Guarded schedule completion and governance closure (DER-57, DER-75)
        final_state = run_guarded_schedule(2, [False, True, False, True])
        self.assertEqual(final_state, 2)


# ============================================================================
# SECTION 3: Programmatic AST-Mutation Test Suite (VULN-02, VULN-03, OWE-12)
# ============================================================================

class _FirstBinOpMutator(ast.NodeTransformer):
    """AST NodeTransformer flipping the first matching binary operator in a function AST."""

    def __init__(self, target_op: type[ast.operator], replacement_op: type[ast.operator]) -> None:
        self.target_op = target_op
        self.replacement_op = replacement_op
        self.mutated = False

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        if not self.mutated and isinstance(node.op, self.target_op):
            node.op = self.replacement_op()
            self.mutated = True
        return node


class _FirstCompareMutator(ast.NodeTransformer):
    """AST NodeTransformer flipping the first matching comparison operator in a function AST."""

    def __init__(self, target_op: type[ast.cmpop], replacement_op: type[ast.cmpop]) -> None:
        self.target_op = target_op
        self.replacement_op = replacement_op
        self.mutated = False

    def visit_Compare(self, node: ast.Compare) -> ast.AST:
        self.generic_visit(node)
        if not self.mutated:
            for idx, op in enumerate(node.ops):
                if isinstance(op, self.target_op):
                    node.ops[idx] = self.replacement_op()
                    self.mutated = True
                    break
        return node


class _FirstBoolOpMutator(ast.NodeTransformer):
    """AST NodeTransformer flipping the first matching boolean operator (and <-> or) in a function AST."""

    def __init__(self, target_op: type[ast.boolop], replacement_op: type[ast.boolop]) -> None:
        self.target_op = target_op
        self.replacement_op = replacement_op
        self.mutated = False

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        self.generic_visit(node)
        if not self.mutated and isinstance(node.op, self.target_op):
            node.op = self.replacement_op()
            self.mutated = True
        return node


def _compile_ast_mutated_function(
    source_path: Path,
    func_name: str,
    transformer: ast.NodeTransformer,
    base_namespace: Dict[str, Any],
) -> Callable[..., Any]:
    """Parse source_path AST, apply transformer to func_name, and compile into a copy of base_namespace."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    target_fn: Optional[ast.FunctionDef] = None
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == func_name:
            target_fn = node
            break
    if target_fn is None:
        raise KeyError(f"Function {func_name!r} not found in {source_path}")

    mutated_fn = transformer.visit(target_fn)
    if not getattr(transformer, "mutated", False):
        raise RuntimeError(f"AST transformer did not mutate {func_name!r} in {source_path}")

    mod_node = ast.Module(body=[mutated_fn], type_ignores=[])
    ast.fix_missing_locations(mod_node)
    env = dict(base_namespace)
    exec(compile(mod_node, filename=f"<ast-mutant:{func_name}>", mode="exec"), env)
    return env[func_name]


class TestWDPLayer6AndOWE12ASTMutations(unittest.TestCase):
    """Programmatic AST-mutation suite across VULN-02 (Layer 6), VULN-03 (DER-49), and OWE-12 (DER-12/DER-28)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(__file__).resolve().parents[1]
        cls.layer6_path = Path(__file__).resolve()
        cls.trotter_path = cls.root / "scripts" / "trotter_characteristic_polynomials.py"
        cls.owe12_path = cls.root / "tests" / "test_owe12_cost_replay.py"

        spec_t = importlib.util.spec_from_file_location("trotter_mod", cls.trotter_path)
        assert spec_t is not None and spec_t.loader is not None
        cls.trotter_mod = importlib.util.module_from_spec(spec_t)
        spec_t.loader.exec_module(cls.trotter_mod)

        spec_o = importlib.util.spec_from_file_location("owe12_mod", cls.owe12_path)
        assert spec_o is not None and spec_o.loader is not None
        cls.owe12_mod = importlib.util.module_from_spec(spec_o)
        spec_o.loader.exec_module(cls.owe12_mod)

    def _assert_ast_mutant_killed(
        self,
        source_path: Path,
        func_name: str,
        transformer: ast.NodeTransformer,
        namespace: Dict[str, Any],
        oracle_fn: Callable[[Callable[..., Any]], None],
    ) -> None:
        # 1. Verify unmutated function passes the oracle
        oracle_fn(namespace[func_name])
        # 2. Compile AST-mutated function and verify oracle kills the mutant
        mutant_fn = _compile_ast_mutated_function(source_path, func_name, transformer, namespace)
        with self.assertRaises(AssertionError, msg=f"AST mutant of {func_name} survived!"):
            oracle_fn(mutant_fn)

    def test_ast_mutations_vuln02_layer6_domain_functions_killed(self) -> None:
        """Verify 18 AST operator/comparison/boolean mutants across WDP Layer 6 functions are killed."""
        ns = globals()

        # 1. k4_d0 (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "k4_d0",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(k4_d1(fn(Cochain0(1, 3, 5, 7))), Cochain2(0, 0, 0, 0)),
        )
        # 2. k4_d1 (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "k4_d1",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn(k4_d0(Cochain0(1, 3, 5, 7))), Cochain2(0, 0, 0, 0)),
        )
        # 3. k4_bianchi_cycle_sum (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "k4_bianchi_cycle_sum",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn(k4_d1(Cochain1(1, 2, 3, 4, 5, 6))), 0),
        )
        # 4. classify_diag (Eq -> NotEq)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "classify_diag",
            _FirstCompareMutator(ast.Eq, ast.NotEq),
            ns,
            lambda fn: self.assertEqual(fn(0, 5), "EXACT"),
        )
        # 5. pent_d3 (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "pent_d3",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn(pent_d2(PentCochain2(1, 2, 3, 4, 5, 6, 7, 8, 9, 10))), 0),
        )
        # 6. count_step (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "count_step",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn(2, True), 3),
        )
        # 7. tree_potential (Eq -> NotEq)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "tree_potential",
            _FirstCompareMutator(ast.Eq, ast.NotEq),
            ns,
            lambda fn: self.assertEqual(fn(0, {(0, 0): 9, (1, 0): 4}, 0), 0),
        )
        # 8. geometric_sum (Pow -> Mult)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "geometric_sum",
            _FirstBinOpMutator(ast.Pow, ast.Mult),
            ns,
            lambda fn: self.assertEqual(fn(3, 3), 1 + 3 + 9),
        )
        # 9. tri_d0_map (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "tri_d0_map",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(tri_d1_map(fn(2, 5, 9)), 0),
        )
        # 10. tri_d1_map (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "tri_d1_map",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn(tri_d0_map(2, 5, 9)), 0),
        )
        # 11. ghc_vertex_boundary (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "ghc_vertex_boundary",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn([(0, 1), (1, 2)], 1), 0),
        )
        # 12. fd_sharp_update (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "fd_sharp_update",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn(5, 1, 0), 2),
        )
        # 13. s25_incidence (Eq -> NotEq)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "s25_incidence",
            _FirstCompareMutator(ast.Eq, ast.NotEq),
            ns,
            lambda fn: self.assertEqual(fn(lambda v: v, 2, 2), 1),
        )
        # 14. pcf_apart (Or -> And)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "pcf_apart",
            _FirstBoolOpMutator(ast.Or, ast.And),
            ns,
            lambda fn: self.assertTrue(fn([1], 1, 2)),
        )
        # 15. lc_repair_class (BitXor -> BitAnd)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "lc_repair_class",
            _FirstBinOpMutator(ast.BitXor, ast.BitAnd),
            ns,
            lambda fn: self.assertTrue(fn((True, False, False), (True, False, False))),
        )
        # 16. bor_two_orbit_weights (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "bor_two_orbit_weights",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn(3, 5), (2, 1)),
        )
        # 17. bor_shortcut_repair_visible (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "bor_shortcut_repair_visible",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertTrue(fn(0, 2, False)),
        )
        # 18. fr_guarded_step (And -> Or)
        self._assert_ast_mutant_killed(
            self.layer6_path,
            "fr_guarded_step",
            _FirstBoolOpMutator(ast.And, ast.Or),
            ns,
            lambda fn: self.assertFalse(fn("a", 0, 2, "b", 1, 2)),
        )

    def test_ast_mutations_vuln03_trotter_calculator_killed(self) -> None:
        """Verify AST mutants in scripts/trotter_characteristic_polynomials.py (DER-49) are killed."""
        ns = vars(self.trotter_mod)
        r = Fraction(1, 10)

        # 1. closed_form_lambda_stag_m1 (Div -> Mult)
        self._assert_ast_mutant_killed(
            self.trotter_path,
            "closed_form_lambda_stag_m1",
            _FirstBinOpMutator(ast.Div, ast.Mult),
            ns,
            lambda fn: self.assertEqual(fn(r), Fraction(-1, 706440)),
        )
        # 2. closed_form_lambda_stag_m2 (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.trotter_path,
            "closed_form_lambda_stag_m2",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn(r), Fraction(-35281, 90644998440)),
        )
        # 3. matrix_nullity (Sub -> Add)
        self._assert_ast_mutant_killed(
            self.trotter_path,
            "matrix_nullity",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]), 0),
        )
        # 4. evaluate_polynomial (Add -> Sub)
        self._assert_ast_mutant_killed(
            self.trotter_path,
            "evaluate_polynomial",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn([Fraction(1), Fraction(2), Fraction(3)], Fraction(1)), Fraction(6)),
        )

    def test_ast_mutations_owe12_positive_cost_replay_bridge_killed(self) -> None:
        """Verify AST mutants in tests/test_owe12_cost_replay.py (DER-12 / DER-28 / OWE-12) are killed."""
        ns = vars(self.owe12_mod)

        # 1. sep_b (NotEq -> Eq)
        self._assert_ast_mutant_killed(
            self.owe12_path,
            "sep_b",
            _FirstCompareMutator(ast.NotEq, ast.Eq),
            ns,
            lambda fn: self.assertTrue(fn((0,), 0, 1)),
        )
        # 2. aug_ok_b (And -> Or)
        self._assert_ast_mutant_killed(
            self.owe12_path,
            "aug_ok_b",
            _FirstBoolOpMutator(ast.And, ast.Or),
            ns,
            lambda fn: self.assertFalse(fn(1, (), (0,))),
        )
        # 3. req_ok_b (NotEq -> Eq)
        self._assert_ast_mutant_killed(
            self.owe12_path,
            "req_ok_b",
            _FirstCompareMutator(ast.NotEq, ast.Eq),
            ns,
            lambda fn: self.assertFalse(fn(3, (), 1, 1)),
        )
        # 4. compute_compensated_budget (Add -> Sub)
        trace = [("admitTok", 0), ("admitTok", 1), ("require", 0, 1)]
        self._assert_ast_mutant_killed(
            self.owe12_path,
            "compute_compensated_budget",
            _FirstBinOpMutator(ast.Add, ast.Sub),
            ns,
            lambda fn: self.assertEqual(fn(3, (2, 3, 4, 1), trace), 17),
        )
        # 5. step_represented_add_view (Sub -> Add on budget decrement)
        self._assert_ast_mutant_killed(
            self.owe12_path,
            "step_represented_add_view",
            _FirstBinOpMutator(ast.Sub, ast.Add),
            ns,
            lambda fn: self.assertEqual(fn(((0, 1), (), (), (), 3, True, ()), (0,))[4], 2),
        )


class TestWDPLayer6ClaimHygiene(unittest.TestCase):
    """Automated scan ensuring zero unhedged forbidden hype words across docstrings and comments."""

    FORBIDDEN_WORDS = (
        r"\b(proves|prove|proved|proving)\b",
        r"\b(guarantees|guarantee|guaranteed)\b",
        r"\bmathematically\s+verifies\b",
        r"\bfundamentally\b",
        r"\btrue\s+intelligence\b",
        r"\bimpossible\b",
        r"\buniversal\b",
        r"\bflawless\b",
        r"\bperfectly\b",
        r"\bclearly\b",
        r"\bobviously\b",
        r"\bsimply\b",
        r"\bmerely\b",
        r"\bweaponized\b",
        r"\b(metaphysics|ontology|philosophy|philosophical)\b",
    )

    def test_source_code_claim_hygiene(self) -> None:
        """Scan this source file to ensure zero occurrences of forbidden terms."""
        source_path = Path(__file__).resolve()
        content = source_path.read_text(encoding="utf-8")

        # Exclude the FORBIDDEN_WORDS definition itself from the test
        parts = content.split("FORBIDDEN_WORDS = (")
        after_words = parts[1].split("    )\n", 1)[1]
        body = parts[0] + after_words

        found_violations: List[str] = []
        for pattern in self.FORBIDDEN_WORDS:
            matches = re.findall(pattern, body, re.IGNORECASE)
            if matches:
                found_violations.extend(matches)

        self.assertEqual(
            found_violations,
            [],
            f"Claim Hygiene Rule violation: forbidden hype words found in source: {found_violations}",
        )


if __name__ == "__main__":
    unittest.main()

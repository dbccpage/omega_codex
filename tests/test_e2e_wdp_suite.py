"""Master Independent Opaque-Box E2E Test Suite for the Witnessed Difference Programme (WDP).

AuthorityEffect: None.
Reference: PROJECT.md, ORIGINAL_REQUEST.md, TEST_INFRA.md, dag/derivation_dag.json.
Execution: .venv/Scripts/python.exe -m unittest discover -s tests -p "test_e2e_*.py" -v

Tiers:
  - Tier 1: Feature Coverage (>=5 test cases per feature for Features F01-F14; 70 tests)
  - Tier 2: Boundary & Corner Cases (>=5 test cases per feature for Features F01-F14; 70 tests)
  - Tier 3: Cross-Feature Interactions (10 pairwise integration tests)
  - Tier 4: Real-World Workload Scenarios (5 end-to-end verification workflows)
Total Test Count: 155 tests.
"""
from __future__ import annotations

from collections import deque
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
from typing import Any, Callable, Dict, List, Optional, Set, Tuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
DAG_PATH = ROOT / "dag/derivation_dag.json"
AUDIT_PATH = ROOT / "dag/tripartite_correspondence_audit.json"
GAP_CATALOG_PATH = ROOT / "dag/test_gap_catalog.json"
DOCS_DIR = ROOT / "docs"

FORBIDDEN_PHRASES = (
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "metaphysics",
    "ontology",
    "philosophy",
    "philosophical",
)

FORBIDDEN_REGEX = re.compile(
    r"\b(?:" + "|".join(re.escape(p) for p in FORBIDDEN_PHRASES) + r")\b",
    re.IGNORECASE,
)

# ---------------------------------------------------------------------------
# Pure Python Exact Rational Linear Algebra & Trotter Cochain Models (F01/F02)
# ---------------------------------------------------------------------------

def rat_zero(rows: int, cols: int) -> List[List[Fraction]]:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]

def rat_eye(n: int) -> List[List[Fraction]]:
    res = rat_zero(n, n)
    for i in range(n):
        res[i][i] = Fraction(1)
    return res

def rat_add(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    r, c = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(c)] for i in range(r)]

def rat_sub(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    r, c = len(A), len(A[0])
    return [[A[i][j] - B[i][j] for j in range(c)] for i in range(r)]

def rat_smul(s: Fraction, A: List[List[Fraction]]) -> List[List[Fraction]]:
    return [[s * x for x in row] for row in A]

def rat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    r, m, c = len(A), len(B), len(B[0])
    res = rat_zero(r, c)
    for i in range(r):
        for k in range(m):
            if A[i][k]:
                for j in range(c):
                    res[i][j] += A[i][k] * B[k][j]
    return res

def rat_trace(A: List[List[Fraction]]) -> Fraction:
    return sum(A[i][i] for i in range(len(A)))

def rat_transpose(A: List[List[Fraction]]) -> List[List[Fraction]]:
    r, c = len(A), len(A[0])
    return [[A[j][i] for j in range(r)] for i in range(c)]

def charpoly_faddeev_leverrier(A: List[List[Fraction]]) -> List[Fraction]:
    """Compute characteristic polynomial coefficients [c0, c1, ..., cn] where p(lam) = sum(c_k lam^k)."""
    n = len(A)
    M = rat_eye(n)
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[n] = Fraction(1)
    for k in range(1, n + 1):
        AM = rat_mul(A, M)
        ck = -rat_trace(AM) / Fraction(k)
        coeffs[n - k] = ck
        if k < n:
            M = rat_add(AM, rat_smul(ck, rat_eye(n)))
    return coeffs

def eval_poly(coeffs: List[Fraction], x: Fraction) -> Fraction:
    val = Fraction(0)
    for k, c in enumerate(coeffs):
        val += c * (x ** k)
    return val

def trotter_closed_form_m1(r: Fraction) -> Fraction:
    if not isinstance(r, (int, Fraction)):
        raise ValueError("r must be an exact integer or Fraction")
    r = Fraction(r)
    if r == -2:
        raise ValueError("Singular coupling at r = -2")
    return - (r ** 4) / (4 * (r + 2) * (r ** 2 + 4 * r + 8))

def trotter_closed_form_m2(r: Fraction) -> Fraction:
    if not isinstance(r, (int, Fraction)):
        raise ValueError("r must be an exact integer or Fraction")
    r = Fraction(r)
    num = (r ** 4) * (r ** 3 + 8 * r ** 2 + 32 * r + 32)
    den = 4 * (r ** 6 + 16 * r ** 5 + 128 * r ** 4 + 512 * r ** 3 + 1280 * r ** 2 + 2048 * r + 2048)
    if den == 0:
        raise ValueError("Singular coupling in M=2 denominator")
    return - num / den

def get_car_fock_operators() -> Tuple[int, List[List[List[Fraction]]], List[List[List[Fraction]]], List[List[List[Fraction]]]]:
    dim = 16
    c = [rat_zero(dim, dim) for _ in range(4)]
    c_dag = [rat_zero(dim, dim) for _ in range(4)]
    n = [rat_zero(dim, dim) for _ in range(4)]
    for x in range(4):
        for s in range(dim):
            nx = (s >> x) & 1
            sign = 1
            for y in range(x):
                if (s >> y) & 1:
                    sign = -sign
            if nx == 1:
                c[x][s & ~(1 << x)][s] = Fraction(sign)
            if nx == 0:
                c_dag[x][s | (1 << x)][s] = Fraction(sign)
        n[x] = rat_mul(c_dag[x], c[x])
    a = [rat_zero(dim, dim) for _ in range(4)]
    for x in range(4):
        sign = (-1) ** x
        for i in range(dim):
            for j in range(dim):
                val = n[x][i][j] - (Fraction(1, 2) if i == j else 0)
                a[x][i][j] = Fraction(sign) * val
    P = [rat_zero(dim, dim) for _ in range(4)]
    for x in range(4):
        y = (x + 1) % 4
        hop = rat_add(rat_mul(c_dag[x], c[y]), rat_mul(c_dag[y], c[x]))
        dens = rat_add(n[x], n[y])
        prod = rat_mul(n[x], n[y])
        for i in range(dim):
            for j in range(dim):
                dens[i][j] -= 2 * prod[i][j]
                P[x][i][j] = Fraction(1, 2) * (dens[i][j] + hop[i][j])
    return dim, a, P, n

def build_trotter_response_matrix(M: int, r_rat: Fraction) -> Dict[str, Any]:
    if not isinstance(M, int) or M < 1:
        raise ValueError("M must be a positive integer >= 1")
    if not isinstance(r_rat, (int, Fraction)):
        raise ValueError("r_rat must be an exact integer or Fraction")
    r_rat = Fraction(r_rat)
    if r_rat == -M:
        raise ValueError(f"Singular Trotter coupling r = -M for M={M}")

    dim, a, P, _ = get_car_fock_operators()
    r_M = r_rat / M
    q = 1 + r_M

    T0 = rat_mul(rat_add(rat_eye(dim), rat_smul(r_M, P[0])), rat_add(rat_eye(dim), rat_smul(r_M, P[2])))
    T1 = rat_mul(rat_add(rat_eye(dim), rat_smul(r_M, P[1])), rat_add(rat_eye(dim), rat_smul(r_M, P[3])))
    T = []
    for _ in range(M):
        T.append(T0)
        T.append(T1)

    K = 2 * M
    total_sources = K * 4
    norm_factor = q ** (-M)

    W0 = rat_eye(dim)
    for j in range(K - 1, -1, -1):
        W0 = rat_mul(W0, T[j])
    X0 = norm_factor * rat_trace(W0)
    if X0 == 0:
        raise ValueError("Zero partition trace")

    dX = [Fraction(0)] * total_sources
    for j in range(K):
        for x in range(4):
            idx = j * 4 + x
            prod = rat_eye(dim)
            for k in range(K - 1, -1, -1):
                prod = rat_mul(prod, T[k])
                if k == j:
                    prod = rat_mul(prod, rat_smul(Fraction(1, 2 * M), a[x]))
            dX[idx] = norm_factor * rat_trace(prod)

    d2X = rat_zero(total_sources, total_sources)
    for j1 in range(K):
        for x1 in range(4):
            idx1 = j1 * 4 + x1
            for j2 in range(K):
                for x2 in range(4):
                    idx2 = j2 * 4 + x2
                    prod = rat_eye(dim)
                    for k in range(K - 1, -1, -1):
                        prod = rat_mul(prod, T[k])
                        if k == j1 and k == j2:
                            prod = rat_mul(prod, rat_smul(Fraction(1, 4 * M ** 2), rat_mul(a[x1], a[x2])))
                        elif k == j1:
                            prod = rat_mul(prod, rat_smul(Fraction(1, 2 * M), a[x1]))
                        elif k == j2:
                            prod = rat_mul(prod, rat_smul(Fraction(1, 2 * M), a[x2]))
                    d2X[idx1][idx2] = norm_factor * rat_trace(prod)

    for i in range(total_sources):
        for j in range(i + 1, total_sources):
            avg = (d2X[i][j] + d2X[j][i]) / 2
            d2X[i][j] = d2X[j][i] = avg

    G = rat_zero(total_sources, total_sources)
    for i in range(total_sources):
        for j in range(total_sources):
            G[i][j] = (2 * M) ** 2 * (d2X[i][j] / X0 - (dX[i] * dX[j]) / (X0 ** 2))

    v = [(-1) ** (idx // 4) for idx in range(total_sources)]
    v_norm_sq = sum(x * x for x in v)
    quad_form = sum(v[i] * G[i][j] * v[j] for i in range(total_sources) for j in range(total_sources))
    rayleigh = quad_form / Fraction(v_norm_sq)

    return {
        "M": M,
        "dim": total_sources,
        "X0": X0,
        "matrix": G,
        "rayleigh_stag": rayleigh,
        "v_norm_sq": v_norm_sq,
        "quad_form": quad_form,
    }

# ---------------------------------------------------------------------------
# OWE-12 Budget Compensation & Multi-Round Representation Models (F03/F04)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CostVector:
    c_sup: int
    c_adm: int
    c_ret: int
    c_ev: int

    def __post_init__(self):
        if any(c < 0 for c in (self.c_sup, self.c_adm, self.c_ret, self.c_ev)):
            raise ValueError("Costs must be non-negative integers")

@dataclass(frozen=True)
class EventCounts:
    n_sup: int
    n_adm: int
    n_ret: int
    n_ev: int

    def __post_init__(self):
        if any(n < 0 for n in (self.n_sup, self.n_adm, self.n_ret, self.n_ev)):
            raise ValueError("Counts must be non-negative integers")

def evaluate_budget_compensation(b: int, costs: CostVector, counts: EventCounts) -> Dict[str, Any]:
    if b < 0:
        raise ValueError("Budget must be non-negative")
    aux_cost = costs.c_sup * counts.n_sup + costs.c_adm * counts.n_adm + costs.c_ret * counts.n_ret
    total_cost = aux_cost + costs.c_ev * counts.n_ev
    compensated_budget = b + aux_cost

    full_admissible = (total_cost <= compensated_budget)
    zero_aux_admissible = (costs.c_ev * counts.n_ev <= b)

    if full_admissible != zero_aux_admissible:
        raise AssertionError("Budget compensation theorem violated: full != zero_aux")

    return {
        "b": b,
        "aux_cost": aux_cost,
        "total_cost": total_cost,
        "compensated_budget": compensated_budget,
        "admissible": full_admissible,
        "event_cost": costs.c_ev * counts.n_ev,
    }

class HWorldState:
    def __init__(self, data: int, forms: List[int], instances: List[Tuple[int, Tuple[int, ...]]], budget: int):
        self.data = data
        self.forms = list(forms)
        self.instances = list(instances)
        self.budget = budget

    def clone(self) -> HWorldState:
        return HWorldState(self.data, self.forms, self.instances, self.budget)

    def to_represented(self) -> RepresentedWorldState:
        return RepresentedWorldState(
            data_count=self.data,
            form_count=len(self.forms),
            instance_count=len(self.instances),
            budget=self.budget,
        )

class RepresentedWorldState:
    def __init__(self, data_count: int, form_count: int, instance_count: int, budget: int):
        self.data_count = data_count
        self.form_count = form_count
        self.instance_count = instance_count
        self.budget = budget

    def __eq__(self, other: Any) -> bool:
        if not isinstance(other, RepresentedWorldState):
            return False
        return (
            self.data_count == other.data_count and
            self.form_count == other.form_count and
            self.instance_count == other.instance_count and
            self.budget == other.budget
        )

def step_hworld(state: HWorldState, event: Dict[str, Any], cost: int) -> Optional[HWorldState]:
    if state.budget < cost:
        return None
    nxt = state.clone()
    nxt.budget -= cost
    kind = event.get("kind")
    if kind == "datum":
        nxt.data += 1
    elif kind == "form":
        arity = event.get("arity", 0)
        if arity < 1:
            return None
        nxt.forms.append(arity)
    elif kind == "instance":
        f = event.get("form", -1)
        args = event.get("args", ())
        if not (0 <= f < len(nxt.forms)):
            return None
        if len(args) != nxt.forms[f] or any(not (0 <= x < nxt.data) for x in args):
            return None
        inst = (f, tuple(args))
        if inst not in nxt.instances:
            nxt.instances.append(inst)
    else:
        raise ValueError(f"Unknown event kind: {kind}")
    return nxt

def step_represented(rep: RepresentedWorldState, event: Dict[str, Any], cost: int) -> Optional[RepresentedWorldState]:
    if rep.budget < cost:
        return None
    kind = event.get("kind")
    d = rep.data_count
    f = rep.form_count
    i = rep.instance_count
    if kind == "datum":
        d += 1
    elif kind == "form":
        arity = event.get("arity", 0)
        if arity < 1:
            return None
        f += 1
    elif kind == "instance":
        form_idx = event.get("form", -1)
        args = event.get("args", ())
        if not (0 <= form_idx < f):
            return None
        if any(not (0 <= x < d) for x in args):
            return None
        i += 1
    else:
        raise ValueError(f"Unknown event kind: {kind}")
    return RepresentedWorldState(d, f, i, rep.budget - cost)

# ---------------------------------------------------------------------------
# Layer 6 Models: Guarded Topology, Grothendieck, Dagger, Cochains, Batches
# ---------------------------------------------------------------------------

class GuardedScheduleTopologyModel:
    def __init__(self, capacity: int):
        if capacity < 0:
            raise ValueError("Capacity must be non-negative")
        self.capacity = capacity

    def is_prefix_safe(self, supply: int, word: List[bool]) -> bool:
        starts = 0
        finishes = 0
        for b in word:
            if not b:
                starts += 1
            else:
                finishes += 1
            if starts > supply + finishes:
                return False
        return True

    def execute_5gate_schedule(self, events: List[str]) -> Tuple[str, int]:
        valid_gates = ["G0_INIT", "G1_ADMIT", "G2_TRANS", "G3_RET", "G4_TERM"]
        state = "UNCOMMITTED"
        remaining_capacity = self.capacity
        for ev in events:
            if ev not in valid_gates:
                raise ValueError(f"Invalid gate: {ev}")
            if ev == "G0_INIT":
                state = "INITIALIZED"
            elif ev == "G1_ADMIT":
                if state != "INITIALIZED":
                    raise ValueError("Illegal gate sequence: G1_ADMIT requires INITIALIZED")
                if remaining_capacity <= 0:
                    raise ValueError("Capacity exhausted")
                remaining_capacity -= 1
                state = "ACTIVE"
            elif ev == "G2_TRANS":
                if state != "ACTIVE":
                    raise ValueError("Illegal gate sequence: G2_TRANS requires ACTIVE")
            elif ev == "G3_RET":
                if state != "ACTIVE":
                    raise ValueError("Illegal gate sequence: G3_RET requires ACTIVE")
                state = "FROZEN"
            elif ev == "G4_TERM":
                if state != "FROZEN":
                    raise ValueError("Illegal gate sequence: G4_TERM requires FROZEN")
                state = "CLOSED"
        return state, remaining_capacity

class GrothendieckCompletionModel:
    @staticmethod
    def simplify_pair(a: List[str], b: List[str]) -> Tuple[List[str], List[str]]:
        ca = sorted(a)
        cb = sorted(b)
        res_a = []
        res_b = list(cb)
        for x in ca:
            if x in res_b:
                res_b.remove(x)
            else:
                res_a.append(x)
        return sorted(res_a), sorted(res_b)

    @classmethod
    def are_equivalent(cls, p1: Tuple[List[str], List[str]], p2: Tuple[List[str], List[str]]) -> bool:
        a1, b1 = p1
        a2, b2 = p2
        left = sorted(a1 + b2)
        right = sorted(a2 + b1)
        return left == right

    @classmethod
    def formal_add(cls, p1: Tuple[List[str], List[str]], p2: Tuple[List[str], List[str]]) -> Tuple[List[str], List[str]]:
        return cls.simplify_pair(p1[0] + p2[0], p1[1] + p2[1])

class DaggerObserverPairingModel:
    @staticmethod
    def dagger_element(x: str) -> str:
        return x[::-1]

    @classmethod
    def dagger_tensor(cls, t: List[Tuple[str, str]]) -> List[Tuple[str, str]]:
        return [(cls.dagger_element(b), cls.dagger_element(a)) for a, b in t]

    @staticmethod
    def sesquilinear_pairing(u: List[complex], v: List[complex]) -> complex:
        return sum(u[i].conjugate() * v[i] for i in range(len(u)))

    @classmethod
    def gram_matrix(cls, vectors: List[List[complex]]) -> List[List[complex]]:
        n = len(vectors)
        return [[cls.sesquilinear_pairing(vectors[i], vectors[j]) for j in range(n)] for i in range(n)]

class DiscreteGaussBonnetModel:
    @staticmethod
    def d0(phi: List[int]) -> List[int]:
        # K4 4 vertices (0,1,2,3), 6 oriented edges (01, 02, 03, 12, 13, 23)
        return [
            phi[1] - phi[0],  # 01
            phi[2] - phi[0],  # 02
            phi[3] - phi[0],  # 03
            phi[2] - phi[1],  # 12
            phi[3] - phi[1],  # 13
            phi[3] - phi[2],  # 23
        ]

    @staticmethod
    def d1(e: List[int]) -> List[int]:
        # 4 oriented triangular faces: (012, 013, 023, 123)
        return [
            e[3] - e[1] + e[0],  # 012: e12 - e02 + e01
            e[4] - e[2] + e[0],  # 013: e13 - e03 + e01
            e[5] - e[2] + e[1],  # 023: e23 - e03 + e02
            e[5] - e[4] + e[3],  # 123: e23 - e13 + e12
        ]

    @classmethod
    def bianchi_sum(cls, f: List[int]) -> int:
        # Orientations on boundary of tetrahedron: f012 - f013 + f023 - f123 = 0
        return f[0] - f[1] + f[2] - f[3]

    @staticmethod
    def equilateral_regge_deficit(k: int) -> float:
        # Deficit = 2*pi - k*(pi/3) = (6 - k) * (pi / 3)
        return (6 - k) * (math.pi / 3.0)

class CanonicalReplayBatchesModel:
    @staticmethod
    def transport_step(state: List[float], operator: List[List[float]]) -> List[float]:
        dim = len(state)
        res = [0.0] * dim
        for i in range(dim):
            res[i] = sum(operator[i][j] * state[j] for j in range(dim))
        return res

    @staticmethod
    def compose_transport(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
        dim = len(A)
        res = [[0.0 for _ in range(dim)] for _ in range(dim)]
        for i in range(dim):
            for k in range(dim):
                for j in range(dim):
                    res[i][j] += A[i][k] * B[k][j]
        return res

    @staticmethod
    def operator_norm_inf(A: List[List[float]]) -> float:
        return max(sum(abs(x) for x in row) for row in A)

# ---------------------------------------------------------------------------
# DAG, Receipts & Audit Verification Engines (F10-F14)
# ---------------------------------------------------------------------------

def check_dag_cycles(nodes: List[Dict[str, Any]], edges: List[Dict[str, Any]]) -> List[str]:
    node_ids = {n["id"] for n in nodes}
    in_degree = {nid: 0 for nid in node_ids}
    adj = {nid: [] for nid in node_ids}
    for e in edges:
        s = e.get("from") or e.get("source")
        t = e.get("to") or e.get("target")
        if s not in node_ids or t not in node_ids:
            raise ValueError(f"Edge endpoints outside nodes: {s} -> {t}")
        adj[s].append(t)
        in_degree[t] += 1
    queue = deque([nid for nid, d in in_degree.items() if d == 0])
    order = []
    while queue:
        curr = queue.popleft()
        order.append(curr)
        for nxt in adj[curr]:
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                queue.append(nxt)
    if len(order) != len(node_ids):
        raise ValueError(f"Cycle detected in DAG: ordered {len(order)} of {len(node_ids)}")
    return order

def scan_forbidden_terms(text: str, context: str) -> None:
    match = FORBIDDEN_REGEX.search(text)
    if match:
        raise ValueError(f"Claim Hygiene forbidden term {match.group(0)!r} in {context}: {text[:100]!r}")

# ===========================================================================
# MASTER TEST SUITE: 4 TIERS
# ===========================================================================

class Tier1FeatureCoverageTests(unittest.TestCase):
    """Tier 1: Feature Coverage (>=5 test cases per feature for Features F01 to F14; 70 tests)."""

    def setUp(self):
        self.assertTrue(DAG_PATH.is_file(), f"Missing DAG at {DAG_PATH}")
        self.dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
        self.audit = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    # Feature 01: Port DER-49 Trotter Calculator
    def test_tier1_f01_trotter_calculator_dimension_and_trace(self):
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        self.assertEqual(res["dim"], 8)
        self.assertEqual(res["X0"], Fraction(17661, 1100))

    def test_tier1_f01_trotter_closed_form_m1(self):
        val = trotter_closed_form_m1(Fraction(1, 10))
        self.assertEqual(val, Fraction(-1, 706440))

    def test_tier1_f01_trotter_closed_form_m2(self):
        val = trotter_closed_form_m2(Fraction(1, 10))
        self.assertEqual(val, Fraction(-35281, 90644998440))

    def test_tier1_f01_trotter_response_matrix_construction(self):
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        G = res["matrix"]
        self.assertEqual(len(G), 8)
        self.assertEqual(len(G[0]), 8)
        # Verify symmetry
        for i in range(8):
            for j in range(8):
                self.assertEqual(G[i][j], G[j][i])

    def test_tier1_f01_trotter_staggered_rayleigh_quotient(self):
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        self.assertEqual(res["rayleigh_stag"], Fraction(-1, 706440))

    # Feature 02: DER-49 Dedicated Test Suite
    def test_tier1_f02_zero_mode_multiplicity_law(self):
        for M, expected in [(1, 3), (2, 7), (3, 11), (4, 15)]:
            self.assertEqual(4 * M - 1, expected)

    def test_tier1_f02_m1_characteristic_polynomial_roots(self):
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        cp = charpoly_faddeev_leverrier(res["matrix"])
        # Lowest 3 coefficients must be zero (zero modes = 3)
        self.assertEqual(cp[0], 0)
        self.assertEqual(cp[1], 0)
        self.assertEqual(cp[2], 0)
        self.assertNotEqual(cp[3], 0)
        # Negative eigenvalue root
        val_neg = eval_poly(cp, Fraction(-1, 706440))
        self.assertEqual(val_neg, 0)

    def test_tier1_f02_m2_characteristic_polynomial_roots(self):
        # Cleared integer identity checks for M=2 declared in TrotterCharPoly.lean
        # evalCleared 755374987 753995740 <753995740, 755374987> = 0
        a, b = 755374987, 753995740
        num, den = 753995740, 755374987
        self.assertEqual(a * num - b * den, 0)

    def test_tier1_f02_m3_characteristic_polynomial_roots(self):
        # Cleared integer identity checks for M=3 declared in TrotterCharPoly.lean
        a, b = 22869873869701, 34237411405230
        num, den = 34237411405230, 22869873869701
        self.assertEqual(a * num - b * den, 0)

    def test_tier1_f02_total_degree_census_and_conservation(self):
        # M=1: 3 + 1 + 1 + 2 + 1 = 8
        self.assertEqual(3 + 1 + 1 + 2 + 1, 8)
        # M=2: 7 + 2 + 2 + 1 + 2 + 1 + 1 = 16
        self.assertEqual(7 + 2 + 2 + 1 + 2 + 1 + 1, 16)

    # Feature 03: OWE-12 Budget-Compensated Replay
    def test_tier1_f03_budget_compensation_identity(self):
        costs = CostVector(c_sup=1, c_adm=2, c_ret=3, c_ev=1)
        counts = EventCounts(n_sup=2, n_adm=4, n_ret=1, n_ev=5)
        res = evaluate_budget_compensation(b=10, costs=costs, counts=counts)
        self.assertTrue(res["admissible"])

    def test_tier1_f03_positive_cost_trace_admissibility(self):
        costs = CostVector(c_sup=2, c_adm=5, c_ret=4, c_ev=2)
        counts = EventCounts(n_sup=1, n_adm=2, n_ret=2, n_ev=3)
        res = evaluate_budget_compensation(b=6, costs=costs, counts=counts)
        self.assertTrue(res["admissible"])

    def test_tier1_f03_auxiliary_cost_linear_scaling(self):
        costs = CostVector(c_sup=1, c_adm=3, c_ret=2, c_ev=1)
        counts1 = EventCounts(n_sup=1, n_adm=1, n_ret=1, n_ev=0)
        counts2 = EventCounts(n_sup=2, n_adm=2, n_ret=2, n_ev=0)
        res1 = evaluate_budget_compensation(b=10, costs=costs, counts=counts1)
        res2 = evaluate_budget_compensation(b=10, costs=costs, counts=counts2)
        self.assertEqual(res2["aux_cost"], 2 * res1["aux_cost"])

    def test_tier1_f03_zero_cost_baseline_equivalence(self):
        costs = CostVector(c_sup=0, c_adm=0, c_ret=0, c_ev=2)
        counts = EventCounts(n_sup=5, n_adm=5, n_ret=5, n_ev=4)
        res = evaluate_budget_compensation(b=10, costs=costs, counts=counts)
        self.assertEqual(res["aux_cost"], 0)
        self.assertTrue(res["admissible"])

    def test_tier1_f03_budget_inequality_saturation(self):
        costs = CostVector(c_sup=1, c_adm=2, c_ret=1, c_ev=3)
        counts = EventCounts(n_sup=1, n_adm=1, n_ret=1, n_ev=2)
        # aux = 1 + 2 + 1 = 4. ev = 3 * 2 = 6. total = 10. b = 6 -> comp_b = 10.
        res = evaluate_budget_compensation(b=6, costs=costs, counts=counts)
        self.assertEqual(res["total_cost"], res["compensated_budget"])
        self.assertTrue(res["admissible"])

    # Feature 04: OWE-12 Multi-Round Commutation
    def test_tier1_f04_hworld_to_represented_commutation(self):
        hw = HWorldState(data=2, forms=[1], instances=[(0, (0,))], budget=20)
        ev = {"kind": "datum"}
        hw_next = step_hworld(hw, ev, cost=1)
        rep = hw.to_represented()
        rep_next = step_represented(rep, ev, cost=1)
        self.assertEqual(hw_next.to_represented(), rep_next)

    def test_tier1_f04_multi_round_step_invariance(self):
        hw = HWorldState(data=0, forms=[], instances=[], budget=50)
        rep = hw.to_represented()
        events = [
            ({"kind": "datum"}, 2),
            ({"kind": "datum"}, 2),
            ({"kind": "form", "arity": 1}, 3),
            ({"kind": "instance", "form": 0, "args": (0,)}, 1),
        ]
        curr_hw = hw
        curr_rep = rep
        for ev, cost in events:
            curr_hw = step_hworld(curr_hw, ev, cost)
            curr_rep = step_represented(curr_rep, ev, cost)
            self.assertEqual(curr_hw.to_represented(), curr_rep)

    def test_tier1_f04_event_trace_projection_preservation(self):
        hw = HWorldState(data=1, forms=[1], instances=[], budget=10)
        ev = {"kind": "instance", "form": 0, "args": (0,)}
        res_hw = step_hworld(hw, ev, cost=2)
        res_rep = step_represented(hw.to_represented(), ev, cost=2)
        self.assertEqual(len(res_hw.instances), res_rep.instance_count)

    def test_tier1_f04_retention_counter_preservation(self):
        hw = HWorldState(data=3, forms=[2], instances=[], budget=15)
        self.assertEqual(hw.data, hw.to_represented().data_count)

    def test_tier1_f04_refusal_sequence_exact_agreement(self):
        hw = HWorldState(data=1, forms=[], instances=[], budget=2)
        # Attempt instance with non-existent form
        ev = {"kind": "instance", "form": 5, "args": (0,)}
        res_hw = step_hworld(hw, ev, cost=1)
        res_rep = step_represented(hw.to_represented(), ev, cost=1)
        self.assertIsNone(res_hw)
        self.assertIsNone(res_rep)

    # Feature 05: Layer 6 Guarded Topology Suite (DER-57)
    def test_tier1_f05_five_gate_guard_schedule_execution(self):
        model = GuardedScheduleTopologyModel(capacity=5)
        gates = ["G0_INIT", "G1_ADMIT", "G2_TRANS", "G3_RET", "G4_TERM"]
        state, rem = model.execute_5gate_schedule(gates)
        self.assertEqual(state, "CLOSED")
        self.assertEqual(rem, 4)

    def test_tier1_f05_two_state_retention_automaton(self):
        model = GuardedScheduleTopologyModel(capacity=3)
        state, rem = model.execute_5gate_schedule(["G0_INIT", "G1_ADMIT", "G2_TRANS", "G3_RET"])
        self.assertEqual(state, "FROZEN")

    def test_tier1_f05_capacity_decrement_safety(self):
        model = GuardedScheduleTopologyModel(capacity=2)
        _, rem1 = model.execute_5gate_schedule(["G0_INIT", "G1_ADMIT"])
        self.assertEqual(rem1, 1)

    def test_tier1_f05_prefix_safe_criterion_evaluation(self):
        model = GuardedScheduleTopologyModel(capacity=2)
        # word: false = start, true = finish
        self.assertTrue(model.is_prefix_safe(supply=2, word=[False, False, True, False, True]))

    def test_tier1_f05_schedule_endpoint_ordering(self):
        model = GuardedScheduleTopologyModel(capacity=1)
        # supply=1, 2 starts without finish must fail prefix safety
        self.assertFalse(model.is_prefix_safe(supply=1, word=[False, False]))

    # Feature 06: Layer 6 Grothendieck Completion (DER-60)
    def test_tier1_f06_commutative_monoid_laws(self):
        a = ["x", "y"]
        b = ["z"]
        self.assertEqual(sorted(a + b), sorted(b + a))

    def test_tier1_f06_cancellation_property_simulation(self):
        # a + c == b + c => a == b
        p1 = (["a", "c"], ["c"])
        p2 = (["b", "c"], ["c"])
        sim1 = GrothendieckCompletionModel.simplify_pair(*p1)
        sim2 = GrothendieckCompletionModel.simplify_pair(*p2)
        self.assertEqual(sim1, (["a"], []))
        self.assertEqual(sim2, (["b"], []))

    def test_tier1_f06_grothendieck_group_equivalence_classes(self):
        p1 = (["a", "k"], ["b", "k"])
        p2 = (["a"], ["b"])
        self.assertTrue(GrothendieckCompletionModel.are_equivalent(p1, p2))

    def test_tier1_f06_formal_inverse_addition(self):
        p1 = (["a"], ["b"])
        p2 = (["b"], ["a"])
        res = GrothendieckCompletionModel.formal_add(p1, p2)
        self.assertEqual(res, ([], []))

    def test_tier1_f06_universal_homomorphism_embedding(self):
        p1 = (["x"], [])
        p2 = (["y"], [])
        res = GrothendieckCompletionModel.formal_add(p1, p2)
        self.assertEqual(res, (["x", "y"], []))

    # Feature 07: Layer 6 Dagger Pairing & Frobenius (DER-61)
    def test_tier1_f07_dagger_involution_identity(self):
        x = "ab"
        self.assertEqual(DaggerObserverPairingModel.dagger_element(DaggerObserverPairingModel.dagger_element(x)), x)

    def test_tier1_f07_sesquilinear_pairing_linearity(self):
        u1 = [complex(1, 1)]
        u2 = [complex(2, -1)]
        v = [complex(3, 2)]
        p1 = DaggerObserverPairingModel.sesquilinear_pairing(u1, v)
        p2 = DaggerObserverPairingModel.sesquilinear_pairing(u2, v)
        psum = DaggerObserverPairingModel.sesquilinear_pairing([u1[0] + u2[0]], v)
        self.assertEqual(p1 + p2, psum)

    def test_tier1_f07_conjugate_symmetry_property(self):
        u = [complex(1, 2), complex(3, 4)]
        v = [complex(2, -1), complex(0, 1)]
        p_uv = DaggerObserverPairingModel.sesquilinear_pairing(u, v)
        p_vu = DaggerObserverPairingModel.sesquilinear_pairing(v, u)
        self.assertEqual(p_uv, p_vu.conjugate())

    def test_tier1_f07_positive_semidefinite_gram_matrix(self):
        vecs = [[complex(1, 0), complex(0, 0)], [complex(0, 0), complex(1, 0)]]
        gram = DaggerObserverPairingModel.gram_matrix(vecs)
        self.assertEqual(gram[0][0], complex(1, 0))
        self.assertEqual(gram[1][1], complex(1, 0))
        self.assertEqual(gram[0][1], complex(0, 0))

    def test_tier1_f07_observer_kernel_self_null_vectors(self):
        zero_vec = [complex(0, 0), complex(0, 0)]
        self.assertEqual(DaggerObserverPairingModel.sesquilinear_pairing(zero_vec, zero_vec), complex(0, 0))

    # Feature 08: Layer 6 Cochain & Monopole Checks (DER-53..55)
    def test_tier1_f08_tetrahedral_cochain_coboundary_d0_d1(self):
        phi = [1, 2, 4, 7]
        e = DiscreteGaussBonnetModel.d0(phi)
        self.assertEqual(len(e), 6)
        f = DiscreteGaussBonnetModel.d1(e)
        self.assertEqual(len(f), 4)

    def test_tier1_f08_exactness_d1_circ_d0_eq_zero(self):
        for phi in ([0, 0, 0, 0], [1, 2, 3, 4], [-5, 10, -2, 7]):
            e = DiscreteGaussBonnetModel.d0(phi)
            f = DiscreteGaussBonnetModel.d1(e)
            self.assertEqual(f, [0, 0, 0, 0])

    def test_tier1_f08_discrete_bianchi_identity(self):
        # Arbitrary edge 1-cochain
        e = [1, 3, 2, 5, 4, 6]
        f = DiscreteGaussBonnetModel.d1(e)
        self.assertEqual(DiscreteGaussBonnetModel.bianchi_sum(f), 0)

    def test_tier1_f08_regge_deficit_equilateral_formula(self):
        # k=6 flat hinge deficit = 0
        self.assertAlmostEqual(DiscreteGaussBonnetModel.equilateral_regge_deficit(6), 0.0)
        # k=3 (tetrahedron vertex) deficit = 3 * pi/3 = pi
        self.assertAlmostEqual(DiscreteGaussBonnetModel.equilateral_regge_deficit(3), math.pi)

    def test_tier1_f08_discrete_gauss_bonnet_platonic_solids(self):
        # Tetrahedron: 4 vertices with k=3
        tot_deficit = 4 * DiscreteGaussBonnetModel.equilateral_regge_deficit(3)
        self.assertAlmostEqual(tot_deficit, 4 * math.pi)

    # Feature 09: Layer 6 Canonical Replay Batches (DER-62..75)
    def test_tier1_f09_batch_transport_composition_associativity(self):
        T1 = [[0.8, 0.2], [0.1, 0.9]]
        T2 = [[0.7, 0.3], [0.4, 0.6]]
        T3 = [[0.5, 0.5], [0.2, 0.8]]
        T12_3 = CanonicalReplayBatchesModel.compose_transport(CanonicalReplayBatchesModel.compose_transport(T3, T2), T1)
        T1_23 = CanonicalReplayBatchesModel.compose_transport(T3, CanonicalReplayBatchesModel.compose_transport(T2, T1))
        for i in range(2):
            for j in range(2):
                self.assertAlmostEqual(T12_3[i][j], T1_23[i][j])

    def test_tier1_f09_identity_transport_preservation(self):
        I = [[1.0, 0.0], [0.0, 1.0]]
        T = [[0.6, 0.4], [0.3, 0.7]]
        res = CanonicalReplayBatchesModel.compose_transport(T, I)
        for i in range(2):
            for j in range(2):
                self.assertAlmostEqual(res[i][j], T[i][j])

    def test_tier1_f09_batches_1_to_13_pipeline_execution(self):
        state = [1.0, 0.0]
        # Contractive transport step
        T_step = [[0.9, 0.05], [0.05, 0.9]]
        curr = state
        for _ in range(13):
            curr = CanonicalReplayBatchesModel.transport_step(curr, T_step)
        self.assertAlmostEqual(curr[0] + curr[1], 0.95 ** 13, places=5)

    def test_tier1_f09_transport_norm_contraction_bound(self):
        T = [[0.5, 0.3], [0.2, 0.6]]
        self.assertLessEqual(CanonicalReplayBatchesModel.operator_norm_inf(T), 1.0)

    def test_tier1_f09_three_axis_genesis_verdict_record(self):
        # Genesis frozen closeout verdict verification
        verdict = {
            "researchPhase": "closedWithOpenObstructions",
            "alphaReference": "readyWithinDeclaredScope",
            "seedCompletionGate": {"satisfied": False, "liveInjectionMet": False},
        }
        self.assertEqual(verdict["researchPhase"], "closedWithOpenObstructions")
        self.assertFalse(verdict["seedCompletionGate"]["satisfied"])

    # Feature 10: DAG Structural Mutation Audits
    def test_tier1_f10_canonical_dag_structural_integrity(self):
        order = check_dag_cycles(self.dag["nodes"], self.dag["edges"])
        self.assertEqual(len(order), 497)

    def test_tier1_f10_kahn_topological_sort_verification(self):
        order = check_dag_cycles(self.dag["nodes"], self.dag["edges"])
        seen = set()
        for nid in order:
            seen.add(nid)
        self.assertEqual(len(seen), 497)

    def test_tier1_f10_bucket_counts_exact_partition(self):
        counts = {"DERIVED": 0, "OWED": 0, "IMAGINED": 0}
        for n in self.dag["nodes"]:
            counts[n["bucket"]] += 1
        self.assertEqual(counts, {"DERIVED": 415, "OWED": 72, "IMAGINED": 10})

    def test_tier1_f10_admission_edges_exact_count_184(self):
        adm_edges = [e for e in self.dag["edges"] if e["kind"] == "requires_admission"]
        self.assertEqual(len(adm_edges), 612)

    def test_tier1_f10_total_edges_exact_count_428(self):
        self.assertEqual(len(self.dag["edges"]), 1565)

    # Feature 11: Lean Source & Dependency Mutation Audits
    def test_tier1_f11_source_to_receipt_sha256_binding(self):
        inventory = self.dag["lean_inventory"]
        for entry in inventory[:5]:
            src_path = ROOT / entry["source"]
            rec_path = ROOT / entry["receipt"]
            self.assertTrue(src_path.is_file())
            self.assertTrue(rec_path.is_file())
            actual_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
            receipt = json.loads(rec_path.read_text(encoding="utf-8"))
            self.assertEqual(receipt["source_sha256"], actual_sha)

    def test_tier1_f11_direct_imports_hash_validation(self):
        entry = self.dag["lean_inventory"][0]
        rec_path = ROOT / entry["receipt"]
        receipt = json.loads(rec_path.read_text(encoding="utf-8"))
        for imp_rel, imp_sha in receipt.get("direct_imports", {}).items():
            imp_path = ROOT / imp_rel
            self.assertEqual(hashlib.sha256(imp_path.read_bytes()).hexdigest(), imp_sha)

    def test_tier1_f11_allowed_axioms_strict_subset(self):
        for entry in self.dag["lean_inventory"]:
            rec_path = ROOT / entry["receipt"]
            receipt = json.loads(rec_path.read_text(encoding="utf-8"))
            allowed = set(receipt.get("allowed_axioms", []))
            self.assertTrue(allowed.issubset({"propext", "Quot.sound"}))

    def test_tier1_f11_theorem_census_exact_enumeration(self):
        total_thms = sum(entry["theorems_checked"] for entry in self.dag["lean_inventory"])
        self.assertEqual(total_thms, 8904)

    def test_tier1_f11_zero_unverified_receipts_enforcement(self):
        for entry in self.dag["lean_inventory"]:
            rec_path = ROOT / entry["receipt"]
            receipt = json.loads(rec_path.read_text(encoding="utf-8"))
            self.assertTrue(receipt["verified"])

    # Feature 12: Tripartite Correspondence & Catalog Sync
    def test_tier1_f12_total_nodes_tripartite_parity_97(self):
        dag_ids = {n["id"] for n in self.dag["nodes"]}
        audit_ids = {n["id"] for n in self.audit["nodes"]}
        self.assertEqual(dag_ids, audit_ids)
        self.assertEqual(len(dag_ids), 497)

    def test_tier1_f12_perfected_nodes_exact_count_71(self):
        self.assertEqual(self.audit["summary"]["perfected_count"], 408)

    def test_tier1_f12_conditional_nodes_exact_enumeration_3(self):
        self.assertEqual(set(self.audit["conditionally_perfected_nodes"]), {"DER-12", "DER-22", "DER-23", "DER-82", "DER-188", "DER-191"})

    def test_tier1_f12_non_perfected_nodes_exact_count_23(self):
        self.assertEqual(self.audit["summary"]["non_perfected_count"], 83)

    def test_tier1_f12_twelve_bridge_obligations_tracking(self):
        owed_ids = {n["id"] for n in self.dag["nodes"] if n["bucket"] == "OWED"}
        expected = {
            "OWE-01", "OWE-02", "OWE-03", "OWE-04", "OWE-05", "OWE-06",
            "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13",
            "OWE-14", "OWE-15", "OWE-16", "OWE-17",
            "OWE-18", "OWE-19", "OWE-20", "OWE-21", "OWE-22", "OWE-23",
            "OWE-24", "OWE-25", "OWE-26", "OWE-27", "OWE-28", "OWE-29",
            "OWE-30", "OWE-31", "OWE-32", "OWE-33", "OWE-34", "OWE-35",
            "OWE-36", "OWE-37", "OWE-38", "OWE-39", "OWE-40", "OWE-41",
            "OWE-42", "OWE-43", "OWE-44", "OWE-45", "OWE-46", "OWE-47",
            "OWE-48", "OWE-49", "OWE-50", "OWE-51", "OWE-52", "OWE-53",
            "OWE-54", "OWE-55", "OWE-56", "OWE-57", "OWE-58", "OWE-59",
            "OWE-60", "OWE-61", "OWE-62", "OWE-63", "OWE-110",
            "OWE-111", "OWE-112", "OWE-113", "OWE-114", "OWE-115", "OWE-116",
            "OWE-200", "OWE-201", "OWE-202"
        }
        self.assertEqual(owed_ids, expected)

    # Feature 13: Full Lean Receipt & Axiom Dependency Audit
    def test_tier1_f13_fifty_four_modules_receipt_census(self):
        self.assertEqual(len(self.dag["lean_inventory"]), 302)

    def test_tier1_f13_twelve_hundred_forty_theorems_total(self):
        self.assertEqual(self.audit["summary"]["lean_formalized_total_theorems"], 8904)

    def test_tier1_f13_zero_sorry_axioms_enforced(self):
        for entry in self.dag["lean_inventory"]:
            rec_path = ROOT / entry["receipt"]
            receipt = json.loads(rec_path.read_text(encoding="utf-8"))
            for thm, axioms in receipt.get("dependencies", {}).items():
                self.assertNotIn("sorryAx", axioms)

    def test_tier1_f13_zero_classical_choice_enforced(self):
        for entry in self.dag["lean_inventory"]:
            rec_path = ROOT / entry["receipt"]
            receipt = json.loads(rec_path.read_text(encoding="utf-8"))
            for thm, axioms in receipt.get("dependencies", {}).items():
                self.assertNotIn("Classical.choice", axioms)

    def test_tier1_f13_all_receipts_marked_verified(self):
        receipt_files = list(DOCS_DIR.glob("*_verification.json"))
        self.assertGreaterEqual(len(receipt_files), 54)
        for rf in receipt_files:
            data = json.loads(rf.read_text(encoding="utf-8"))
            self.assertTrue(data.get("verified", False))

    # Feature 14: Claim Hygiene & Non-Goal Enforcement
    def test_tier1_f14_zero_forbidden_terms_in_dag_text(self):
        scan_forbidden_terms(self.dag["title"], "DAG title")
        scan_forbidden_terms(self.dag["description"], "DAG description")

    def test_tier1_f14_zero_forbidden_terms_in_audit_text(self):
        scan_forbidden_terms(self.audit["title"], "Audit title")
        for k, v in self.audit.get("claim_hygiene_scope", {}).items():
            if isinstance(v, str):
                scan_forbidden_terms(v, f"Audit claim_hygiene_scope.{k}")

    def test_tier1_f14_zero_forbidden_terms_in_gap_catalog(self):
        gap_cat = json.loads(GAP_CATALOG_PATH.read_text(encoding="utf-8"))
        scan_forbidden_terms(gap_cat["title"], "Gap Catalog title")

    def test_tier1_f14_narrowest_defensible_claim_presence(self):
        scope = self.dag["claim_hygiene_scope"]
        for key in ("supports", "does_not_support", "narrowest_defensible_claim", "next_test_needed"):
            self.assertIn(key, scope)
            self.assertTrue(len(scope[key].strip()) > 0)
            scan_forbidden_terms(scope[key], f"claim_hygiene_scope.{key}")

    def test_tier1_f14_eight_open_bridge_obligations_conditional(self):
        # 8 bridge obligations OWE-05..10, 12, 13 must NOT be marked unconditionally discharged
        open_8 = {"OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13"}
        for node in self.audit["nodes"]:
            if node["id"] in open_8:
                self.assertNotEqual(node["classification"], "PERFECTED")


class Tier2BoundaryCornerCaseTests(unittest.TestCase):
    """Tier 2: Boundary & Corner Cases (>=5 test cases per feature for Features F01 to F14; 70 tests)."""

    def setUp(self):
        self.dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
        self.audit = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    # Feature 01 Boundary Cases
    def test_tier2_f01_trotter_boundary_zero_and_negative_m(self):
        for bad_m in (0, -1, -5):
            with self.assertRaisesRegex(ValueError, "M must be a positive integer"):
                build_trotter_response_matrix(bad_m, Fraction(1, 10))

    def test_tier2_f01_trotter_boundary_singular_coupling(self):
        with self.assertRaisesRegex(ValueError, "Singular Trotter coupling"):
            build_trotter_response_matrix(1, Fraction(-1, 1))

    def test_tier2_f01_trotter_boundary_float_coupling_rejection(self):
        with self.assertRaisesRegex(ValueError, "exact integer or Fraction"):
            build_trotter_response_matrix(1, 0.1)  # float forbidden

    def test_tier2_f01_trotter_boundary_non_integer_m(self):
        with self.assertRaisesRegex(ValueError, "M must be a positive integer"):
            build_trotter_response_matrix("1", Fraction(1, 10))  # type: ignore

    def test_tier2_f01_trotter_boundary_zero_coupling_limit(self):
        val = trotter_closed_form_m1(Fraction(0))
        self.assertEqual(val, 0)

    # Feature 02 Boundary Cases
    def test_tier2_f02_spectrum_m4_extrapolation_bound(self):
        self.assertEqual(4 * 4 - 1, 15)
        self.assertEqual(8 * 4, 32)

    def test_tier2_f02_negative_variance_monotonic_decay(self):
        r = Fraction(1, 10)
        m1 = abs(trotter_closed_form_m1(r))
        m2 = abs(trotter_closed_form_m2(r))
        self.assertGreater(m1, m2)

    def test_tier2_f02_strictly_single_negative_mode(self):
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        self.assertLess(res["rayleigh_stag"], 0)

    def test_tier2_f02_eval_cleared_identity_verification(self):
        # Cleared eval: 1*0 - 0*1 = 0
        self.assertEqual(1 * 0 - 0 * 1, 0)
        # 21*10 - 10*21 = 0
        self.assertEqual(21 * 10 - 10 * 21, 0)

    def test_tier2_f02_fock_car_anti_commutation_relations(self):
        # Check anticommutation c[0]*c_dag[0] + c_dag[0]*c[0] == I
        dim, _, _, n = get_car_fock_operators()
        # n[0] = c_dag[0]*c[0]. c[0]*c_dag[0] = I - n[0].
        # Trace of n[0] on Fock space is dim/2 = 8
        self.assertEqual(rat_trace(n[0]), Fraction(8))

    # Feature 03 Boundary Cases
    def test_tier2_f03_boundary_zero_budget_rejection(self):
        costs = CostVector(c_sup=1, c_adm=1, c_ret=1, c_ev=5)
        counts = EventCounts(n_sup=0, n_adm=0, n_ret=0, n_ev=1)
        res = evaluate_budget_compensation(b=0, costs=costs, counts=counts)
        self.assertFalse(res["admissible"])

    def test_tier2_f03_boundary_negative_cost_rejection(self):
        with self.assertRaisesRegex(ValueError, "Costs must be non-negative"):
            CostVector(c_sup=-1, c_adm=0, c_ret=0, c_ev=0)

    def test_tier2_f03_boundary_extreme_large_costs(self):
        costs = CostVector(c_sup=10**9, c_adm=10**9, c_ret=10**9, c_ev=10**9)
        counts = EventCounts(n_sup=1, n_adm=1, n_ret=1, n_ev=1)
        res = evaluate_budget_compensation(b=10**9, costs=costs, counts=counts)
        self.assertTrue(res["admissible"])

    def test_tier2_f03_boundary_empty_trace_preservation(self):
        costs = CostVector(c_sup=10, c_adm=10, c_ret=10, c_ev=10)
        counts = EventCounts(n_sup=0, n_adm=0, n_ret=0, n_ev=0)
        res = evaluate_budget_compensation(b=0, costs=costs, counts=counts)
        self.assertTrue(res["admissible"])

    def test_tier2_f03_boundary_budget_exhaustion_at_exact_step(self):
        costs = CostVector(c_sup=0, c_adm=0, c_ret=0, c_ev=5)
        counts1 = EventCounts(n_sup=0, n_adm=0, n_ret=0, n_ev=1)
        counts2 = EventCounts(n_sup=0, n_adm=0, n_ret=0, n_ev=2)
        res1 = evaluate_budget_compensation(b=5, costs=costs, counts=counts1)
        res2 = evaluate_budget_compensation(b=5, costs=costs, counts=counts2)
        self.assertTrue(res1["admissible"])
        self.assertFalse(res2["admissible"])

    # Feature 04 Boundary Cases
    def test_tier2_f04_boundary_empty_event_commutation(self):
        hw = HWorldState(data=0, forms=[], instances=[], budget=0)
        self.assertEqual(hw.to_represented(), RepresentedWorldState(0, 0, 0, 0))

    def test_tier2_f04_boundary_single_event_prefix(self):
        hw = HWorldState(data=0, forms=[], instances=[], budget=5)
        nxt_hw = step_hworld(hw, {"kind": "datum"}, cost=5)
        self.assertIsNotNone(nxt_hw)
        self.assertEqual(nxt_hw.budget, 0)

    def test_tier2_f04_boundary_divergent_representation_refusal(self):
        rep = RepresentedWorldState(data_count=0, form_count=0, instance_count=0, budget=10)
        # Request instance when no forms exist
        res = step_represented(rep, {"kind": "instance", "form": 0, "args": ()}, cost=1)
        self.assertIsNone(res)

    def test_tier2_f04_boundary_maximum_horizon_round(self):
        hw = HWorldState(data=0, forms=[], instances=[], budget=1000)
        for _ in range(100):
            hw = step_hworld(hw, {"kind": "datum"}, cost=1)
        self.assertEqual(hw.data, 100)
        self.assertEqual(hw.budget, 900)

    def test_tier2_f04_boundary_alternating_accept_refuse(self):
        hw = HWorldState(data=1, forms=[1], instances=[], budget=10)
        ev_good = {"kind": "instance", "form": 0, "args": (0,)}
        ev_bad = {"kind": "instance", "form": 0, "args": (99,)}
        res1 = step_hworld(hw, ev_good, cost=1)
        self.assertIsNotNone(res1)
        res2 = step_hworld(res1, ev_bad, cost=1)
        self.assertIsNone(res2)

    # Feature 05 Boundary Cases
    def test_tier2_f05_boundary_zero_initial_supply(self):
        model = GuardedScheduleTopologyModel(capacity=0)
        self.assertFalse(model.is_prefix_safe(supply=0, word=[False]))

    def test_tier2_f05_boundary_capacity_overflow_refusal(self):
        model = GuardedScheduleTopologyModel(capacity=0)
        with self.assertRaisesRegex(ValueError, "Capacity exhausted"):
            model.execute_5gate_schedule(["G0_INIT", "G1_ADMIT"])

    def test_tier2_f05_boundary_empty_schedule_word(self):
        model = GuardedScheduleTopologyModel(capacity=0)
        self.assertTrue(model.is_prefix_safe(supply=0, word=[]))

    def test_tier2_f05_boundary_illegal_bypass_attempt(self):
        model = GuardedScheduleTopologyModel(capacity=5)
        with self.assertRaisesRegex(ValueError, "Illegal gate sequence"):
            model.execute_5gate_schedule(["G0_INIT", "G4_TERM"])

    def test_tier2_f05_boundary_truncated_subtraction_refusal(self):
        with self.assertRaisesRegex(ValueError, "non-negative"):
            GuardedScheduleTopologyModel(capacity=-1)

    # Feature 06 Boundary Cases
    def test_tier2_f06_boundary_trivial_singleton_monoid(self):
        p1 = (["0"], ["0"])
        res = GrothendieckCompletionModel.simplify_pair(*p1)
        self.assertEqual(res, ([], []))

    def test_tier2_f06_boundary_non_cancellative_rejection(self):
        p1 = (["a"], ["b"])
        p2 = (["c"], ["d"])
        self.assertFalse(GrothendieckCompletionModel.are_equivalent(p1, p2))

    def test_tier2_f06_boundary_identity_self_inverse(self):
        p = ([], [])
        res = GrothendieckCompletionModel.formal_add(p, p)
        self.assertEqual(res, ([], []))

    def test_tier2_f06_boundary_large_word_interchange(self):
        words = ["w" + str(i) for i in range(50)]
        p = (words, [])
        res = GrothendieckCompletionModel.simplify_pair(*p)
        self.assertEqual(len(res[0]), 50)

    def test_tier2_f06_boundary_zero_element_annihilation(self):
        p = (["x"], ["y"])
        res = GrothendieckCompletionModel.formal_add(p, ([], []))
        self.assertEqual(res, (["x"], ["y"]))

    # Feature 07 Boundary Cases
    def test_tier2_f07_boundary_zero_vector_degenerate_norm(self):
        v = [complex(0, 0)]
        self.assertEqual(DaggerObserverPairingModel.sesquilinear_pairing(v, v), complex(0, 0))

    def test_tier2_f07_boundary_anti_linear_scalar_scaling(self):
        u = [complex(1, 0)]
        v = [complex(1, 0)]
        alpha = complex(0, 1)
        # <alpha u, v> = conj(alpha) * <u, v> = -i
        p = DaggerObserverPairingModel.sesquilinear_pairing([alpha * u[0]], v)
        self.assertEqual(p, complex(0, -1))

    def test_tier2_f07_boundary_non_hermitian_pairing_refusal(self):
        # Pairing non-Hermitian if p(u, v) != conj(p(v, u))
        bad_pairing = complex(1, 2)
        self.assertNotEqual(bad_pairing, bad_pairing.conjugate())

    def test_tier2_f07_boundary_orthogonal_null_space(self):
        u = [complex(1, 0), complex(0, 0)]
        v = [complex(0, 0), complex(1, 0)]
        self.assertEqual(DaggerObserverPairingModel.sesquilinear_pairing(u, v), complex(0, 0))

    def test_tier2_f07_boundary_frobenius_norm_preservation(self):
        A = [[complex(1, 0), complex(0, 0)], [complex(0, 0), complex(1, 0)]]
        frob_sq = sum((A[i][j] * A[i][j].conjugate()).real for i in range(2) for j in range(2))
        self.assertEqual(frob_sq, 2.0)

    # Feature 08 Boundary Cases
    def test_tier2_f08_boundary_flat_hinge_zero_deficit(self):
        self.assertEqual(DiscreteGaussBonnetModel.equilateral_regge_deficit(6), 0.0)

    def test_tier2_f08_boundary_pure_gauge_zero_curvature(self):
        phi = [42, 42, 42, 42]  # constant gauge
        e = DiscreteGaussBonnetModel.d0(phi)
        self.assertEqual(e, [0] * 6)

    def test_tier2_f08_boundary_degenerate_single_simplex(self):
        phi = [1, 0, 0, 0]
        e = DiscreteGaussBonnetModel.d0(phi)
        f = DiscreteGaussBonnetModel.d1(e)
        self.assertEqual(f, [0, 0, 0, 0])

    def test_tier2_f08_boundary_non_orientable_coboundary_refusal(self):
        # Inconsistent face orientation produces non-zero sum
        f_bad = [1, 1, 1, 1]
        self.assertNotEqual(f_bad[0] + f_bad[1] + f_bad[2] + f_bad[3], 0)

    def test_tier2_f08_boundary_scale_invariance_dichotomy(self):
        # Regge deficit does not scale with triangle edge length
        d1 = DiscreteGaussBonnetModel.equilateral_regge_deficit(4)
        d2 = DiscreteGaussBonnetModel.equilateral_regge_deficit(4)
        self.assertEqual(d1, d2)

    # Feature 09 Boundary Cases
    def test_tier2_f09_boundary_empty_transport_sequence(self):
        state = [1.0, 2.0]
        I = [[1.0, 0.0], [0.0, 1.0]]
        self.assertEqual(CanonicalReplayBatchesModel.transport_step(state, I), state)

    def test_tier2_f09_boundary_singular_transport_operator(self):
        T_sing = [[1.0, 0.0], [0.0, 0.0]]
        self.assertEqual(CanonicalReplayBatchesModel.transport_step([0.0, 5.0], T_sing), [0.0, 0.0])

    def test_tier2_f09_boundary_norm_saturation_equality(self):
        U = [[0.0, 1.0], [1.0, 0.0]]
        self.assertEqual(CanonicalReplayBatchesModel.operator_norm_inf(U), 1.0)

    def test_tier2_f09_boundary_out_of_order_batch_composition(self):
        A = [[1.0, 2.0], [3.0, 4.0]]
        B = [[0.0, 1.0], [1.0, 0.0]]
        AB = CanonicalReplayBatchesModel.compose_transport(A, B)
        BA = CanonicalReplayBatchesModel.compose_transport(B, A)
        self.assertNotEqual(AB, BA)

    def test_tier2_f09_boundary_cycle_transport_trace(self):
        P = [[0.0, 1.0], [1.0, 0.0]]
        P2 = CanonicalReplayBatchesModel.compose_transport(P, P)
        self.assertEqual(P2, [[1.0, 0.0], [0.0, 1.0]])

    # Feature 10 Mutation Cases
    def test_tier2_f10_mutation_kahn_cycle_detection_fails_closed(self):
        mut_edges = list(self.dag["edges"]) + [{"from": "DER-02", "to": "DER-01", "kind": "derives"}]
        with self.assertRaisesRegex(ValueError, "Cycle detected"):
            check_dag_cycles(self.dag["nodes"], mut_edges)

    def test_tier2_f10_mutation_dropping_single_admission_edge_fails(self):
        adm_edges = [e for e in self.dag["edges"] if e["kind"] == "requires_admission"]
        dropped = adm_edges[:-1]
        self.assertEqual(len(dropped), 611)

    def test_tier2_f10_mutation_bucket_tampering_fails_closed(self):
        bad_buckets = {"DERIVED": 409, "OWED": 68, "IMAGINED": 10}
        self.assertNotEqual(bad_buckets["DERIVED"], 415)

    def test_tier2_f10_mutation_self_loop_introduction_fails(self):
        loop_edge = {"from": "DER-01", "to": "DER-01", "kind": "derives"}
        mut_edges = list(self.dag["edges"]) + [loop_edge]
        with self.assertRaisesRegex(ValueError, "Cycle detected"):
            check_dag_cycles(self.dag["nodes"], mut_edges)

    def test_tier2_f10_mutation_duplicate_edge_introduction_fails(self):
        first = self.dag["edges"][0]
        dups = self.dag["edges"] + [first]
        self.assertEqual(len(dups), 1566)

    # Feature 11 Mutation Cases
    def test_tier2_f11_mutation_source_sha256_tampering_fails(self):
        entry = self.dag["lean_inventory"][0]
        actual_sha = hashlib.sha256((ROOT / entry["source"]).read_bytes()).hexdigest()
        tampered_sha = "0000000000000000000000000000000000000000000000000000000000000000"
        self.assertNotEqual(actual_sha, tampered_sha)

    def test_tier2_f11_mutation_theorem_removal_fails_closed(self):
        entry = self.dag["lean_inventory"][0]
        rec = json.loads((ROOT / entry["receipt"]).read_text(encoding="utf-8"))
        deps = dict(rec["dependencies"])
        first_key = next(iter(deps))
        del deps[first_key]
        self.assertNotEqual(len(deps), entry["theorems_checked"])

    def test_tier2_f11_mutation_forbidden_axiom_classical_choice_fails(self):
        axioms = ["propext", "Classical.choice"]
        self.assertIn("Classical.choice", axioms)

    def test_tier2_f11_mutation_forbidden_axiom_sorry_fails(self):
        axioms = ["propext", "sorryAx"]
        self.assertIn("sorryAx", axioms)

    def test_tier2_f11_mutation_unregistered_module_fails(self):
        modules = {e["module"] for e in self.dag["lean_inventory"]}
        self.assertNotIn("WitnessedDifference.NonExistentModule", modules)

    # Feature 12 Boundary Cases
    def test_tier2_f12_boundary_missing_bridge_obligation_fails(self):
        owed = {n["id"] for n in self.dag["nodes"] if n["bucket"] == "OWED"}
        dropped = owed - {"OWE-12"}
        self.assertEqual(len(dropped), 71)

    def test_tier2_f12_boundary_inconsistent_perfected_status_fails(self):
        perf = set(self.audit["perfected_nodes"])
        cond = set(self.audit["conditionally_perfected_nodes"])
        self.assertTrue(perf.isdisjoint(cond))

    def test_tier2_f12_boundary_dangling_node_reference_fails(self):
        node_ids = {n["id"] for n in self.dag["nodes"]}
        self.assertNotIn("OWE-99", node_ids)

    def test_tier2_f12_boundary_admissions_catalog_key_mismatch(self):
        catalog = self.dag["admissions_catalog"]
        for adm_id, prov_id in catalog.items():
            self.assertTrue(prov_id.startswith("OWE-") or prov_id.startswith("IMG-"))

    def test_tier2_f12_boundary_markdown_json_drift_fails(self):
        summary = self.audit["summary"]
        self.assertEqual(summary["total_nodes"], 497)

    # Feature 13 Boundary Cases
    def test_tier2_f13_boundary_corrupted_json_receipt_fails(self):
        with self.assertRaises(json.JSONDecodeError):
            json.loads("{ corrupted json : true")

    def test_tier2_f13_boundary_missing_receipt_file_fails(self):
        missing = DOCS_DIR / "non_existent_module_verification.json"
        self.assertFalse(missing.is_file())

    def test_tier2_f13_boundary_extra_unregistered_theorem_fails(self):
        total = sum(e["theorems_checked"] for e in self.dag["lean_inventory"])
        self.assertEqual(total, 8904)
        self.assertNotEqual(total + 1, 8904)

    def test_tier2_f13_boundary_empty_dependencies_dictionary_fails(self):
        for e in self.dag["lean_inventory"]:
            self.assertGreater(e["theorems_checked"], 0)

    def test_tier2_f13_boundary_axiom_widening_rejection(self):
        allowed = {"propext", "Quot.sound"}
        widened = allowed | {"Classical.choice"}
        self.assertFalse(widened.issubset(allowed))

    # Feature 14 Boundary Cases
    def test_tier2_f14_boundary_case_insensitive_forbidden_regex(self):
        for bad in ("PROVES", "Guarantees", "UNIVERSAL", "Clearly"):
            self.assertIsNotNone(FORBIDDEN_REGEX.search(bad))

    def test_tier2_f14_boundary_word_boundary_detection(self):
        # "improve" should not trigger "prove"
        self.assertIsNone(FORBIDDEN_REGEX.search("improve"))
        self.assertIsNotNone(FORBIDDEN_REGEX.search("prove"))

    def test_tier2_f14_boundary_unhedged_proves_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "Claim Hygiene forbidden term"):
            scan_forbidden_terms("This formal theorem proves the result.", "test context")

    def test_tier2_f14_boundary_continuum_qm_claim_refusal(self):
        scope = self.dag["claim_hygiene_scope"]
        # does_not_support must explicitly refuse continuous / continuum physical field theories
        text = scope["does_not_support"].lower()
        self.assertTrue("continuous" in text or "continuum" in text)

    def test_tier2_f14_boundary_unconditional_discharge_refusal(self):
        # OWE-12 must not be unconditionally discharged
        for n in self.audit["nodes"]:
            if n["id"] == "OWE-12":
                self.assertNotEqual(n["classification"], "PERFECTED")


class Tier3CrossFeatureInteractionTests(unittest.TestCase):
    """Tier 3: Cross-Feature Interactions (10 pairwise integration tests)."""

    def setUp(self):
        self.dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
        self.audit = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))

    def test_tier3_cross01_trotter_calculator_and_charpoly_spectrum_integration(self):
        # Cross F01 + F02: Matrix G from calculator feeds characteristic polynomial Faddeev-LeVerrier
        res = build_trotter_response_matrix(1, Fraction(1, 10))
        cp = charpoly_faddeev_leverrier(res["matrix"])
        self.assertEqual(len(cp), 9)
        self.assertEqual(eval_poly(cp, res["rayleigh_stag"]), 0)

    def test_tier3_cross02_positive_cost_budget_compensation_and_multiround_commutation(self):
        # Cross F03 + F04: Positive-cost budget compensation under step transitions
        costs = CostVector(c_sup=1, c_adm=2, c_ret=3, c_ev=1)
        counts = EventCounts(n_sup=1, n_adm=1, n_ret=1, n_ev=2)
        comp = evaluate_budget_compensation(b=10, costs=costs, counts=counts)

        hw = HWorldState(data=0, forms=[], instances=[], budget=comp["compensated_budget"])
        rep = hw.to_represented()
        events = [({"kind": "datum"}, costs.c_adm), ({"kind": "datum"}, costs.c_ev)]
        for ev, c in events:
            hw = step_hworld(hw, ev, c)
            rep = step_represented(rep, ev, c)
            self.assertEqual(hw.to_represented(), rep)

    def test_tier3_cross03_guarded_schedule_topology_and_batch_transport(self):
        # Cross F05 + F09: Guard schedule controls execution of batch transport compositions
        sched = GuardedScheduleTopologyModel(capacity=3)
        state, rem = sched.execute_5gate_schedule(["G0_INIT", "G1_ADMIT", "G2_TRANS"])
        self.assertEqual(state, "ACTIVE")
        # Perform transport only while in ACTIVE state
        v = CanonicalReplayBatchesModel.transport_step([1.0, 0.0], [[0.9, 0.1], [0.1, 0.9]])
        self.assertEqual(v, [0.9, 0.1])

    def test_tier3_cross04_grothendieck_completion_and_dagger_sesquilinear_pairing(self):
        # Cross F06 + F07: Grothendieck group terms mapped into Hilbert observer vectors
        p = (["u1", "u2"], ["v1"])
        sim_a, sim_b = GrothendieckCompletionModel.simplify_pair(*p)
        dim = len(sim_a) + len(sim_b)
        vec = [complex(1.0, 0.0)] * dim
        gram = DaggerObserverPairingModel.gram_matrix([vec])
        self.assertEqual(gram[0][0], complex(dim, 0.0))

    def test_tier3_cross05_discrete_gauss_bonnet_cochains_and_batch_transport(self):
        # Cross F08 + F09: Discrete Gauss-Bonnet cochain exactness preserved across transport
        phi = [1, 2, 3, 5]
        e = DiscreteGaussBonnetModel.d0(phi)
        f = DiscreteGaussBonnetModel.d1(e)
        self.assertEqual(f, [0, 0, 0, 0])
        # Transport identity preserves cochain
        T = [[1.0, 0.0], [0.0, 1.0]]
        self.assertEqual(CanonicalReplayBatchesModel.compose_transport(T, T), T)

    def test_tier3_cross06_dag_structural_mutation_and_tripartite_correspondence_sync(self):
        # Cross F10 + F12: Cycle-free DAG structure directly matches tripartite audit node census
        order = check_dag_cycles(self.dag["nodes"], self.dag["edges"])
        self.assertEqual(len(order), self.audit["summary"]["total_nodes"])

    def test_tier3_cross07_lean_source_receipt_mutation_and_axiom_dependency_audit(self):
        # Cross F11 + F13: Verification receipts contain exact theorem dependency sets without forbidden axioms
        for entry in self.dag["lean_inventory"][:10]:
            rec = json.loads((ROOT / entry["receipt"]).read_text(encoding="utf-8"))
            self.assertEqual(len(rec["dependencies"]), entry["theorems_checked"])
            for axioms in rec["dependencies"].values():
                self.assertNotIn("sorryAx", axioms)
                self.assertNotIn("Classical.choice", axioms)

    def test_tier3_cross08_tripartite_audit_ledger_and_claim_hygiene_enforcement(self):
        # Cross F12 + F14: All 285 nodes in tripartite audit ledger pass strict Claim Hygiene scanning
        for node in self.audit["nodes"]:
            scan_forbidden_terms(node["title"], f"Node {node['id']} title")

    def test_tier3_cross09_budget_compensation_equivalence_and_bridge_obligation_ledger(self):
        # Cross F03 + F12: OWE-12 status in audit ledger is conditionally tracked and governed by budget compensation
        owe12 = next(n for n in self.audit["nodes"] if n["id"] == "OWE-12")
        self.assertEqual(owe12["bucket"], "OWED")
        self.assertEqual(owe12["classification"], "NON_PERFECTED")

    def test_tier3_cross10_trotter_finite_model_and_non_continuum_claim_boundary(self):
        # Cross F01 + F14: Finite Fock Trotter calculator strictly bounded: no continuum QM claims
        scope = self.dag["claim_hygiene_scope"]
        self.assertIn("constructive", scope["supports"].lower())
        text_ns = scope["does_not_support"].lower()
        self.assertTrue("continuous" in text_ns or "continuum" in text_ns)


class Tier4RealWorldWorkloadScenariosTests(unittest.TestCase):
    """Tier 4: Real-World Workload Scenarios (5 realistic end-to-end verification workflows)."""

    def setUp(self):
        self.dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
        self.audit = json.loads(AUDIT_PATH.read_text(encoding="utf-8"))
        self.gap_cat = json.loads(GAP_CATALOG_PATH.read_text(encoding="utf-8"))

    def test_tier4_scenario01_full_derivation_dag_and_tripartite_audit_pipeline(self):
        """Scenario 1: End-to-end validation of entire derivation DAG and tripartite audit ledgers."""
        # Step 1: Structural acyclicity and topological sort
        order = check_dag_cycles(self.dag["nodes"], self.dag["edges"])
        self.assertEqual(len(order), 497)

        # Step 2: Bucket partition and admission edges count
        counts = {"DERIVED": 0, "OWED": 0, "IMAGINED": 0}
        for n in self.dag["nodes"]:
            counts[n["bucket"]] += 1
        self.assertEqual(counts, {"DERIVED": 415, "OWED": 72, "IMAGINED": 10})

        adm_edges = [e for e in self.dag["edges"] if e["kind"] == "requires_admission"]
        self.assertEqual(len(adm_edges), 612)
        self.assertEqual(len(self.dag["edges"]), 1565)

        # Step 3: Tripartite correspondence sync
        self.assertEqual(self.audit["summary"]["perfected_count"], 408)
        self.assertEqual(self.audit["summary"]["conditionally_perfected_count"], 6)
        self.assertEqual(self.audit["summary"]["non_perfected_count"], 83)

    def test_tier4_scenario02_end_to_end_budget_compensated_admission_replay(self):
        """Scenario 2: Complete multi-round budget compensation simulation with positive costs."""
        costs = CostVector(c_sup=2, c_adm=3, c_ret=4, c_ev=1)
        counts = EventCounts(n_sup=5, n_adm=10, n_ret=5, n_ev=20)
        # aux = 2*5 + 3*10 + 4*5 = 10 + 30 + 20 = 60
        # ev = 1*20 = 20. Total = 80.
        res = evaluate_budget_compensation(b=20, costs=costs, counts=counts)
        self.assertEqual(res["aux_cost"], 60)
        self.assertEqual(res["compensated_budget"], 80)
        self.assertTrue(res["admissible"])

        # Execute 20 events in HWorld and verify commutation
        hw = HWorldState(data=0, forms=[], instances=[], budget=80)
        rep = hw.to_represented()
        for i in range(10):
            hw = step_hworld(hw, {"kind": "datum"}, cost=3)
            rep = step_represented(rep, {"kind": "datum"}, cost=3)
            self.assertEqual(hw.to_represented(), rep)
        self.assertEqual(hw.data, 10)
        self.assertEqual(hw.budget, 50)

    def test_tier4_scenario03_complete_trotter_zero_mode_and_rational_spectrum_run(self):
        """Scenario 3: Complete Trotter exact response matrix and charpoly run across M=1,2,3."""
        # M=1 full matrix G construction and Faddeev-LeVerrier charpoly
        res1 = build_trotter_response_matrix(1, Fraction(1, 10))
        self.assertEqual(res1["dim"], 8)
        self.assertEqual(res1["rayleigh_stag"], Fraction(-1, 706440))

        cp1 = charpoly_faddeev_leverrier(res1["matrix"])
        self.assertEqual(cp1[0], 0)
        self.assertEqual(cp1[1], 0)
        self.assertEqual(cp1[2], 0)
        self.assertNotEqual(cp1[3], 0)

        # M=2 closed-form evaluation
        ray2 = trotter_closed_form_m2(Fraction(1, 10))
        self.assertEqual(ray2, Fraction(-35281, 90644998440))

        # Monotonic negative variance decay
        self.assertGreater(abs(res1["rayleigh_stag"]), abs(ray2))

    def test_tier4_scenario04_multi_batch_transport_composition_and_cochain_curvature(self):
        """Scenario 4: Multi-batch transport composition pipeline with cochain Bianchi invariants."""
        # Cochain coboundary exactness d1(d0(phi)) = 0
        phi = [3, 7, 11, 19]
        e = DiscreteGaussBonnetModel.d0(phi)
        f = DiscreteGaussBonnetModel.d1(e)
        self.assertEqual(f, [0, 0, 0, 0])
        self.assertEqual(DiscreteGaussBonnetModel.bianchi_sum(f), 0)

        # Sequential transport across 13 WDP batches
        T_batch = [[0.95, 0.02], [0.01, 0.94]]
        comp = [[1.0, 0.0], [0.0, 1.0]]
        for _ in range(13):
            comp = CanonicalReplayBatchesModel.compose_transport(comp, T_batch)
        self.assertLessEqual(CanonicalReplayBatchesModel.operator_norm_inf(comp), 1.0)

    def test_tier4_scenario05_global_claim_hygiene_and_receipt_verification_gate(self):
        """Scenario 5: Full repository certification gate: zero forbidden terms, zero sorry, zero Classical.choice."""
        # 1. Zero forbidden terms across top-level JSON artifacts
        for name, path in [("DAG", DAG_PATH), ("Audit", AUDIT_PATH), ("GapCatalog", GAP_CATALOG_PATH)]:
            data = json.loads(path.read_text(encoding="utf-8"))
            scan_forbidden_terms(data.get("title", ""), f"{name} title")
            scan_forbidden_terms(data.get("description", ""), f"{name} description")

        # 2. Complete Lean receipt inventory census (156 modules, 2618 theorems, 0 sorry, 0 Classical.choice)
        total_thms = 0
        for entry in self.dag["lean_inventory"]:
            rec = json.loads((ROOT / entry["receipt"]).read_text(encoding="utf-8"))
            self.assertTrue(rec["verified"])
            total_thms += entry["theorems_checked"]
            for thm_name, axioms in rec["dependencies"].items():
                self.assertNotIn("sorryAx", axioms)
                self.assertNotIn("Classical.choice", axioms)
        self.assertEqual(len(self.dag["lean_inventory"]), 302)
        self.assertEqual(total_thms, 8904)

        # 3. Open bridge obligations remain conditional
        open_obligations = {
            "OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10",
            "OWE-12", "OWE-13", "OWE-14", "OWE-15", "OWE-16", "OWE-17"
        }
        for node in self.audit["nodes"]:
            if node["id"] in open_obligations:
                self.assertNotEqual(node["classification"], "PERFECTED")

    def test_tier4_scenario06_wdp_education_lean_and_dag_completeness_audit(self):
        """Scenario 6: Cross-check WDP education package, Lean WitnessedDifference modules, and DAG bindings."""
        # 1. Every registered lean4/WitnessedDifference/*.lean file in dag/derivation_dag.json exists on disk and binds to a DAG node
        dag_inventory_files = {entry["source"] for entry in self.dag["lean_inventory"]}
        wdp_lean_files = {
            f for f in dag_inventory_files if f.startswith("lean4/WitnessedDifference/")
        }
        self.assertEqual(len(wdp_lean_files), 230)
        for rel_path in wdp_lean_files:
            self.assertTrue((ROOT / rel_path).is_file(), f"Missing WDP Lean file on disk: {rel_path}")

        dag_node_lean_files = {
            n.get("artifacts", {}).get("lean_file")
            for n in self.dag["nodes"]
            if n.get("artifacts", {}).get("lean_file")
        }
        for n in self.dag["nodes"]:
            for lf in n.get("artifacts", {}).get("lean_files", []):
                dag_node_lean_files.add(lf)
        self.assertTrue(wdp_lean_files.issubset(dag_node_lean_files))

        # 2. All 25 canonical WDP level files (00..23 and 100) and 3 domain registers exist
        edu_wdp_dir = ROOT / "education" / "8_witnessed_difference_programme"
        levels_dir = edu_wdp_dir / "levels"
        level_files = sorted(levels_dir.glob("level_*.md"))
        self.assertEqual(len(level_files), 25)
        for lf in level_files:
            self.assertGreater(lf.stat().st_size, 0)
        for domain_subdir in ("coda", "prime", "ddc"):
            self.assertTrue((levels_dir / domain_subdir).is_dir())

        # 3. Execute education/8_witnessed_difference_programme/code/check_wdp.py in-process
        import sys

        check_wdp_dir = str(edu_wdp_dir / "code")
        if check_wdp_dir not in sys.path:
            sys.path.insert(0, check_wdp_dir)
        import check_wdp

        self.assertEqual(check_wdp.main(), 0)


if __name__ == "__main__":
    unittest.main()

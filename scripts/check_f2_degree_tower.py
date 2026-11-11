#!/usr/bin/env python3
"""Exact F2 check of the degree-tower repair cost, the witness trichotomy on gauge boards,
and the per-operation checker with its negative fixtures. Every figure is
FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; nothing is copied and
no legacy data file is loaded):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795, code/rust/src/wdp/ddc/degree_tower.rs
  (`BinaryCochainSegment::new` checks next o previous = 0 on basis vectors; `diagnose`
  gives phi, gamma and the class Exact / StabilizedSurvivor / Open;
  `DetectThenRepairPacket::verify`; `simplex_boundary_segment`; MAX_SIMPLEX_DEGREE = 62)
  with code/rust/src/functional/phi1.rs (`Phi1Functional::binary`),
  code/rust/src/functional/gamma2.rs (`Gamma2Functional::binary`) and
  code/rust/src/functional/binary_degree.rs (MAX_EXHAUSTIVE_BINARY_DOMAIN_DIM = 20).
- TFQM 127b151..., code/rust/src/wdp/ddc/op_verification.rs (`verify_step_with_witness`,
  `VerifiedTrace`).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120, code/rust/pfp_runtime/src/f2.rs
  (`GaugeBoard::classify`: chain law first, then the syndrome, then a gauge or a separator
  from a kernel basis of D0^T) and code/rust/core_majorana/src/complexes.rs with
  code/rust/tests/core_wdp/test_prime_majorana_detector_adequacy.rs (the 2x2 torus).

Degree tower. A segment is previous: F2^a -> F2^b and next: F2^b -> F2^c, given as row
lists (rows index the codomain). next o previous = 0 is checked on every basis vector of
F2^a and refused otherwise. For a residual r in F2^b:
  TASK: the least number of bit flips taking r into im(previous).
  COMPARISON CLASS: every u in F2^b (equivalently every source vector in F2^a).
  COST MEASURE: Hamming weight of u. This is phi(r) = min_x |r - previous(x)|.
  gamma(r) is the number of nonzero coordinates of next(r).
phi is computed by enumerating all 2^a source vectors when a <= 20. Above 20 it answers
only 0 (r in the image, by F2 elimination) or the weight of r when that weight is at most
one (sound: a nonzero residual outside the image has phi >= 1, and 0 is in the image), and
refuses otherwise. On simplex_boundary_segment(k) (k+2 vertices, previous is the incidence
of k-subsets in (k+1)-subsets, next the all-ones row) the unit residual e0 has
phi = gamma = 1, and the repair u = e0 gives the zero cochain (Exact, gamma 0) at cost
1 = phi, for k = 1..4 (dimensions (3,3), (6,4), (10,5), (15,6), exhaustive) and for k = 62
(previous domain 2016, residual dimension 64, by the weight-one branch). The Lean module
WitnessedDifference.F2WitnessTrichotomy carries the same minimum for every weight-one
residual with nonzero syndrome on a valid board (`unit_packet`) and decides the k = 1..4
instances (`simplex_packets`).

Witness trichotomy. A board is (D0, D1) over F2 with D0: vertices -> edges, D1: edges ->
faces. BOARD_INVALID when D1 D0 != 0 (checked first); LOCAL_CURVATURE with the syndrome
D1 a != 0; GAUGE_EXACT with lambda, D0 lambda = a; GLOBAL_H1_OBSTRUCTION with a
separator z, D0^T z = 0 and <a, z> = 1, taken from a kernel basis of D0^T. A missing
separator for a closed non-exact cochain is an internal error, never a verdict. Every
verdict is replayed from (D0, D1, a) alone by `verify_verdict`.

Per-operation checker. A state is (segment, residual, adequate). ExactRepair needs the
same carrier, an Exact state with gamma 0 before, Exact with gamma 0 after, the zero
residual after, and an adequate detector. ResidualProjection keeps the carrier and both
phi and gamma. Integration, Refusal and Terminalize do not change the state; Terminalize
needs gamma = 0. ContextExposure, Lift and Descent must change the carrier; Lift needs a
licence and a closed non-exact state (or an inadequate detector); Descent needs a loss
ledger; ContextExposure may not lower phi or gamma. A trace absorbs after Terminalize and,
after a refusal, only admits ContextExposure, Lift or Terminalize.

Not checked here: the refusal-reason codes of the operation alphabet (ddc_alphabet.rs is
not read), any H^1 class coordinates beyond the two separator pairings on the torus, and
anything outside these finite fixtures. All arithmetic is on Python ints (bit masks); no
float or bool is accepted as a matrix or vector entry.

Usage: python3 scripts/check_f2_degree_tower.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused with the expected code.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "check_cycle_balance_phi1", ROOT / "scripts/check_cycle_balance_phi1.py")
_CB = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_CB)

Refusal = _CB.Refusal          # the shared refusal type of the exact checks
int_mat_mul = _CB.mat_mul      # integer product, reduced mod 2 below as a cross-check

MAX_EXHAUSTIVE_DOMAIN_DIM = 20
MAX_SIMPLEX_DEGREE = 62


class InternalError(Exception):
    """A broken invariant of this checker (never a verdict about the input)."""


class Coded(Refusal):
    """A refusal carrying a stable code."""

    def __init__(self, code, detail=""):
        super().__init__(f"{code}{': ' + detail if detail else ''}")
        self.code = code


# ---------------------------------------------------------------- bits and maps
def _bit(x, name):
    if type(x) is not int or x not in (0, 1):
        raise Coded("EntryNotBinary", f"{name}: {x!r}")
    return x


def check_bits(v, n, name):
    if not isinstance(v, (list, tuple)):
        raise Coded("InputDimensionMismatch", f"{name}: not a list")
    if len(v) != n:
        raise Coded("InputDimensionMismatch", f"{name}: expected {n}, got {len(v)}")
    return [_bit(x, name) for x in v]


def to_mask(v):
    return sum(1 << i for i, x in enumerate(v) if x)


def from_mask(m, n):
    return [(m >> i) & 1 for i in range(n)]


def weight(m):
    return bin(m).count("1")


class BinaryMap:
    """F2^domain -> F2^len(rows); rows index the codomain. Columns are kept as bit masks."""

    def __init__(self, domain_dim, rows, name="map"):
        if type(domain_dim) is not int or domain_dim < 0:
            raise Coded("RaggedMatrix", f"{name}: bad domain dimension")
        if not isinstance(rows, (list, tuple)):
            raise Coded("RaggedMatrix", f"{name}: rows are not a list")
        for r, row in enumerate(rows):
            if not isinstance(row, (list, tuple)) or len(row) != domain_dim:
                raise Coded("RaggedMatrix", f"{name}: row {r}")
            for x in row:
                _bit(x, name)
        self.domain_dim = domain_dim
        self.rows = [list(r) for r in rows]
        self.codomain_dim = len(rows)
        self.cols = [sum(1 << r for r in range(len(rows)) if rows[r][c])
                     for c in range(domain_dim)]
        self.row_masks = [to_mask(r) for r in rows]

    @classmethod
    def zero(cls, domain_dim, codomain_dim):
        return cls(domain_dim, [[0] * domain_dim for _ in range(codomain_dim)])

    def apply_mask(self, x):
        out = 0
        for c in range(self.domain_dim):
            if (x >> c) & 1:
                out ^= self.cols[c]
        return out

    def __eq__(self, other):
        return (isinstance(other, BinaryMap) and self.domain_dim == other.domain_dim
                and self.rows == other.rows)


def span_basis(masks):
    """Reduced echelon basis {pivot: vector} of the F2 span of `masks`."""
    basis = {}
    for v in masks:
        for p in sorted(basis, reverse=True):
            if (v >> p) & 1:
                v ^= basis[p]
        if v:
            p = v.bit_length() - 1
            for q in list(basis):
                if (basis[q] >> p) & 1:
                    basis[q] ^= v
            basis[p] = v
    return basis


def reduce(v, basis):
    for p in sorted(basis, reverse=True):
        if (v >> p) & 1:
            v ^= basis[p]
    return v


def in_image(bmap, target):
    return reduce(target, span_basis(bmap.cols)) == 0


def rank(masks):
    return len(span_basis(masks))


def phi(bmap, target):
    """Least Hamming distance from `target` (a mask) to im(bmap)."""
    n = bmap.domain_dim
    if n > MAX_EXHAUSTIVE_DOMAIN_DIM:
        if in_image(bmap, target):
            return 0
        w = weight(target)
        if w <= 1:
            return w
        raise Coded("ExhaustiveSearchTooLarge", f"domain {n} > {MAX_EXHAUSTIVE_DOMAIN_DIM}")
    best = bmap.codomain_dim
    image = 0
    # Gray-code walk over all 2^n source vectors: one column xor per step.
    for step in range(1 << n):
        if step:
            image ^= bmap.cols[(step & -step).bit_length() - 1]
        best = min(best, weight(image ^ target))
    return best


def gamma(next_map, residual):
    return sum(weight(row & residual) & 1 for row in next_map.row_masks)


# ---------------------------------------------------------------- degree tower
EXACT, SURVIVOR, OPEN = "Exact", "StabilizedSurvivor", "Open"


class Segment:
    def __init__(self, degree, previous, next_map):
        if previous.codomain_dim != next_map.domain_dim:
            raise Coded("CompositionDimensionMismatch",
                        f"{previous.codomain_dim} != {next_map.domain_dim}")
        for c in range(previous.domain_dim):
            target = next_map.apply_mask(previous.cols[c])
            if target:
                raise Coded("CochainIdentityViolation",
                            f"source basis {c}, target row {(target & -target).bit_length() - 1}")
        self.degree, self.previous, self.next = degree, previous, next_map

    @property
    def residual_dim(self):
        return self.previous.codomain_dim

    def diagnose(self, residual):
        if type(residual) is not int:
            residual = to_mask(check_bits(residual, self.residual_dim, "residual"))
        p, g = phi(self.previous, residual), gamma(self.next, residual)
        cls = EXACT if p == 0 else (SURVIVOR if g == 0 else OPEN)
        return {"degree": self.degree, "phi": p, "gamma": g, "class": cls}

    def __eq__(self, other):
        return (isinstance(other, Segment) and self.previous == other.previous
                and self.next == other.next)


def verify_packet(segment, residual, update):
    """Detect-then-repair: Open before, Exact with gamma 0 after, cost equal to phi."""
    r = to_mask(check_bits(residual, segment.residual_dim, "residual"))
    u = to_mask(check_bits(update, segment.residual_dim, "repair_update"))
    before = segment.diagnose(r)
    if before["class"] != OPEN:
        raise Coded("DetectionIsNotOpen", before["class"])
    after = segment.diagnose(r ^ u)
    if after["class"] != EXACT or after["gamma"] != 0:
        raise Coded("RepairIsNotResolved", str(after))
    cost = weight(u)
    if cost != before["phi"]:
        raise Coded("RepairIsNotMinimal", f"expected {before['phi']}, got {cost}")
    return {"before": before, "after": after, "repair_cost": cost}


def simplex_boundary_segment(degree):
    if type(degree) is not int or degree <= 0:
        raise Coded("DegreeMustBePositive", repr(degree))
    if degree > MAX_SIMPLEX_DEGREE:
        raise Coded("SimplexDegreeTooLarge", f"{degree} > {MAX_SIMPLEX_DEGREE}")
    nv = degree + 2
    prev_cells = list(combinations(range(nv), degree))
    res_cells = list(combinations(range(nv), degree + 1))
    rows = [[int(set(p) <= set(r)) for p in prev_cells] for r in res_cells]
    previous = BinaryMap(len(prev_cells), rows, "previous")
    next_map = BinaryMap(len(res_cells), [[1] * len(res_cells)], "next")
    return Segment(degree, previous, next_map)


def unit_packet(degree):
    seg = simplex_boundary_segment(degree)
    e0 = [1] + [0] * (seg.residual_dim - 1)
    return seg, verify_packet(seg, e0, e0)


# ---------------------------------------------------------------- gauge boards
def _rows01(M, name):
    if not isinstance(M, (list, tuple)) or not M:
        raise Coded("ShapeMismatch", f"{name}: empty")
    w = len(M[0]) if isinstance(M[0], (list, tuple)) else -1
    if w < 1 or any(not isinstance(r, (list, tuple)) or len(r) != w for r in M):
        raise Coded("ShapeMismatch", f"{name}: ragged")
    return [[_bit(x, name) for x in r] for r in M]


def board(d0, d1):
    d0, d1 = _rows01(d0, "d0"), _rows01(d1, "d1")
    if len(d1[0]) != len(d0):
        raise Coded("DimensionMismatch", "d1 columns != d0 rows")
    return BinaryMap(len(d0[0]), d0, "d0"), BinaryMap(len(d0), d1, "d1")


def chain_product(D0, D1):
    """D1 D0 over F2 as bit masks, cross-checked against the integer product mod 2."""
    prod = [D1.apply_mask(c) for c in D0.cols]          # one mask per vertex
    ints = int_mat_mul(D1.rows, D0.rows)
    mod2 = [[x % 2 for x in row] for row in ints]
    as_masks = [sum(1 << f for f in range(len(mod2)) if mod2[f][v]) for v in range(D0.domain_dim)]
    if as_masks != prod:
        raise InternalError("bit-mask and integer chain products disagree")
    return mod2


def kernel_basis_transpose(D0):
    """A basis of ker D0^T, i.e. of {z in F2^E : <col_v, z> = 0 for every vertex v}."""
    E = D0.codomain_dim
    cons = span_basis(D0.cols)                # the row space of D0^T, reduced
    pivots = set(cons)
    basis = []
    for free in range(E):
        if free in pivots:
            continue
        z = 1 << free
        for p, v in cons.items():
            if (v >> free) & 1:
                z |= 1 << p
        basis.append(z)
    for z in basis:
        if any(weight(c & z) & 1 for c in D0.cols):
            raise InternalError("kernel basis vector not annihilated")
    if len(basis) + len(cons) != E:
        raise InternalError("rank plus nullity differs from the edge count")
    return basis


def solve(D0, a):
    """lambda with D0 lambda = a, or None."""
    basis, track = {}, {}
    for c, v in enumerate(D0.cols):
        t = 1 << c
        for p in sorted(basis, reverse=True):
            if (v >> p) & 1:
                v ^= basis[p]
                t ^= track[p]
        if v:
            p = v.bit_length() - 1
            basis[p], track[p] = v, t
    lam = 0
    for p in sorted(basis, reverse=True):
        if (a >> p) & 1:
            a ^= basis[p]
            lam ^= track[p]
    return lam if a == 0 else None


def classify(d0, d1, a):
    D0, D1 = board(d0, d1)
    av = to_mask(check_bits(a, D0.codomain_dim, "a"))
    prod = chain_product(D0, D1)
    if any(any(r) for r in prod):
        return {"verdict": "BOARD_INVALID", "product": prod}
    syn = D1.apply_mask(av)
    if syn:
        return {"verdict": "LOCAL_CURVATURE", "syndrome": from_mask(syn, D1.codomain_dim)}
    lam = solve(D0, av)
    if lam is not None:
        return {"verdict": "GAUGE_EXACT", "lambda": from_mask(lam, D0.domain_dim)}
    basis = kernel_basis_transpose(D0)
    for z in basis:
        if weight(av & z) & 1:
            return {"verdict": "GLOBAL_H1_OBSTRUCTION", "separator": from_mask(z, D0.codomain_dim)}
    raise InternalError(f"SeparatorMissing (dim ker = {len(basis)})")


def verify_verdict(d0, d1, a, verdict):
    """Replay a verdict from (d0, d1, a) alone; raise Refusal on a forged one."""
    D0, D1 = board(d0, d1)
    av = to_mask(check_bits(a, D0.codomain_dim, "a"))
    prod = chain_product(D0, D1)
    invalid = any(any(r) for r in prod)
    kind = verdict.get("verdict")
    if kind == "BOARD_INVALID":
        if not invalid:
            raise Coded("ForgedBoardInvalid")
        return
    if invalid:
        raise Coded("BoardInvalidNotReported")
    syn = D1.apply_mask(av)
    if kind == "LOCAL_CURVATURE":
        if not syn or from_mask(syn, D1.codomain_dim) != verdict.get("syndrome"):
            raise Coded("ForgedSyndrome")
        return
    if syn:
        raise Coded("CurvatureNotReported")
    if kind == "GAUGE_EXACT":
        lam = to_mask(check_bits(verdict.get("lambda"), D0.domain_dim, "lambda"))
        if D0.apply_mask(lam) != av:
            raise Coded("ForgedGauge", "D0 lambda != a")
        return
    if kind == "GLOBAL_H1_OBSTRUCTION":
        z = to_mask(check_bits(verdict.get("separator"), D0.codomain_dim, "separator"))
        if any(weight(c & z) & 1 for c in D0.cols):
            raise Coded("ForgedSeparator", "D0^T z != 0")
        if not weight(av & z) & 1:
            raise Coded("ForgedSeparator", "<a, z> = 0")
        return
    raise Coded("UnknownVerdict", repr(kind))


TRI_D0 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
TRI_D1 = [[1, 1, 1]]
LOOP_D1 = [[0, 0, 0]]
BAD_D1 = [[1, 0, 0]]
TORUS_D0 = [[1, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 1],
            [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1]]
TORUS_D1 = [[1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0, 0],
            [1, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1]]
LOGICAL_X = [0, 1, 0, 1, 0, 0, 0, 0]
LOGICAL_Z = [0, 0, 0, 0, 1, 1, 0, 0]
SEP_X = [1, 1, 0, 0, 0, 0, 0, 0]
SEP_Z = [0, 0, 0, 0, 1, 0, 1, 0]


def pair(u, v):
    return sum(x & y for x, y in zip(u, v)) & 1


def torus_build(m=2, n=2):
    """The periodic m x n plaquette grid (edge order: horizontal row-major, then vertical)."""
    vid = lambda r, c: (r % m) * n + (c % n)
    h = [(vid(r, c), vid(r, c + 1)) for r in range(m) for c in range(n)]
    v = [(vid(r, c), vid(r + 1, c)) for r in range(m) for c in range(n)]
    d0 = [[int(x in e) for x in range(m * n)] for e in h + v]
    d1 = []
    for pr in range(m):
        for pc in range(n):
            row = [0] * (2 * m * n)
            for e in ((pr % m) * n + pc % n, m * n + (pr % m) * n + (pc + 1) % n,
                      ((pr + 1) % m) * n + pc % n, m * n + (pr % m) * n + pc % n):
                row[e] ^= 1
            d1.append(row)
    return d0, d1


# ---------------------------------------------------------------- operation checker
class State:
    def __init__(self, segment, residual, adequate=True):
        self.segment = segment
        self.residual = check_bits(residual, segment.residual_dim, "residual")
        self.adequate = adequate

    def diagnose(self):
        return self.segment.diagnose(self.residual)

    def same_carrier(self, other):
        return self.segment == other.segment

    def __eq__(self, other):
        return (self.segment == other.segment and self.residual == other.residual
                and self.adequate == other.adequate)


FIXED = ("ExactRepair", "ResidualProjection")
INERT = ("Integration", "Refusal", "Terminalize")
RESTRUCTURE = ("ContextExposure", "Lift", "Descent")


def verify_step(op, before, after, witness=None, refused=False):
    b, a = before.diagnose(), after.diagnose()
    if refused:
        if before != after:
            raise Coded("InertOpMutatedState", op)
        return b, a
    if op in FIXED and not before.same_carrier(after):
        raise Coded("FixedCarrierOpChangedCarrier", op)
    if op in INERT and before != after:
        raise Coded("InertOpMutatedState", op)
    if op in RESTRUCTURE and before.same_carrier(after):
        raise Coded("CarrierUnchangedUnderRestructure", op)
    if op == "ExactRepair":
        if b["class"] != EXACT or b["gamma"] != 0:
            raise Coded("ExactRepairFromNonExactClass")
        if a["class"] != EXACT or a["gamma"] != 0:
            raise Coded("ExactRepairLeftResidual", f"phi {a['phi']}, gamma {a['gamma']}")
        if any(after.residual):
            raise Coded("ExactRepairLeftDefect")
        if not before.adequate:
            raise Coded("BlindDetector")
    elif op == "ResidualProjection":
        if b["phi"] != a["phi"]:
            raise Coded("ResidualProjectionChangedMass", f"{b['phi']} -> {a['phi']}")
        if b["gamma"] != a["gamma"]:
            raise Coded("ResidualProjectionChangedClosure", f"{b['gamma']} -> {a['gamma']}")
        if not before.adequate:
            raise Coded("BlindDetector")
    elif op == "Integration":
        if witness is not None and not witness.get("receipt"):
            raise Coded("MissingReceipt")
    elif op == "Terminalize":
        if a["gamma"] != 0:
            raise Coded("TerminalizedOpenResidual", f"gamma {a['gamma']}")
        if not before.adequate:
            raise Coded("BlindDetector")
    elif op == "ContextExposure":
        if a["phi"] < b["phi"] or a["gamma"] < b["gamma"]:
            raise Coded("ContextExposureLoweredObstruction")
    elif op == "Lift":
        if witness is not None:
            if not witness.get("lift_licence"):
                raise Coded("UnlicensedLift")
            closed_non_exact = b["class"] == SURVIVOR
            if not (closed_non_exact or not before.adequate):
                raise Coded("LiftWithoutTrigger")
    elif op == "Descent":
        if witness is not None and not witness.get("loss_ledger"):
            raise Coded("MissingLossLedger")
    elif op != "Refusal":
        raise Coded("UnknownLetter", op)
    return b, a


class Trace:
    def __init__(self, state):
        self.state, self.control, self.letters = state, "Open", []

    def step(self, op, nxt=None, witness=None, refused=False):
        nxt = self.state if nxt is None else nxt
        if self.control == "Terminalized":
            raise Coded("TerminalAbsorbing", op)
        if self.control == "Refused" and op not in ("ContextExposure", "Lift", "Terminalize"):
            raise Coded("RefusalAbsorbing", op)
        verify_step(op, self.state, nxt, witness, refused)
        if op == "Terminalize":
            self.control = "Terminalized"
        elif op == "Refusal" or refused:
            self.control = "Refused"
        elif self.control == "Refused":
            self.control = "Open"
        self.letters.append(op)
        self.state = nxt
        return self


def op_segment():
    """previous = (1, 0)^T on F2^1 -> F2^2, next = (0 1): the source's small fixture."""
    return Segment(1, BinaryMap(1, [[1], [0]]), BinaryMap(2, [[0, 1]]))


def survivor_segment():
    return Segment(1, BinaryMap.zero(1, 1), BinaryMap.zero(1, 1))


def other_segment():
    return Segment(1, BinaryMap(2, [[1, 0], [0, 0]]), BinaryMap(2, [[0, 1]]))


# ---------------------------------------------------------------- cases
def _valid_cases():
    cases = []

    def tower(k, dims):
        def run():
            seg, pk = unit_packet(k)
            got = (seg.previous.domain_dim, seg.residual_dim, seg.next.codomain_dim)
            assert got == dims + (1,), got
            b, a = pk["before"], pk["after"]
            assert (b["phi"], b["gamma"], b["class"]) == (1, 1, OPEN), b
            assert (a["phi"], a["gamma"], a["class"]) == (0, 0, EXACT), a
            assert pk["repair_cost"] == b["phi"] == 1
            return f"dims {got}, phi = gamma = 1 before, Exact after, repair cost 1 = phi"
        return (f"tower:simplex_degree_{k}", run)

    for k, dims in ((1, (3, 3)), (2, (6, 4)), (3, (10, 5)), (4, (15, 6)), (62, (2016, 64))):
        cases.append(tower(k, dims))

    def exhaustive_matches_elimination():
        # On k = 1..4 every residual: phi == 0 iff in the image; gamma == 0 whenever phi == 0
        # (next o previous = 0 makes the closure check after an exact verdict redundant).
        n = 0
        for k in (1, 2, 3, 4):
            seg = simplex_boundary_segment(k)
            for r in range(1 << seg.residual_dim):
                d = seg.diagnose(r)
                assert (d["phi"] == 0) == in_image(seg.previous, r)
                assert d["phi"] != 0 or d["gamma"] == 0
                assert d["class"] != SURVIVOR      # the full simplex has no closed survivor
                if weight(r) == 1:
                    assert d["phi"] == 1
                n += 1
        return f"{n} residuals: phi = 0 iff in image, exact implies gamma = 0, no survivor"

    def large_branch_sound():
        # The weight-one branch agrees with exhaustive search where both apply (k = 4 and a
        # padded copy of its previous map with 6 zero columns, domain 21 > 20).
        seg = simplex_boundary_segment(4)
        padded = BinaryMap(21, [row + [0] * 6 for row in seg.previous.rows])
        for r in range(1 << seg.residual_dim):
            if in_image(seg.previous, r) or weight(r) <= 1:
                assert phi(padded, r) == phi(seg.previous, r)
        return "weight<=1 or image branch equals exhaustive phi on all 64 residuals"

    def source_classes():
        ex = Segment(1, BinaryMap(1, [[1]]), BinaryMap.zero(1, 1))
        sv = Segment(1, BinaryMap.zero(0, 1), BinaryMap.zero(1, 1))
        op = simplex_boundary_segment(1)
        got = (ex.diagnose([1])["class"], sv.diagnose([1])["class"], op.diagnose([1, 0, 0])["class"])
        assert got == (EXACT, SURVIVOR, OPEN), got
        return "Exact, StabilizedSurvivor, Open on the three source segments"

    cases += [("tower:exhaustive_vs_elimination", exhaustive_matches_elimination),
              ("tower:large_dimension_branch", large_branch_sound),
              ("tower:three_classes", source_classes)]

    def tri_all():
        out = []
        for d1, a, want in ((TRI_D1, [1, 0, 0], "LOCAL_CURVATURE"),
                            (TRI_D1, [1, 0, 1], "GAUGE_EXACT"),
                            (LOOP_D1, [1, 1, 1], "GLOBAL_H1_OBSTRUCTION"),
                            (BAD_D1, [0, 0, 0], "BOARD_INVALID")):
            v = classify(TRI_D0, d1, a)
            assert v["verdict"] == want, v
            verify_verdict(TRI_D0, d1, a, v)
            out.append(want)
        return ", ".join(out) + " (each witness replayed)"

    def gauge_invariance():
        base = classify(TRI_D0, TRI_D1, [1, 0, 0])["syndrome"]
        D0, _ = board(TRI_D0, TRI_D1)
        for lam in range(8):
            shifted = from_mask(to_mask([1, 0, 0]) ^ D0.apply_mask(lam), 3)
            assert classify(TRI_D0, TRI_D1, shifted)["syndrome"] == base
        return "syndrome unchanged under all 8 vertex gauges"

    def torus():
        d0, d1 = torus_build()
        assert (d0, d1) == (TORUS_D0, TORUS_D1), "torus literals differ from the builder"
        vx, vz = classify(d0, d1, LOGICAL_X), classify(d0, d1, LOGICAL_Z)
        assert vx["verdict"] == vz["verdict"] == "GLOBAL_H1_OBSTRUCTION"
        verify_verdict(d0, d1, LOGICAL_X, vx)
        verify_verdict(d0, d1, LOGICAL_Z, vz)
        for sep in (SEP_X, SEP_Z):    # the fixed class readout of the Lean module
            assert not any(weight(c & to_mask(sep)) & 1 for c in board(d0, d1)[0].cols)
        rx = (pair(LOGICAL_X, SEP_X), pair(LOGICAL_X, SEP_Z))
        rz = (pair(LOGICAL_Z, SEP_X), pair(LOGICAL_Z, SEP_Z))
        assert (rx, rz) == ((1, 0), (0, 1))
        D0, D1 = board(d0, d1)
        assert classify(d0, d1, [a ^ b for a, b in zip(LOGICAL_X, LOGICAL_Z)])["verdict"] \
            == "GLOBAL_H1_OBSTRUCTION"
        h1 = (D0.codomain_dim - rank(D1.row_masks)) - rank(D0.cols)
        assert h1 == 2
        assert classify(d0, d1, [1] + [0] * 7)["verdict"] == "LOCAL_CURVATURE"
        return f"X and Z share GLOBAL_H1_OBSTRUCTION; class readouts {rx} vs {rz}; dim H1 = {h1}"

    cases += [("trichotomy:triangle_loop_invalid", tri_all),
              ("trichotomy:syndrome_gauge_invariant", gauge_invariance),
              ("trichotomy:torus_terminal_vs_class", torus)]

    def honest_ops():
        s = lambda r: State(op_segment(), r)
        verify_step("ExactRepair", s([1, 0]), s([0, 0]))
        verify_step("Terminalize", s([0, 0]), s([0, 0]))
        sv = State(survivor_segment(), [1])
        assert sv.diagnose()["class"] == SURVIVOR
        verify_step("Terminalize", sv, sv)
        verify_step("Lift", sv, State(op_segment(), [0, 0]), {"lift_licence": True})
        verify_step("Refusal", s([0, 1]), s([0, 1]), refused=True)
        t = Trace(s([1, 0])).step("ExactRepair", s([0, 0])).step("Integration").step("Terminalize")
        assert t.letters == ["ExactRepair", "Integration", "Terminalize"]
        assert t.control == "Terminalized"
        return "honest repair, terminalize (exact and survivor), licensed lift, refusal, trace E I T"

    cases.append(("ops:honest_controls", honest_ops))
    return cases


def _refusal_cases():
    s = lambda r: State(op_segment(), r)

    def lying_repair():
        verify_step("ExactRepair", s([1, 0]), s([1, 0]))

    def repair_left_residual():
        verify_step("ExactRepair", s([1, 0]), s([0, 1]))

    def repair_from_open():
        verify_step("ExactRepair", s([0, 1]), s([0, 0]))

    def repair_from_survivor():
        sv = State(survivor_segment(), [1])
        verify_step("ExactRepair", sv, sv)

    def repair_changes_carrier():
        verify_step("ExactRepair", s([0, 1]), State(other_segment(), [0, 0]))

    def projection_repairs():
        verify_step("ResidualProjection", s([0, 1]), s([0, 0]))

    def integration_mutates():
        verify_step("Integration", s([0, 1]), s([0, 0]))

    def refusal_mutates():
        verify_step("Lift", s([0, 1]), s([0, 0]), refused=True)

    def terminalize_open():
        verify_step("Terminalize", s([0, 1]), s([0, 1]))

    def restructure_nothing():
        verify_step("Descent", s([0, 1]), s([0, 1]))

    def unlicensed_lift():
        verify_step("Lift", s([0, 1]), State(other_segment(), [0, 1]), {"lift_licence": False})

    def lift_without_trigger():
        verify_step("Lift", s([0, 1]), State(other_segment(), [0, 1]), {"lift_licence": True})

    def blind_terminalize():
        verify_step("Terminalize", State(op_segment(), [0, 0], False),
                    State(op_segment(), [0, 0], False))

    def terminal_absorbing():
        Trace(s([0, 0])).step("Terminalize").step("Integration")

    def trace_rejects_lie():
        t = Trace(s([1, 0]))
        try:
            t.step("ExactRepair", s([1, 0]))
        finally:
            assert t.letters == [] and t.state.residual == [1, 0]

    def detection_not_open():
        verify_packet(simplex_boundary_segment(2), [0] * 4, [0] * 4)

    def repair_not_minimal():
        # e0 + (1,0,1,1) = (0,0,1,1) = previous({2,3}) is exact, but the repair costs 3 > phi = 1
        verify_packet(simplex_boundary_segment(2), [1, 0, 0, 0], [1, 0, 1, 1])

    def repair_not_resolved():
        verify_packet(simplex_boundary_segment(2), [1, 0, 0, 0], [1, 1, 0, 0])

    def cochain_identity():
        Segment(1, BinaryMap(1, [[1]]), BinaryMap(1, [[1]]))

    def degree_zero():
        simplex_boundary_segment(0)

    def degree_too_large():
        simplex_boundary_segment(63)

    def exhaustive_too_large():
        phi(BinaryMap.zero(21, 2), 0b11)

    def forged_lambda():
        verify_verdict(TRI_D0, TRI_D1, [1, 0, 1], {"verdict": "GAUGE_EXACT", "lambda": [0, 1, 0]})

    def forged_separator_kernel():
        verify_verdict(TRI_D0, LOOP_D1, [1, 1, 1],
                       {"verdict": "GLOBAL_H1_OBSTRUCTION", "separator": [1, 1, 0]})

    def forged_separator_pairing():
        d0, d1 = torus_build()
        verify_verdict(d0, d1, LOGICAL_X, {"verdict": "GLOBAL_H1_OBSTRUCTION", "separator": SEP_Z})

    def curvature_hidden():
        verify_verdict(TRI_D0, TRI_D1, [1, 0, 0],
                       {"verdict": "GLOBAL_H1_OBSTRUCTION", "separator": [1, 1, 1]})

    def invalid_board_hidden():
        verify_verdict(TRI_D0, BAD_D1, [1, 0, 1], {"verdict": "GAUGE_EXACT", "lambda": [1, 0, 0]})

    def forged_syndrome():
        verify_verdict(TRI_D0, TRI_D1, [1, 0, 0], {"verdict": "LOCAL_CURVATURE", "syndrome": [0]})

    def forged_board_invalid():
        verify_verdict(TRI_D0, TRI_D1, [1, 0, 0], {"verdict": "BOARD_INVALID", "product": [[1]]})

    def context_exposure_lowers():
        verify_step("ContextExposure", s([0, 1]), State(other_segment(), [0, 0]))

    def descent_without_ledger():
        verify_step("Descent", s([0, 1]), State(other_segment(), [0, 1]), {"loss_ledger": False})

    def integration_without_receipt():
        verify_step("Integration", s([0, 1]), s([0, 1]), {"receipt": False})

    def projection_changes_closure():
        seg = Segment(1, BinaryMap.zero(1, 2), BinaryMap(2, [[0, 1]]))
        # (1,0): phi 1, gamma 0; (0,1): phi 1, gamma 1
        verify_step("ResidualProjection", State(seg, [1, 0]), State(seg, [0, 1]))

    def refusal_absorbing():
        Trace(s([0, 1])).step("Refusal").step("Integration")

    def blind_exact_repair():
        verify_step("ExactRepair", State(op_segment(), [1, 0], False),
                    State(op_segment(), [0, 0], False))

    def float_entry():
        classify([[1.0, 1, 0], [0, 1, 1], [1, 0, 1]], TRI_D1, [1, 0, 0])

    def bool_entry():
        classify(TRI_D0, TRI_D1, [True, 0, 0])

    def two_entry():
        BinaryMap(1, [[2]])

    E = lambda code, fn: (code, fn)
    return [
        ("refusal:lying_exact_repair", E("ExactRepairLeftDefect", lying_repair)),
        ("refusal:exact_repair_left_residual", E("ExactRepairLeftResidual", repair_left_residual)),
        ("refusal:repair_from_open_class", E("ExactRepairFromNonExactClass", repair_from_open)),
        ("refusal:repair_from_survivor", E("ExactRepairFromNonExactClass", repair_from_survivor)),
        ("refusal:repair_changes_carrier", E("FixedCarrierOpChangedCarrier", repair_changes_carrier)),
        ("refusal:projection_repairs", E("ResidualProjectionChangedMass", projection_repairs)),
        ("refusal:integration_mutates", E("InertOpMutatedState", integration_mutates)),
        ("refusal:refused_step_mutates", E("InertOpMutatedState", refusal_mutates)),
        ("refusal:terminalize_open_residual", E("TerminalizedOpenResidual", terminalize_open)),
        ("refusal:restructure_changes_nothing", E("CarrierUnchangedUnderRestructure", restructure_nothing)),
        ("refusal:unlicensed_lift", E("UnlicensedLift", unlicensed_lift)),
        ("refusal:lift_without_trigger", E("LiftWithoutTrigger", lift_without_trigger)),
        ("refusal:blind_detector_terminalize", E("BlindDetector", blind_terminalize)),
        ("refusal:terminal_absorbing", E("TerminalAbsorbing", terminal_absorbing)),
        ("refusal:trace_rejects_lie_state_kept", E("ExactRepairLeftDefect", trace_rejects_lie)),
        ("refusal:packet_detection_not_open", E("DetectionIsNotOpen", detection_not_open)),
        ("refusal:packet_repair_not_minimal", E("RepairIsNotMinimal", repair_not_minimal)),
        ("refusal:packet_repair_not_resolved", E("RepairIsNotResolved", repair_not_resolved)),
        ("refusal:cochain_identity_violation", E("CochainIdentityViolation", cochain_identity)),
        ("refusal:degree_zero", E("DegreeMustBePositive", degree_zero)),
        ("refusal:degree_above_62", E("SimplexDegreeTooLarge", degree_too_large)),
        ("refusal:exhaustive_search_too_large", E("ExhaustiveSearchTooLarge", exhaustive_too_large)),
        ("refusal:forged_gauge", E("ForgedGauge", forged_lambda)),
        ("refusal:forged_separator_not_in_kernel", E("ForgedSeparator", forged_separator_kernel)),
        ("refusal:forged_separator_pairs_zero", E("ForgedSeparator", forged_separator_pairing)),
        ("refusal:curvature_reported_as_h1", E("CurvatureNotReported", curvature_hidden)),
        ("refusal:invalid_board_reported_exact", E("BoardInvalidNotReported", invalid_board_hidden)),
        ("refusal:forged_syndrome", E("ForgedSyndrome", forged_syndrome)),
        ("refusal:board_invalid_on_valid_board", E("ForgedBoardInvalid", forged_board_invalid)),
        ("refusal:context_exposure_lowers_obstruction",
         E("ContextExposureLoweredObstruction", context_exposure_lowers)),
        ("refusal:descent_without_loss_ledger", E("MissingLossLedger", descent_without_ledger)),
        ("refusal:integration_without_receipt", E("MissingReceipt", integration_without_receipt)),
        ("refusal:projection_changes_closure",
         E("ResidualProjectionChangedClosure", projection_changes_closure)),
        ("refusal:refusal_absorbing", E("RefusalAbsorbing", refusal_absorbing)),
        ("refusal:blind_detector_exact_repair", E("BlindDetector", blind_exact_repair)),
        ("refusal:float_entry", E("EntryNotBinary", float_entry)),
        ("refusal:bool_entry", E("EntryNotBinary", bool_entry)),
        ("refusal:entry_two", E("EntryNotBinary", two_entry)),
    ]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, (code, fn) in _refusal_cases():
        try:
            fn()
            detail, ok = "NOT refused", False
        except Coded as exc:
            ok = exc.code == code
            detail = f"refused: {exc}" if ok else f"refused with {exc.code}, expected {code}"
        except Exception as exc:  # wrong failure type is not a refusal
            detail, ok = f"crashed instead of refusing: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "refuse", "code": code, "ok": ok, "detail": detail})
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    res = run_cases()
    good = all(r["ok"] for r in res)
    if args.json:
        print(json.dumps({"label": "FINITE_COMPUTATION", "ok": good, "cases": res}, indent=1))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) "
              f"FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())

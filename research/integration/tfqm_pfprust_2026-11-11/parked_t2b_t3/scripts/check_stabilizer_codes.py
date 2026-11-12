#!/usr/bin/env python3
"""Exact checks of stabilizer codes and F2 cochain codes: code distances with verified
certificates, weight enumerators and the quantum MacWilliams identity, stabilizer entropy
vectors, tetron cochain complexes with their Betti numbers and distances, and the retracted
tetron carrier. Every figure is FINITE_COMPUTATION over F2 and the integers.

Sources (read-only references, reconstructed from the stated claims; no legacy code is run
and no legacy data file is loaded):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_quantum_physics/src/stabilizer_code_distance.rs (distance by exhaustive
  search over an alphabet with a candidate budget, k from the F2 rank, the correction radius
  only over a product-closed alphabet, the uncorrectable pair, weight enumerators, the
  Krawtchouk recurrence, the Hamming and Singleton bounds);
  code/rust/core_quantum_physics/src/quantum_entropy_cone.rs (S(A) = rank(G|A) - |A|, the
  inequality families, GHZ4 and the six-qubit perfect tensor);
  code/rust/core_majorana/src/harmonic.rs (coset minimum over r + im d0 with a budget and an
  exact flag, per-class weights, code distance) and src/repair_limit.rs;
  code/rust/tests/core_majorana/majorana_parity_algebra.rs (the retracted tetron carrier).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/rust/src/majorana/tetron.rs and
  harmonic.rs (the disk, cylinder and torus layouts, the logical representatives, the
  structure and distance fixtures), code/python/src/majorana/tetron.py and
  majorana_mzm_ising.py (audit_legacy_carrier).

Legacy status, recorded and not hidden. TFQM tetron.py computes a distance only when the
complex has at most 16 channels and otherwise writes min(rows, cols) for a torus without
computing it; TFQM audit_legacy_carrier writes the legacy dim H^1 as the literal {T: 0}. Both
values are computed here. The per-class labels h1:01 and h1:10 of the source depend on the
order of its kernel basis; here classes are named by the column and row generators (the
column class has weight 3 and the row class weight 4 on the 3 x 4 torus, as in the source).

Distances. Stabilizer code: TASK, a nontrivial logical operator (commutes with every
generator, not in the stabilizer group, phases dropped); COMPARISON CLASS, Pauli strings over
the declared alphabet on n qubits; COST MEASURE, the number of non-identity sites. The search
returns a witness and the number of lighter candidates; `verify_distance` re-checks the
witness with letterwise commutation and an independent F2 rank, and re-enumerates every
lighter string in a different order. Cochain code: TASK, a closed 1-cochain outside im d0;
COMPARISON CLASS, 1-cochains of the declared complex over F2; COST MEASURE, Hamming weight.
The certificate per nonzero class is a representative r + d0 a of weight w and w pairwise
edge-disjoint cycles z (d0^T z = 0) with <z, r> = 1: every element of the class meets every
z, so its weight is at least w. `verify_class_certificate` re-checks all of it from d0 and d1
alone. The Gray-code coset search is cross-checked against it and, on small complexes,
against enumeration of every 0-cochain; a capped search reports an upper bound, never a
minimum.

Lean side: lean4/WitnessedDifference/StabilizerCodeDecoding.lean carries the syndrome
recovery criterion, unique decoding within capacity (for classes), the [[5,1,3]] census and
the 2 x 2 cylinder; this script carries the larger censuses and replays the [[5,1,3]] numbers
and the 2 x 2 cylinder for comparison.

Not checked: noise models, thresholds, any statement about continuum surfaces or physical
devices; codes beyond the declared fixtures; entropies of states that are not stabilizer
states.

Usage: python3 scripts/check_stabilizer_codes.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused with the expected code.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_F2 = _load("check_f2_degree_tower", "scripts/check_f2_degree_tower.py")
_DH = _load("check_dossier_homology", "scripts/check_dossier_homology.py")

Refusal = _F2.Refusal          # the shared refusal type of the exact checks
Coded = _F2.Coded              # a refusal with a stable code
span_basis = _F2.span_basis    # F2 echelon basis of bit masks
reduce_mask = _F2.reduce
rank_masks = _F2.rank
popcount = _F2.weight
rank_mod2 = _DH.rank_mod2      # independent list-based F2 rank, used by the verifiers

DEFAULT_BUDGET = 1 << 20


class CheckFailure(Exception):
    """A valid control produced a wrong value (never a verdict about the input)."""


def require(cond, msg):
    if not cond:
        raise CheckFailure(msg)


# ---------------------------------------------------------------- Pauli strings mod phase
LETTERS = {"I": (0, 0), "X": (1, 0), "Y": (1, 1), "Z": (0, 1)}
NAMES = {v: k for k, v in LETTERS.items()}


def parse(word):
    if not isinstance(word, str):
        raise Coded("UnknownSymbol", repr(word))
    x = z = 0
    for i, c in enumerate(word):
        if c not in LETTERS:
            raise Coded("UnknownSymbol", f"{c!r} at {i}")
        a, b = LETTERS[c]
        x |= a << i
        z |= b << i
    return (x, z)


def show(p, n):
    return "".join(NAMES[((p[0] >> i) & 1, (p[1] >> i) & 1)] for i in range(n))


def pmul(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def symp(a, b):
    return (popcount(a[0] & b[1]) + popcount(a[1] & b[0])) & 1


def pweight(p):
    return popcount(p[0] | p[1])


def vec(p, n):
    return p[0] | (p[1] << n)


class StabilizerCode:
    """Validated pairwise commuting generators; dependent generators allowed."""

    def __init__(self, words, n=None):
        if not isinstance(words, (list, tuple)):
            raise Coded("NoGenerators", "generators must be a list")
        if not words and n is None:
            raise Coded("NoGenerators")
        if n is None:
            n = len(words[0]) if isinstance(words[0], str) else 0
        if n == 0:
            raise Coded("ZeroQubits")
        for i, w in enumerate(words):
            if not isinstance(w, str) or len(w) != n:
                raise Coded("RaggedGenerator", f"generator {i}")
        self.gens = [parse(w) for w in words]
        for i, j in combinations(range(len(self.gens)), 2):
            if symp(self.gens[i], self.gens[j]):
                raise Coded("AnticommutingGenerators", f"{i}, {j}")
        self.n, self.words = n, list(words)
        self.basis = span_basis([vec(g, n) for g in self.gens])
        self.rank = len(self.basis)
        self.k = n - self.rank

    def syndrome(self, p):
        return tuple(symp(g, p) for g in self.gens)

    def in_stabilizer(self, p):
        return reduce_mask(vec(p, self.n), self.basis) == 0

    def is_logical(self, p):
        return not any(self.syndrome(p)) and not self.in_stabilizer(p)


def check_alphabet(alphabet):
    if (not alphabet or "I" in alphabet or len(set(alphabet)) != len(alphabet)
            or any(a not in "XYZ" for a in alphabet)):
        raise Coded("BadAlphabet", repr(alphabet))


def strings_of_weight(n, w, alphabet):
    """Supports in lexicographic order, letters in alphabet order, last position fastest."""
    for support in combinations(range(n), w):
        for letters in product(alphabet, repeat=w):
            s = ["I"] * n
            for q, a in zip(support, letters):
                s[q] = a
            yield "".join(s)


def distance(code, alphabet="XYZ", budget=DEFAULT_BUDGET):
    check_alphabet(alphabet)
    if code.k == 0:
        raise Coded("NoLogicalQubits", f"n = {code.n}, rank = {code.rank}")
    checked = 0
    for w in range(1, code.n + 1):
        lighter = checked
        for s in strings_of_weight(code.n, w, alphabet):
            if checked == budget:
                raise Coded("CandidateBudgetExceeded", f"weight {w}, {checked} candidates")
            checked += 1
            if code.is_logical(parse(s)):
                return {"distance": w, "witness": s, "alphabet": alphabet,
                        "candidates": checked, "lighter": lighter}
    raise Coded("SearchExhausted", f"{checked} candidates")


def _letter_commutes(a, b):
    return a == "I" or b == "I" or a == b


def verify_distance(words, cert):
    """Independent re-check: letterwise commutation, list-based F2 rank for membership,
    and every lighter string over the alphabet re-enumerated through itertools.product."""
    n = len(words[0])
    alphabet, d, wit = cert["alphabet"], cert["distance"], cert["witness"]
    rows = [[LETTERS[c][0] for c in w] + [LETTERS[c][1] for c in w] for w in words]
    r = rank_mod2(rows)

    def logical(s):
        if any(sum(not _letter_commutes(a, b) for a, b in zip(g, s)) % 2 for g in words):
            return False
        row = [LETTERS[c][0] for c in s] + [LETTERS[c][1] for c in s]
        return rank_mod2(rows + [row]) > r

    if len(wit) != n or sum(c != "I" for c in wit) != d or any(
            c != "I" and c not in alphabet for c in wit):
        raise Coded("ForgedWitnessShape", wit)
    if not logical(wit):
        raise Coded("ForgedWitnessNotLogical", wit)
    lighter = 0
    for s in product("I" + alphabet, repeat=n):
        w = sum(c != "I" for c in s)
        if 0 < w < d:
            lighter += 1
            if logical(s):
                raise Coded("ForgedDistanceTooHigh", "".join(s))
    if lighter != cert["lighter"]:
        raise Coded("ForgedCandidateCount", f"{lighter} != {cert['lighter']}")
    return True


def correction_radius(cert):
    if len(cert["alphabet"]) == 2:
        raise Coded("AlphabetNotClosed", cert["alphabet"])
    return (cert["distance"] - 1) // 2


def uncorrectable_pair(cert):
    wit = cert["witness"]
    support = [q for q, c in enumerate(wit) if c != "I"]
    half = (len(support) + 1) // 2
    first = "".join(c if q in support[:half] else "I" for q, c in enumerate(wit))
    second = "".join(c if q in support[half:] else "I" for q, c in enumerate(wit))
    return first, second


# ---------------------------------------------------------------- weight enumerators
def nullspace_symplectic(code):
    """Basis of the commutant {p : symp(p, g) = 0 for all g} as masks of length 2n."""
    n = code.n
    rows = [vec((g[1], g[0]), n) for g in code.gens]  # swap x and z: symp = dot with swap
    basis = span_basis(rows)
    pivots = set(basis)
    free = [c for c in range(2 * n) if c not in pivots]
    out = []
    for f in free:
        v = 1 << f
        for p, row in basis.items():
            if (row >> f) & 1:
                v |= 1 << p
        out.append(v)
    return out


def enumerate_weights(basis, n):
    counts = [0] * (n + 1)
    size = len(basis)
    if size > 20:
        raise Coded("StorageBudget", f"2^{size} elements")
    v = 0
    for step in range(1 << size):
        if step:
            v ^= basis[(step & -step).bit_length() - 1]
        counts[popcount((v & ((1 << n) - 1)) | (v >> n))] += 1
    return counts


def weight_enumerators(code):
    a = enumerate_weights(list(span_basis([vec(g, code.n) for g in code.gens]).values()),
                          code.n)
    b = enumerate_weights(nullspace_symplectic(code), code.n)
    return a, b


def macwilliams_recurrence(n, rank, a):
    """B_w = 2^-rank sum_i A_i K_w(i; n), K by the q = 4 Krawtchouk recurrence."""
    if len(a) != n + 1:
        raise Coded("EnumeratorShape", f"{len(a)} != {n + 1}")
    total = [0] * (n + 1)
    for i, ai in enumerate(a):
        if not ai:
            continue
        prev, cur = 0, 1
        for w in range(n + 1):
            total[w] += ai * cur
            if w < n:
                num = (3 * n - 4 * i - 2 * w) * cur - 3 * (n - w + 1) * prev
                if num % (w + 1):
                    raise Coded("NonIntegralKrawtchouk")
                prev, cur = cur, num // (w + 1)
    size = 1 << rank
    out = []
    for t in total:
        if t % size:
            raise Coded("NonIntegralMacWilliams", f"{t} / {size}")
        if t < 0:
            raise Coded("NegativeEnumerator")
        out.append(t // size)
    return out


def krawtchouk_direct(n, i, w):
    return sum((-1) ** j * 3 ** (w - j) * comb(i, j) * comb(n - i, w - j) for j in range(w + 1))


def verify_macwilliams(n, rank, a, b):
    """Independent re-check by the closed Krawtchouk sum."""
    for w in range(n + 1):
        if sum(ai * krawtchouk_direct(n, i, w) for i, ai in enumerate(a)) != (b[w] << rank):
            raise Coded("MacWilliamsMismatch", f"w = {w}")
    return True


def hamming_bound(n, rank, d):
    t = (d - 1) // 2
    return sum(comb(n, j) * 3 ** j for j in range(t + 1)) <= (1 << rank)


def singleton_bound(rank, d):
    return rank >= 2 * (d - 1)


# ---------------------------------------------------------------- entropy vectors
def entropy(code, region):
    if code.k != 0:
        raise Coded("NotPureState", f"k = {code.k}")
    if len(set(region)) != len(region) or any(q not in range(code.n) for q in region):
        raise Coded("Region", repr(region))
    masks = []
    for g in code.gens:
        m = 0
        for j, q in enumerate(region):
            m |= ((g[0] >> q) & 1) << j
            m |= ((g[1] >> q) & 1) << (j + len(region))
        masks.append(m)
    return rank_masks(masks) - len(region)


def entropy_vector(code, regions):
    parties = len(regions)
    if not 1 <= parties <= 8:
        raise Coded("Shape", f"{parties} parties")
    seen = set()
    for r in regions:
        for q in r:
            if q in seen or q not in range(code.n):
                raise Coded("Regions", repr(regions))
            seen.add(q)
    return [entropy(code, [q for i, r in enumerate(regions) if m >> i & 1 for q in r])
            for m in range(1 << parties)]


def verify_entropy_vector(words, regions, h):
    """Independent: S(A) = |A| - log2 |G_A| by enumerating the whole group."""
    n = len(words[0])
    gens = [parse(w) for w in words]
    group = {(0, 0)}
    for g in gens:
        group |= {pmul(s, g) for s in group}
    if len(group) != 1 << n:
        raise Coded("NotPureState", f"|G| = {len(group)}")
    for m in range(1 << len(regions)):
        area = [q for i, r in enumerate(regions) if m >> i & 1 for q in r]
        outside = sum(1 << q for q in range(n) if q not in area)
        local = sum(1 for s in group if not (s[0] | s[1]) & outside)
        log = local.bit_length() - 1
        if 1 << log != local or len(area) - log != h[m]:
            raise Coded("EntropyMismatch", f"region {area}")
    return True


def inequalities(parties, monogamy):
    full = 1 << parties
    out = set()

    def add(law, terms):
        c = [0] * full
        for m, v in terms:
            c[m] += v
        c[0] = 0
        out.add((law, tuple(c)))
    for a in range(1, full):
        add("Nonnegativity", [(a, 1)])
        for b in range(1, full):
            if a & b:
                continue
            add("Subadditivity", [(a, 1), (b, 1), (a | b, -1)])
            add("ArakiLieb", [(a | b, 1), (a, -1), (b, 1)])
            for c in range(1, full):
                if a & c or b & c:
                    continue
                add("StrongSubadditivity", [(a | b, 1), (b | c, 1), (b, -1), (a | b | c, -1)])
                add("WeakMonotonicity", [(a | b, 1), (a | c, 1), (b, -1), (c, -1)])
                if monogamy:
                    add("Monogamy", [(a | b, 1), (a | c, 1), (b | c, 1), (a, -1), (b, -1),
                                     (c, -1), (a | b | c, -1)])
    return sorted(out)


def violations(parties, h, monogamy):
    return [(law, c, sum(x * y for x, y in zip(c, h)))
            for law, c in inequalities(parties, monogamy)
            if sum(x * y for x, y in zip(c, h)) < 0]


def tripartite(h, a, b, c):
    if a & b or a & c or b & c or 0 in (a, b, c):
        raise Coded("Regions", "overlapping or empty parties")
    return h[a] + h[b] + h[c] + h[a | b | c] - h[a | b] - h[a | c] - h[b | c]


# ---------------------------------------------------------------- tetron cochain complexes
TOPOLOGIES = {"disk": (False, False), "cylinder": (False, True), "torus": (True, True)}


class Complex:
    """d0: channels x modes, d1: islands x channels, rows as bit masks."""

    def __init__(self, nv, d0_rows, d1_rows, name="complex"):
        self.nv, self.ne, self.nf = nv, len(d0_rows), len(d1_rows)
        self.d0, self.d1, self.name = list(d0_rows), list(d1_rows), name
        self.d0_cols = [sum(1 << e for e, r in enumerate(self.d0) if r >> v & 1)
                        for v in range(nv)]
        for v in range(nv):
            if any(popcount(f & self.d0_cols[v]) & 1 for f in self.d1):
                raise Coded("CochainIdentityViolation", f"{name}: mode {v}")
        self.rank_d0 = rank_masks(self.d0_cols)
        self.rank_d1 = rank_masks(self.d1)
        self.dim_h1 = self.ne - self.rank_d1 - self.rank_d0

    def apply_d1(self, c):
        return tuple(popcount(f & c) & 1 for f in self.d1)

    def apply_d0(self, a):
        out = 0
        for v in range(self.nv):
            if a >> v & 1:
                out ^= self.d0_cols[v]
        return out


def tetron(rows, cols, topology):
    if topology not in TOPOLOGIES:
        raise Coded("UnknownTopology", repr(topology))
    if type(rows) is not int or type(cols) is not int or rows < 1 or cols < 1:
        raise Coded("Extent", "rows and cols must be >= 1")
    wr, wc = TOPOLOGIES[topology]
    if wc and cols < 2:
        raise Coded("Extent", f"{topology} is periodic in columns; cols must be >= 2")
    if wr and rows < 2:
        raise Coded("Extent", f"{topology} is periodic in rows; rows must be >= 2")
    vr, vc = (rows if wr else rows + 1), (cols if wc else cols + 1)
    nv, d0 = vr * vc, []

    def channel(u, v):
        d0.append((1 << u) ^ (1 << v))
        return len(d0) - 1
    horiz = [[channel(i * vc + j, i * vc + (j + 1) % vc) for j in range(vc if wc else vc - 1)]
             for i in range(vr)]
    vert = [[channel(i * vc + j, ((i + 1) % vr) * vc + j) for j in range(vc)]
            for i in range(vr if wr else vr - 1)]
    d1 = []
    for i in range(rows):
        for j in range(cols):
            jn = (j + 1) % vc if wc else j + 1
            i_n = (i + 1) % vr if wr else i + 1
            d1.append((1 << horiz[i][j]) ^ (1 << vert[i][jn]) ^ (1 << horiz[i_n][j])
                      ^ (1 << vert[i][j]))
    cx = Complex(nv, d0, d1, f"{topology} {rows}x{cols}")
    cx.horiz, cx.vert, cx.topology, cx.rows, cx.cols = horiz, vert, topology, rows, cols
    cx.euler = nv - len(d0) + len(d1)
    return cx


def column_generator(cx):
    return sum(1 << row[0] for row in cx.horiz)


def row_generator(cx):
    return sum(1 << e for e in cx.vert[0])


def ring_cycles(cx):
    """Edge-disjoint cycles of the mode graph: each periodic row of horizontal channels and
    each periodic column of vertical channels."""
    rings = []
    if TOPOLOGIES[cx.topology][1]:
        rings += [sum(1 << e for e in row) for row in cx.horiz]
    if TOPOLOGIES[cx.topology][0]:
        rings += [sum(1 << cx.vert[i][j] for i in range(len(cx.vert)))
                  for j in range(len(cx.vert[0]))]
    return rings


def coset_minimum(cx, r, budget=1 << 22):
    """Least weight over r + im d0 by a Gray-code walk over a basis of im d0."""
    basis_pairs, span = [], {}
    for v, col in enumerate(cx.d0_cols):
        a = 1 << v
        for p in sorted(span, reverse=True):
            if col >> p & 1:
                col ^= span[p][0]
                a ^= span[p][1]
        if col:
            span[col.bit_length() - 1] = (col, a)
            basis_pairs.append((col, a))
    size = 1 << len(basis_pairs)
    best = (popcount(r), r, 0)
    cur, alpha, searched = r, 0, 1
    for step in range(1, size):
        if searched >= budget:
            return {"weight": best[0], "representative": best[1], "alpha": best[2],
                    "exact": False, "searched": searched}
        col, a = basis_pairs[(step & -step).bit_length() - 1]
        cur ^= col
        alpha ^= a
        searched += 1
        w = popcount(cur)
        if w < best[0] or (w == best[0] and cur < best[1]):
            best = (w, cur, alpha)
    return {"weight": best[0], "representative": best[1], "alpha": best[2], "exact": True,
            "searched": searched}


def brute_coset_minimum(cx, r):
    """Oracle: enumerate every 0-cochain, not a basis of the image."""
    if cx.nv > 20:
        raise Coded("ExhaustiveSearchTooLarge", f"{cx.nv} modes")
    return min(popcount(r ^ cx.apply_d0(a)) for a in range(1 << cx.nv))


def class_certificate(cx, r):
    m = coset_minimum(cx, r)
    rings = [z for z in ring_cycles(cx) if popcount(z & r) & 1]
    return {"representative": r, "alpha": m["alpha"], "witness": m["representative"],
            "weight": m["weight"], "cycles": rings, "exact": m["exact"]}


def verify_class_certificate(cx, cert):
    """From d0 and d1 alone: r closed, witness = r + d0 alpha, each z a cycle with odd
    pairing against r, cycles pairwise disjoint, weight of witness = number of cycles."""
    r, w = cert["representative"], cert["witness"]
    if any(popcount(f & r) & 1 for f in cx.d1):
        raise Coded("RepresentativeNotClosed")
    image = 0
    for v in range(cx.nv):
        if cert["alpha"] >> v & 1:
            for e, row in enumerate(cx.d0):
                if row >> v & 1:
                    image ^= 1 << e
    if r ^ image != w:
        raise Coded("WitnessNotInClass")
    used = 0
    for z in cert["cycles"]:
        for v in range(cx.nv):
            if sum(1 for e, row in enumerate(cx.d0) if z >> e & 1 and row >> v & 1) % 2:
                raise Coded("NotACycle", f"mode {v}")
        if popcount(z & r) % 2 != 1:
            raise Coded("CycleDoesNotDetectClass")
        if z & used:
            raise Coded("CyclesNotDisjoint")
        used |= z
    if bin(w).count("1") != len(cert["cycles"]) or not cert["cycles"]:
        raise Coded("BoundsDoNotMeet", f"{bin(w).count('1')} vs {len(cert['cycles'])}")
    return len(cert["cycles"])


def classes(cx):
    """Nonzero classes of H^1 named by the column and row generators."""
    gens = {"column": column_generator(cx), "row": row_generator(cx)}
    if cx.dim_h1 == 0:
        return {}
    if cx.dim_h1 == 1:
        return {"column": gens["column"]}
    if cx.dim_h1 == 2:
        return {"column": gens["column"], "row": gens["row"],
                "column+row": gens["column"] ^ gens["row"]}
    raise Coded("UnsupportedBetti", str(cx.dim_h1))


def verify_class_basis(cx, named):
    """The named generators are independent in H^1 and span it: dim H^1 from the
    list-based rank, and the pairing matrix against ring cycles is nonsingular."""
    ne = cx.ne
    rows0 = [[(cx.d0[e] >> v) & 1 for v in range(cx.nv)] for e in range(ne)]
    cols0 = [list(c) for c in zip(*rows0)]
    rows1 = [[(f >> e) & 1 for e in range(ne)] for f in cx.d1]
    dim = ne - rank_mod2(rows1) - rank_mod2(cols0)
    gens = [g for k, g in named.items() if "+" not in k]
    if dim != len(gens):
        raise Coded("ClassBasisIncomplete", f"dim {dim}, {len(gens)} generators")
    rings = ring_cycles(cx)
    pairing = [[popcount(z & g) & 1 for z in rings] for g in gens]
    if gens and rank_mod2(pairing) != len(gens):
        raise Coded("ClassBasisDependent")
    return dim


def code_distance(cx):
    named = classes(cx)
    if not named:
        return None, {}
    verify_class_basis(cx, named)
    certs = {k: class_certificate(cx, r) for k, r in named.items()}
    for k, c in certs.items():
        if not c["exact"]:
            raise Coded("InexactSearch", k)
        if verify_class_certificate(cx, c) != c["weight"]:
            raise CheckFailure(f"certificate weight differs for {k}")
    return min(c["weight"] for c in certs.values()), certs


def legacy_tetron_carrier(t):
    if type(t) is not int or t < 1:
        raise Coded("Extent", "at least one tetron")
    modes, bonds, top, fwd, back = 6 * t, [], [], [], []
    for k in range(t):
        o = 6 * k
        top.append(len(bonds))
        bonds += [(o, o + 1), (o + 2, o + 3), (o + 1, o + 4), (o + 3, o + 5)]
        if k + 1 < t:
            nxt = o + 6
            fwd.append(len(bonds))
            bonds.append((o + 1, nxt))
            back.append(len(bonds))
            bonds.append((nxt + 1, o))
    d0 = [(1 << u) ^ (1 << v) for u, v in bonds]
    d1 = [(1 << top[k]) ^ (1 << fwd[k]) ^ (1 << top[k + 1]) ^ (1 << back[k])
          for k in range(t - 1)]
    return Complex(modes, d0, d1, f"legacy T={t}")


# ---------------------------------------------------------------- fixtures
SHOR = ["ZZIIIIIII", "IZZIIIIII", "IIIZZIIII", "IIIIZZIII", "IIIIIIZZI", "IIIIIIIZZ",
        "XXXXXXIII", "IIIXXXXXX"]
STEANE = ["IIIXXXX", "IXXIIXX", "XIXIXIX", "IIIZZZZ", "IZZIIZZ", "ZIZIZIZ"]
FIVE = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
CODES = {"shor": (SHOR, 9, 1, 3), "422": (["XXXX", "ZZZZ"], 4, 2, 2),
         "steane": (STEANE, 7, 1, 3), "five": (FIVE, 5, 1, 3), "bitflip": (["ZZI", "IZZ"], 3, 1, 1),
         "dependent": (["XXXX", "ZZZZ", "YYYY"], 4, 2, 2)}
GHZ4 = ["XXXX", "ZZII", "IZZI", "IIZZ"]
PERFECT6 = ["XZZXII", "IXZZXI", "XIXZZI", "ZXIXZI", "XXXXXX", "ZZZZZZ"]
LEAN_CYL_D0 = [[1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0],
               [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0],
               [0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]]
LEAN_CYL_D1 = [[1, 0, 1, 0, 0, 0, 1, 1, 0, 0], [0, 1, 0, 1, 0, 0, 1, 1, 0, 0],
               [0, 0, 1, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1, 0, 0, 1, 1]]


def _mask(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


# ---------------------------------------------------------------- valid cases
def case_code_census():
    out = {}
    for name, (words, n, k, d) in CODES.items():
        c = StabilizerCode(words)
        cert = distance(c)
        require((c.n, c.k, cert["distance"]) == (n, k, d), f"{name}: {(c.n, c.k, cert)}")
        verify_distance(words, cert)
        out[name] = f"[[{n},{k},{d}]] witness {cert['witness']}"
    return out


def case_shor_stabilizers_excluded():
    c = StabilizerCode(SHOR)
    require(c.in_stabilizer(parse("XXXXXXIII")) and not c.is_logical(parse("XXXXXXIII")),
            "stabilizer counted as logical")
    require(c.is_logical(parse("ZIIZIIZII")), "Shor logical Z")
    # degenerate within capacity: Z1 and Z2 share a syndrome and differ by a stabilizer
    require(c.syndrome(parse("ZIIIIIIII")) == c.syndrome(parse("IZIIIIIII")) and
            c.in_stabilizer(parse("ZZIIIIIII")), "Shor degeneracy")
    return "XXXXXXIII is a stabilizer; ZIIZIIZII logical; Z1, Z2 one class"


def case_radius_needs_closed_alphabet():
    c = StabilizerCode(["ZZI", "IZZ"])
    two = distance(c, "XY")
    require(two["distance"] == 3, str(two))
    verify_distance(["ZZI", "IZZ"], two)
    x, y = parse("XII"), parse("YII")
    require(c.syndrome(x) == c.syndrome(y) and c.is_logical(pmul(x, y)), "XII, YII")
    one = distance(c, "X")
    require(correction_radius(one) == 1 and correction_radius(distance(c)) == 0, "radius")
    return "over {X, Y}: d = 3 but XII, YII share a syndrome with logical product ZII"


def case_uncorrectable_pair():
    out = {}
    for name in ("five", "steane", "shor"):
        words = CODES[name][0]
        c = StabilizerCode(words)
        cert = distance(c)
        e, f = uncorrectable_pair(cert)
        require(c.syndrome(parse(e)) == c.syndrome(parse(f)), name)
        require(pmul(parse(e), parse(f)) == parse(cert["witness"]), name)
        require(pweight(parse(e)) + pweight(parse(f)) == cert["distance"], name)
        out[name] = (e, f)
    return out


def case_weight_enumerators_macwilliams():
    out = {}
    expect = {"five": ([1, 0, 0, 0, 15, 0], [1, 0, 0, 30, 15, 18])}
    for name in ("five", "steane", "shor", "422"):
        words, n, _k, d = CODES[name]
        c = StabilizerCode(words)
        a, b = weight_enumerators(c)
        if name in expect:
            require((a, b) == expect[name], f"{name}: {a}, {b}")
        require(sum(a) == 1 << c.rank and sum(b) == 1 << (2 * n - c.rank), name)
        require(macwilliams_recurrence(n, c.rank, a) == b, name)
        verify_macwilliams(n, c.rank, a, b)
        # the distance from the enumerators: least w with B_w > A_w
        require(min(w for w in range(1, n + 1) if b[w] > a[w]) == d, name)
        out[name] = (a, b)
    c = StabilizerCode(FIVE)
    require(hamming_bound(5, c.rank, 3) and singleton_bound(c.rank, 3), "bounds")
    require(not hamming_bound(5, c.rank, 5), "Hamming bound for d = 5 must fail")
    return out


def case_macwilliams_full_pauli_counts():
    n = 64
    ident = [1] + [0] * n
    b = macwilliams_recurrence(n, 0, ident)
    require(b == [comb(n, w) * 3 ** w for w in range(n + 1)], "C(n,w) 3^w")
    require(sum(b) == 1 << (2 * n), "4^n")
    verify_macwilliams(n, 0, ident, b)
    return "n = 64: B_w = C(64, w) 3^w, total 4^64"


def case_entropy_vectors():
    ghz = StabilizerCode(GHZ4)
    regions = [[q] for q in range(4)]
    h = entropy_vector(ghz, regions)
    verify_entropy_vector(GHZ4, regions, h)
    require(all(h[m] == h[15 ^ m] for m in range(16)), "purification symmetry")
    require(tripartite(h, 1, 2, 4) == 1, "GHZ4 I3")
    require(not violations(4, h, False), "GHZ4 quantum inequalities")
    v = violations(4, h, True)
    require(v and all(law == "Monogamy" and val == -1 for law, _c, val in v), str(v[:2]))
    pt = StabilizerCode(PERFECT6)
    regions6 = [[q] for q in range(6)]
    h6 = entropy_vector(pt, regions6)
    verify_entropy_vector(PERFECT6, regions6, h6)
    require(all(h6[m] == min(bin(m).count("1"), 6 - bin(m).count("1")) for m in range(64)),
            "perfect tensor")
    require(tripartite(h6, 1, 2, 4) == 0 and not violations(6, h6, False), "perfect tensor I3")
    bell = entropy_vector(StabilizerCode(["XX", "ZZ"]), [[0], [1]])
    require(bell == [0, 1, 1, 0], str(bell))
    require(entropy_vector(StabilizerCode(["ZI", "IZ"]), [[0], [1]]) == [0, 0, 0, 0], "product")
    return {"ghz4_I3": 1, "monogamy_violations": len(v), "perfect6_I3": 0, "bell": bell}


def case_tetron_betti():
    out = {}
    for topo, expect in (("disk", 0), ("cylinder", 1), ("torus", 2)):
        for rc in ((2, 2), (2, 3), (3, 3), (3, 4), (4, 4)):
            cx = tetron(*rc, topo)
            require(cx.dim_h1 == expect, f"{topo} {rc}: {cx.dim_h1}")
            require(cx.dim_h1 == (2 if topo == "torus" else 1) - cx.euler, f"Euler {topo} {rc}")
            for g in (column_generator(cx), row_generator(cx)):
                require(not any(cx.apply_d1(g)), f"generator not closed {topo} {rc}")
            require(cx.nf == rc[0] * rc[1], "islands")
    for topo, cells in (("disk", (12, 17, 6)), ("cylinder", (9, 15, 6)), ("torus", (6, 12, 6))):
        cx = tetron(2, 3, topo)
        require((cx.nv, cx.ne, cx.nf) == cells, f"cells {topo}")
    big = tetron(8, 8, "torus")
    require((big.nv, big.ne, big.nf, big.rank_d0, big.rank_d1, big.dim_h1) ==
            (64, 128, 64, 63, 63, 2), "8x8 torus")
    for topo, r, c, *vals in (("disk", 3, 3, 16, 24, 9, 15, 9, 0),
                              ("cylinder", 3, 3, 12, 21, 9, 11, 9, 1),
                              ("torus", 2, 2, 4, 8, 4, 3, 3, 2),
                              ("torus", 3, 3, 9, 18, 9, 8, 8, 2),
                              ("torus", 3, 4, 12, 24, 12, 11, 11, 2),
                              ("torus", 4, 4, 16, 32, 16, 15, 15, 2),
                              ("torus", 4, 5, 20, 40, 20, 19, 19, 2)):
        cx = tetron(r, c, topo)
        require([cx.nv, cx.ne, cx.nf, cx.rank_d0, cx.rank_d1, cx.dim_h1] == vals, f"{topo} {r}x{c}")
    t34 = tetron(3, 4, "torus")
    require((popcount(column_generator(t34)), popcount(row_generator(t34))) == (3, 4), "3x4")
    out["torus_8x8"] = (64, 128, 64, 63, 63, 2)
    return out


def case_tetron_distances():
    out = {}
    for r, c in ((2, 3), (3, 3), (3, 4), (4, 3), (4, 4)):
        d, _ = code_distance(tetron(r, c, "torus"))
        require(d == min(r, c), f"torus {r}x{c}: {d}")
        out[f"torus {r}x{c}"] = d
    for r, c in ((2, 3), (3, 3), (2, 4), (3, 4)):
        d, _ = code_distance(tetron(r, c, "cylinder"))
        require(d == r + 1, f"cylinder {r}x{c}: {d}")
        out[f"cylinder {r}x{c}"] = d
    require(code_distance(tetron(3, 3, "disk")) == (None, {}), "disk has no class")
    _, certs = code_distance(tetron(3, 4, "torus"))
    weights = {k: v["weight"] for k, v in certs.items()}
    require(weights == {"column": 3, "row": 4, "column+row": 7}, str(weights))
    out["torus 3x4 classes"] = weights
    return out


def case_coset_search_matches_brute_force():
    state, n_checked = 0x20260805, 0
    for topo in ("disk", "cylinder", "torus"):
        cx = tetron(2, 2, topo)
        for _ in range(8):
            bits = 0
            for e in range(cx.ne):
                state = (state * 6364136223846793005 + 1) % (1 << 64)
                bits |= ((state >> 33) & 1) << e
            m = coset_minimum(cx, bits)
            require(m["exact"] and m["weight"] == brute_coset_minimum(cx, bits), topo)
            require(cx.apply_d0(m["alpha"]) ^ bits == m["representative"], "alpha")
            n_checked += 1
    cx = tetron(2, 3, "torus")
    for k, r in classes(cx).items():
        require(coset_minimum(cx, r)["weight"] == brute_coset_minimum(cx, r), k)
    return f"{n_checked} residuals and the 2x3 torus classes agree with full enumeration"


def case_budget_cap_is_upper_bound():
    cx = tetron(3, 3, "torus")
    r = column_generator(cx)
    full, capped = coset_minimum(cx, r), coset_minimum(cx, r, budget=8)
    require(full["exact"] and not capped["exact"] and capped["searched"] <= 8, "flags")
    require(capped["weight"] >= full["weight"], "capped below exact")
    try:
        code_distance_with_budget(cx, 8)
    except Coded as exc:
        require(exc.code == "InexactSearch", exc.code)
    else:
        raise CheckFailure("capped distance reported as exact")
    return f"exact {full['weight']}, capped {capped['weight']} (upper bound only)"


def code_distance_with_budget(cx, budget):
    for k, r in classes(cx).items():
        if not coset_minimum(cx, r, budget)["exact"]:
            raise Coded("InexactSearch", k)
    return code_distance(cx)


def case_legacy_carrier():
    out = {}
    for t in range(1, 5):
        cx = legacy_tetron_carrier(t)
        require(cx.ne == 6 * t - 2, f"edges T={t}")
        require(cx.ne - cx.rank_d0 == t - 1, f"cycle rank T={t}")
        require(cx.dim_h1 == 0, f"H1 T={t}")
        out[t] = {"edges": cx.ne, "cycle_rank": cx.ne - cx.rank_d0, "dim_h1": cx.dim_h1}
    return out


def case_lean_cylinder_fixture():
    """The 2 x 2 cylinder of the Lean module: same tables as the builder, d = 3, and the
    weight-1 pair of vertical channels in one class (unique as a class, not as a vector)."""
    cx = tetron(2, 2, "cylinder")
    require([_mask(r) for r in LEAN_CYL_D0] == cx.d0, "Lean d0 differs from the builder")
    require([_mask(r) for r in LEAN_CYL_D1] == cx.d1, "Lean d1 differs from the builder")
    d, certs = code_distance(cx)
    require(d == 3 and popcount(certs["column"]["witness"]) == 3, "distance")
    lean_logical = (1 << 1) | (1 << 3) | (1 << 5)
    require(not any(cx.apply_d1(lean_logical)) and brute_coset_minimum(cx, lean_logical) == 3,
            "the Lean weight-3 logical")
    e, f = 1 << 6, 1 << 7
    require(cx.apply_d1(e) == cx.apply_d1(f) and brute_coset_minimum(cx, e ^ f) == 0, "class")
    return "Lean cylD0, cylD1 equal the builder's 2 x 2 cylinder; d = 3; channels 6, 7 cohomologous"


def case_lean_five_qubit_numbers():
    c = StabilizerCode(FIVE)
    paulis = [(x, z) for x in range(32) for z in range(32)]
    normal = [p for p in paulis if not any(c.syndrome(p))]
    logical = [p for p in normal if not c.in_stabilizer(p)]
    require((len(normal), len(logical)) == (64, 48), "normalizer")
    low = [p for p in paulis if 1 <= pweight(p) <= 2]
    require(len(low) == 105 and all(any(c.syndrome(p)) for p in low), "erasure")
    require(c.is_logical(parse("IZZIY")), "IZZIY")
    choi = StabilizerCode(PERFECT6)
    group = {(0, 0)}
    for g in choi.gens:
        group |= {pmul(s, g) for s in group}
    hist = [sum(1 for g in group if pweight(g) == w) for w in range(7)]
    require(hist == [1, 0, 0, 0, 45, 0, 18], str(hist))
    return "64 commuting, 48 logical, 105 detected, Choi weights 1, 45, 18"


def _valid_cases():
    return [("code_census_with_verified_certificates", case_code_census),
            ("shor_stabilizers_excluded_and_degenerate", case_shor_stabilizers_excluded),
            ("radius_needs_product_closed_alphabet", case_radius_needs_closed_alphabet),
            ("uncorrectable_pair_from_witness", case_uncorrectable_pair),
            ("weight_enumerators_macwilliams_bounds", case_weight_enumerators_macwilliams),
            ("macwilliams_full_pauli_counts_n64", case_macwilliams_full_pauli_counts),
            ("entropy_vectors_ghz4_perfect6_bell", case_entropy_vectors),
            ("tetron_betti_euler_cells", case_tetron_betti),
            ("tetron_distances_certified", case_tetron_distances),
            ("coset_search_matches_brute_force", case_coset_search_matches_brute_force),
            ("budget_cap_is_upper_bound", case_budget_cap_is_upper_bound),
            ("legacy_carrier_trivial_h1", case_legacy_carrier),
            ("lean_cylinder_fixture", case_lean_cylinder_fixture),
            ("lean_five_qubit_numbers", case_lean_five_qubit_numbers)]


# ---------------------------------------------------------------- refusal cases
def _forged_distance_high():
    # XXXXX is a logical of weight 5; claiming d = 5 is refused by the lighter search
    verify_distance(FIVE, {"distance": 5, "witness": "XXXXX", "alphabet": "XYZ",
                           "lighter": 0})


def _forged_witness_not_logical():
    cert = distance(StabilizerCode(FIVE))
    cert = dict(cert, witness="XZZXI", distance=4)   # a stabilizer, not a logical
    verify_distance(FIVE, cert)


def _forged_lighter_count():
    cert = dict(distance(StabilizerCode(FIVE)))
    cert["lighter"] -= 1
    verify_distance(FIVE, cert)


def _forged_class_witness():
    cx = tetron(3, 3, "torus")
    cert = class_certificate(cx, column_generator(cx))
    cert = dict(cert, witness=cert["witness"] ^ 1)
    verify_class_certificate(cx, cert)


def _forged_overlapping_cycles():
    cx = tetron(3, 3, "torus")
    cert = class_certificate(cx, column_generator(cx))
    cert = dict(cert, cycles=[cert["cycles"][0]] * 3)
    verify_class_certificate(cx, cert)


def _forged_non_cycle():
    cx = tetron(3, 3, "torus")
    cert = class_certificate(cx, column_generator(cx))
    cert = dict(cert, cycles=[cert["cycles"][0] ^ 1] + cert["cycles"][1:])
    verify_class_certificate(cx, cert)


def _forged_lower_bound_short():
    cx = tetron(3, 4, "torus")
    cert = class_certificate(cx, column_generator(cx) ^ row_generator(cx))
    cert = dict(cert, cycles=cert["cycles"][:-1])
    verify_class_certificate(cx, cert)


def _forged_entropy():
    h = entropy_vector(StabilizerCode(GHZ4), [[q] for q in range(4)])
    h[3] += 1
    verify_entropy_vector(GHZ4, [[q] for q in range(4)], h)


def _forged_macwilliams():
    a, b = weight_enumerators(StabilizerCode(FIVE))
    verify_macwilliams(5, 4, a, [b[0], b[1], b[2], b[3] - 1, b[4] + 1, b[5]])


def _broken_complex():
    cx = tetron(2, 2, "torus")
    Complex(cx.nv, cx.d0, [cx.d1[0] ^ 1] + cx.d1[1:])


def _refusal_cases():
    return [
        ("refusal:no_generators", "NoGenerators", lambda: StabilizerCode([])),
        ("refusal:zero_qubits", "ZeroQubits", lambda: StabilizerCode([""])),
        ("refusal:ragged_generators", "RaggedGenerator", lambda: StabilizerCode(["XX", "Z"])),
        ("refusal:unknown_symbol", "UnknownSymbol", lambda: StabilizerCode(["XQ"])),
        ("refusal:anticommuting_generators", "AnticommutingGenerators",
         lambda: StabilizerCode(["XI", "ZI"])),
        ("refusal:no_logical_qubit", "NoLogicalQubits",
         lambda: distance(StabilizerCode(["XX", "ZZ"]))),
        ("refusal:candidate_budget", "CandidateBudgetExceeded",
         lambda: distance(StabilizerCode(SHOR), budget=10)),
        ("refusal:alphabet_with_identity", "BadAlphabet",
         lambda: distance(StabilizerCode(FIVE), "XI")),
        ("refusal:alphabet_repeated", "BadAlphabet", lambda: distance(StabilizerCode(FIVE), "XX")),
        ("refusal:radius_two_letters", "AlphabetNotClosed",
         lambda: correction_radius(distance(StabilizerCode(["ZZI", "IZZ"]), "XY"))),
        ("refusal:forged_distance_too_high", "ForgedDistanceTooHigh", _forged_distance_high),
        ("refusal:forged_witness_not_logical", "ForgedWitnessNotLogical",
         _forged_witness_not_logical),
        ("refusal:forged_lighter_count", "ForgedCandidateCount", _forged_lighter_count),
        ("refusal:macwilliams_nonintegral", "NonIntegralMacWilliams",
         lambda: macwilliams_recurrence(2, 1, [1, 0, 0])),
        ("refusal:forged_macwilliams", "MacWilliamsMismatch", _forged_macwilliams),
        ("refusal:entropy_not_pure", "NotPureState",
         lambda: entropy(StabilizerCode(FIVE), [0])),
        ("refusal:entropy_region_repeated", "Region",
         lambda: entropy(StabilizerCode(GHZ4), [0, 0])),
        ("refusal:forged_entropy", "EntropyMismatch", _forged_entropy),
        ("refusal:tripartite_overlap", "Regions",
         lambda: tripartite([0] * 16, 1, 1, 2)),
        ("refusal:torus_1x1", "Extent", lambda: tetron(1, 1, "torus")),
        ("refusal:torus_2x1", "Extent", lambda: tetron(2, 1, "torus")),
        ("refusal:torus_1x2", "Extent", lambda: tetron(1, 2, "torus")),
        ("refusal:cylinder_1x1", "Extent", lambda: tetron(1, 1, "cylinder")),
        ("refusal:disk_0x3", "Extent", lambda: tetron(0, 3, "disk")),
        ("refusal:broken_cochain_law", "CochainIdentityViolation", _broken_complex),
        ("refusal:forged_class_witness", "WitnessNotInClass", _forged_class_witness),
        ("refusal:forged_overlapping_cycles", "CyclesNotDisjoint", _forged_overlapping_cycles),
        ("refusal:forged_non_cycle", "NotACycle", _forged_non_cycle),
        ("refusal:forged_short_lower_bound", "BoundsDoNotMeet", _forged_lower_bound_short),
        ("refusal:capped_distance", "InexactSearch",
         lambda: code_distance_with_budget(tetron(3, 3, "torus"), 8)),
        ("refusal:legacy_zero_tetrons", "Extent", lambda: legacy_tetron_carrier(0)),
    ]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, code, fn in _refusal_cases():
        try:
            fn()
            detail, ok = "NOT refused", False
        except Coded as exc:
            ok = exc.code == code
            detail = f"refused: {exc}" if ok else f"wrong code {exc.code}, expected {code}"
        except Exception as exc:  # wrong failure type is not a refusal
            detail, ok = f"crashed instead of refusing: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "refuse", "ok": ok, "detail": detail})
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    res = run_cases()
    good = all(r["ok"] for r in res)
    if args.json:
        print(json.dumps({"label": "FINITE_COMPUTATION", "ok": good, "cases": res}, indent=1,
                         default=str))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: "
              f"{'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())

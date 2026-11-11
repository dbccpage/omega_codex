#!/usr/bin/env python3
"""Exact finite check: Cayley-Menger determinants and Gram leading minors of metric
simplices, computed from squared-length tables over the rationals, with a refusal of
degenerate tables.

What is recomputed (Fraction arithmetic only; each determinant by two code paths, fraction
Gaussian elimination and the Leibniz permutation sum, compared entry by entry):
 1. Regular unit 4-simplex (all ten squared lengths 1): the 6x6 Cayley-Menger determinant
    is -5 and V4^2 = (-1)^(n+1) det / (2^n (n!)^2) = 5/9216 with n = 4.
 2. Scaling: multiplying every squared length by s multiplies the 4-simplex determinant by
    s^4 (checked for s = 4, 9 and 1/4); the signs of the Gram leading minors do not change.
 3. Gram matrix at vertex 0, G_ab = (l_0a + l_0b - l_ab) / 2: leading principal minors
    1, 3/4, 1/2, 5/16 for the regular unit 4-simplex; det CM = (-1)^(n+1) 2^n det G and
    det G = (n!)^2 V^2 on every admitted fixture; collapsing edge 01 to squared length 0
    makes the first minor 0 and the table is refused.
 4. Corner tetrahedron (0, e1, e2, e3): 5x5 determinant 8 = 288 (1/6)^2. Triangle with
    squared sides 9, 16, 25: -det = 576 = 16 * 36 (16 A^2 with A = 6). Collinear squared
    sides 1, 4, 9: determinant 0. Unit triangle: determinant -3 (the value the atlas control
    wdp_appm_t2 derives).
 5. The atlas fixtures -5, -16, 0 of MssnSimplicialGauge.lean (supplied integers there, not
    computed): the regular unit 4-simplex, the orthogonal 4-simplex (0, e1, e2, e3, e4) and
    a flattened 4-simplex (five points of the hyperplane x4 = 0) are built from coordinates
    here, their determinants computed, and compared with the integers read from that file.
 6. The sign test of that file (det < 0) is only necessary: a table with positive squared
    lengths whose Gram matrix has two negative eigenvalue directions gives det CM = -784 < 0
    and is refused here by its second leading minor (-7).

Admission: Sylvester's criterion (a real symmetric matrix is positive definite iff every
leading principal minor is positive) is taken as given, not shown here; with it, all
minors positive is the embeddability test for a simplex with the stated squared lengths.

Refusal controls (each must be refused with its code): collapsed edge 01 (R_GRAM_NOT_POSITIVE,
minor 1); triangle-inequality violation 1, 1, 9 (R_GRAM_NOT_POSITIVE, minor 2); the
sign-only table above (R_GRAM_NOT_POSITIVE, minor 2); a missing squared length
(R_INCOMPLETE_TABLE); a negative squared length (R_NEGATIVE_LENGTH; a zero squared length is
left to the Gram test, as in the source evaluator); a float entry
(R_NOT_EXACT); a supplied determinant +3 for the unit triangle and -4 for the regular
4-simplex (R_SUPPLIED_DET_MISMATCH); an atlas fixture file whose integers differ
(R_ATLAS_FIXTURE).

Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths
education/004_oepfp/curriculum/300_advanced/system_integration/01_four_simplex_volume.ipynb
(its cells call an undefined regge_exact and do not run at the pin; every value is computed
here instead), education/004_oepfp/curriculum/200_intermediates/notebooks/
lesson_200_24_governor_integration_with_lean_4.ipynb (evaluate_stage_021: Gram minors and
R021_GRAM_NOT_POSITIVE on the collapsed edge), education/004_oepfp/curriculum/300_advanced/
notebooks/lesson_300_10_the_4d_regge_complex.ipynb (corner tetrahedron 8),
lesson_300_06_metric_simplices_and_cayley_menger.ipynb (576 and collinear 0). Omega
references: atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/lean4/
MssnSimplicialGauge.lean (regularUnit4Simplex, orthogonalEuclidean4Simplex,
degenerate4Simplex), atlas/finite_obstruction_calculus/witnessed_difference_programme/code/
derivation_controls/wdp_appm_t2/derivation.md (unit triangle -3).

A pass shows: the listed determinants and minors for these declared tables, agreement of two
determinant algorithms, agreement with the three atlas integers, and every refusal. A pass
does not show: Sylvester's criterion, any statement for tables not listed, a curved
4-manifold, or any continuum field equation. DAG node DER-53 is the attachment (its OBL-R03
scale split concerns deficits; here the determinant scales by s^4 while the minor signs do
not); IMG-08 is context only and is not discharged.

AuthorityEffect: None; finite rational check.
"""
from __future__ import annotations

import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"
ROOT = Path(__file__).resolve().parents[1]
ATLAS_LEAN = (ROOT / "atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/"
              "lean4/MssnSimplicialGauge.lean")
ATLAS_DEFS = {"regularUnit4Simplex": "regular", "orthogonalEuclidean4Simplex": "orthogonal",
              "degenerate4Simplex": "flattened"}


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


def exact(v) -> Fraction:
    require(type(v) in (int, Fraction), "R_NOT_EXACT", repr(v))
    return Fraction(v)


# ------------------------------------------------------------------ determinants
def det_gauss(matrix) -> Fraction:
    rows = [[Fraction(x) for x in r] for r in matrix]
    n, out = len(rows), Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if rows[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            out = -out
        out *= rows[col][col]
        for r in range(col + 1, n):
            fac = rows[r][col] / rows[col][col]
            if fac:
                rows[r] = [a - fac * b for a, b in zip(rows[r], rows[col])]
    return out


def perm_sign(p) -> int:
    sign, seen = 1, [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                length += 1
            if length % 2 == 0:
                sign = -sign
    return sign


def det_leibniz(matrix) -> Fraction:
    n = len(matrix)
    total = Fraction(0)
    for p in itertools.permutations(range(n)):
        prod = Fraction(perm_sign(p))
        for i in range(n):
            prod *= matrix[i][p[i]]
            if prod == 0:
                break
        total += prod
    return total


def det(matrix) -> Fraction:
    a, b = det_gauss(matrix), det_leibniz(matrix)
    require(a == b, "R_DET_PATHS_DISAGREE", "%s != %s" % (a, b))
    return a


# ------------------------------------------------------------------ tables
def admit_table(n_vertices: int, squared: dict) -> dict:
    """Admit a squared-length table on vertices 0..n-1, keyed (i, j) with i < j."""
    out = {}
    for key, v in squared.items():
        out[key] = exact(v)
    for e in itertools.combinations(range(n_vertices), 2):
        require(e in out, "R_INCOMPLETE_TABLE", str(e))
        require(out[e] >= 0, "R_NEGATIVE_LENGTH", str(e))
    require(set(out) == set(itertools.combinations(range(n_vertices), 2)), "R_INCOMPLETE_TABLE")
    return out


def sq(table, a, b) -> Fraction:
    return Fraction(0) if a == b else table[(min(a, b), max(a, b))]


def cm_matrix(n_vertices: int, table: dict):
    size = n_vertices + 1
    m = [[Fraction(0)] * size for _ in range(size)]
    for i in range(1, size):
        m[0][i] = m[i][0] = Fraction(1)
    for a in range(n_vertices):
        for b in range(n_vertices):
            m[a + 1][b + 1] = sq(table, a, b)
    return m


def cm_det(n_vertices: int, squared: dict) -> Fraction:
    return det(cm_matrix(n_vertices, admit_table(n_vertices, squared)))


def gram(n_vertices: int, table: dict):
    rest = range(1, n_vertices)
    return [[(sq(table, 0, a) + sq(table, 0, b) - sq(table, a, b)) / 2 for b in rest] for a in rest]


def leading_minors(g):
    return [det([row[:k] for row in g[:k]]) for k in range(1, len(g) + 1)]


def admit_simplex(n_vertices: int, squared: dict) -> dict:
    """Refuse a degenerate table; return determinant, minors and V^2 for an admitted one."""
    table = admit_table(n_vertices, squared)
    g = gram(n_vertices, table)
    minors = leading_minors(g)
    for k, mk in enumerate(minors, 1):
        require(mk > 0, "R_GRAM_NOT_POSITIVE", "minor %d = %s" % (k, mk))
    n = n_vertices - 1
    d = det(cm_matrix(n_vertices, table))
    v2 = (-1) ** (n + 1) * d / (2 ** n * factorial(n) ** 2)
    return {"det": d, "minors": minors, "volume_squared": v2, "gram_det": minors[-1]}


def factorial(n: int) -> int:
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def from_points(points) -> dict:
    pts = [[Fraction(x) for x in p] for p in points]
    return {(i, j): sum((a - b) ** 2 for a, b in zip(pts[i], pts[j]))
            for i, j in itertools.combinations(range(len(pts)), 2)}


def uniform(n_vertices: int, value) -> dict:
    return {e: Fraction(value) for e in itertools.combinations(range(n_vertices), 2)}


def check_supplied(n_vertices: int, squared: dict, supplied) -> Fraction:
    d = cm_det(n_vertices, squared)
    require(exact(supplied) == d, "R_SUPPLIED_DET_MISMATCH", "supplied %s, computed %s" % (supplied, d))
    return d


# ------------------------------------------------------------------ fixtures
REGULAR = uniform(5, 1)
ORTHOGONAL = from_points([[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
FLATTENED = from_points([[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1, 1, 1, 0]])
CORNER = from_points([[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]])


def sign_only_table() -> dict:
    """Positive squared lengths, Gram = blocks [[1,4],[4,9]] twice (det 49 > 0, indefinite)."""
    g = [[1, 4, 0, 0], [4, 9, 0, 0], [0, 0, 1, 4], [0, 0, 4, 9]]
    t = {}
    for a in range(1, 5):
        t[(0, a)] = Fraction(g[a - 1][a - 1])
    for a, b in itertools.combinations(range(1, 5), 2):
        t[(a, b)] = Fraction(g[a - 1][a - 1] + g[b - 1][b - 1] - 2 * g[a - 1][b - 1])
    return t


def read_atlas_fixtures(text: str) -> dict:
    out = {}
    for name, key in ATLAS_DEFS.items():
        mt = re.search(r"def\s+%s\s*:\s*CayleyMenger4D\s*:=\s*\n?\s*⟨\s*(-?\d+)\s*⟩" % name, text)
        require(mt is not None, "R_ATLAS_FIXTURE", "no value for " + name)
        out[key] = int(mt.group(1))
    return out


def atlas_compare(text: str) -> dict:
    supplied = read_atlas_fixtures(text)
    computed = {"regular": cm_det(5, REGULAR), "orthogonal": cm_det(5, ORTHOGONAL),
                "flattened": cm_det(5, FLATTENED)}
    for k in computed:
        require(supplied[k] == computed[k], "R_ATLAS_FIXTURE",
                "%s: atlas %s, computed %s" % (k, supplied[k], computed[k]))
    return {k: int(v) for k, v in computed.items()}


# ------------------------------------------------------------------ refusal controls
def refusal_controls(atlas_text: str):
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    collapsed = dict(REGULAR)
    collapsed[(0, 1)] = Fraction(0)
    attempt("collapsed_edge_01", "R_GRAM_NOT_POSITIVE", lambda: admit_simplex(5, collapsed))
    attempt("triangle_inequality_1_1_9", "R_GRAM_NOT_POSITIVE",
            lambda: admit_simplex(3, {(0, 1): 1, (0, 2): 1, (1, 2): 9}))
    attempt("sign_only_table", "R_GRAM_NOT_POSITIVE", lambda: admit_simplex(5, sign_only_table()))
    missing = dict(REGULAR)
    del missing[(2, 4)]
    attempt("missing_length", "R_INCOMPLETE_TABLE", lambda: admit_simplex(5, missing))
    neg = dict(REGULAR)
    neg[(1, 3)] = Fraction(-1)
    attempt("negative_length", "R_NEGATIVE_LENGTH", lambda: admit_simplex(5, neg))
    flt = dict(REGULAR)
    flt[(0, 4)] = 1.0
    attempt("float_entry", "R_NOT_EXACT", lambda: admit_simplex(5, flt))
    attempt("supplied_plus_3_unit_triangle", "R_SUPPLIED_DET_MISMATCH",
            lambda: check_supplied(3, uniform(3, 1), 3))
    attempt("supplied_minus_4_regular", "R_SUPPLIED_DET_MISMATCH",
            lambda: check_supplied(5, REGULAR, -4))
    attempt("atlas_fixture_changed", "R_ATLAS_FIXTURE",
            lambda: atlas_compare(atlas_text.replace("⟨-16⟩", "⟨-15⟩")))
    attempt("supplied_minus_3_unit_triangle_accepted", None,
            lambda: check_supplied(3, uniform(3, 1), -3))
    return rows


# ------------------------------------------------------------------ computation
def compute(atlas_text: str) -> dict:
    reg = admit_simplex(5, REGULAR)
    scaling = {}
    for s in (Fraction(4), Fraction(9), Fraction(1, 4)):
        scaled = {e: s * v for e, v in REGULAR.items()}
        a = admit_simplex(5, scaled)
        scaling[str(s)] = {"det_ratio": str(a["det"] / reg["det"]), "s4": str(s ** 4),
                           "minor_signs": [1 if x > 0 else -1 for x in a["minors"]]}
    identities = {}
    for name, n_v, table in (("regular", 5, REGULAR), ("orthogonal", 5, ORTHOGONAL),
                             ("corner", 4, CORNER), ("unit_triangle", 3, uniform(3, 1)),
                             ("triangle_9_16_25", 3, {(0, 1): 9, (0, 2): 16, (1, 2): 25})):
        a = admit_simplex(n_v, table)
        n = n_v - 1
        identities[name] = {
            "det": str(a["det"]), "volume_squared": str(a["volume_squared"]),
            "cm_equals_signed_2n_gram": a["det"] == (-1) ** (n + 1) * 2 ** n * a["gram_det"],
            "gram_equals_nfact2_v2": a["gram_det"] == factorial(n) ** 2 * a["volume_squared"],
        }
    sot = sign_only_table()
    return {
        "regular": {"det": str(reg["det"]), "volume_squared": str(reg["volume_squared"]),
                    "minors": [str(x) for x in reg["minors"]]},
        "scaling": scaling,
        "identities": identities,
        "corner_det": str(cm_det(4, CORNER)),
        "corner_288_v2": str(288 * Fraction(1, 6) ** 2),
        "heron_minus_det": str(-cm_det(3, {(0, 1): 9, (0, 2): 16, (1, 2): 25})),
        "collinear_det": str(cm_det(3, {(0, 1): 1, (0, 2): 4, (1, 2): 9})),
        "unit_triangle_det": str(cm_det(3, uniform(3, 1))),
        "atlas": atlas_compare(atlas_text),
        "sign_only": {"det": str(cm_det(5, sot)),
                      "minors": [str(x) for x in leading_minors(gram(5, admit_table(5, sot)))],
                      "min_squared_length": str(min(sot.values()))},
    }


EXPECTED = {
    "regular": {"det": "-5", "volume_squared": "5/9216", "minors": ["1", "3/4", "1/2", "5/16"]},
    "scaling": {"4": {"det_ratio": "256", "s4": "256", "minor_signs": [1, 1, 1, 1]},
                "9": {"det_ratio": "6561", "s4": "6561", "minor_signs": [1, 1, 1, 1]},
                "1/4": {"det_ratio": "1/256", "s4": "1/256", "minor_signs": [1, 1, 1, 1]}},
    "identities": {
        "regular": {"det": "-5", "volume_squared": "5/9216",
                    "cm_equals_signed_2n_gram": True, "gram_equals_nfact2_v2": True},
        "orthogonal": {"det": "-16", "volume_squared": "1/576",
                       "cm_equals_signed_2n_gram": True, "gram_equals_nfact2_v2": True},
        "corner": {"det": "8", "volume_squared": "1/36",
                   "cm_equals_signed_2n_gram": True, "gram_equals_nfact2_v2": True},
        "unit_triangle": {"det": "-3", "volume_squared": "3/16",
                          "cm_equals_signed_2n_gram": True, "gram_equals_nfact2_v2": True},
        "triangle_9_16_25": {"det": "-576", "volume_squared": "36",
                             "cm_equals_signed_2n_gram": True, "gram_equals_nfact2_v2": True},
    },
    "corner_det": "8",
    "corner_288_v2": "8",
    "heron_minus_det": "576",
    "collinear_det": "0",
    "unit_triangle_det": "-3",
    "atlas": {"regular": -5, "orthogonal": -16, "flattened": 0},
    "sign_only": {"det": "-784", "minors": ["1", "-7", "-7", "49"], "min_squared_length": "1"},
    "refusals_refused": 9,
}


def run_checks(expected=EXPECTED, atlas_text=None):
    text = atlas_text if atlas_text is not None else ATLAS_LEAN.read_text(encoding="utf-8")
    mism = []
    try:
        got = compute(text)
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    for k, e in expected.items():
        if k == "refusals_refused":
            continue
        if got.get(k) != e:
            mism.append({"count": k, "got": got.get(k), "expected": e})
    rows = refusal_controls(text)
    refused = 0
    for name, code, raised in rows:
        if raised != code:
            mism.append({"count": "refusal:" + name, "got": raised, "expected": code})
        elif code is not None:
            refused += 1
    if refused != expected["refusals_refused"]:
        mism.append({"count": "refusals_refused", "got": refused, "expected": expected["refusals_refused"]})
    got["refusals"] = [{"name": n, "expected": c, "raised": r} for n, c, r in rows]
    return {"ok": not mism, "mismatches": mism, "label": LABEL, "source": SOURCE, "results": got}


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

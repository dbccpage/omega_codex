#!/usr/bin/env python3
"""Exact finite check: the MSS-005 rational-turn Regge deficit decision, with Sylvester
leading minors, the Niven table of rational turns and deficit = 1 - sum of angles.

What is recomputed (Fraction arithmetic only, angles in turns, a full turn is 1):
 1. The stage_005 decision, written anew from its docstring and code: complete squared
    lengths on every cell edge, positive squared lengths, every leading principal minor of
    each cell's Gram matrix (based at its first vertex) positive, hinge incidence checked
    for every listed cell before any angle, hinge of codimension two, vertex hinges in
    triangles only, each apex angle read from cos^2 = (a + b - c)^2 / (4ab) and the sign of
    a + b - c, deficit = 1 - sum of the angles compared with the declared deficit.
 2. The Niven table. From the admitted list of rational cosines at rational turns
    {1, 1/2, 0, -1/2, -1} the table of triangle angles theta in (0, 1/2) turn with rational
    cos^2 is derived by cos^2(theta) = (1 + cos(2 theta)) / 2: the five entries
    (1/4, +) 1/6, (1/4, -) 1/3, (1/2, +) 1/8, (1/2, -) 3/8, (3/4, +) 1/12, (3/4, -) 5/12 and
    the right angle cos^2 = 0 at 1/4. The derived table is compared with the table ported
    from the source.
 3. Fixtures: k unit equilateral triangles around a vertex for k = 1..7 give deficit
    (6 - k)/6 (five give 1/6, six give 0, seven give -1/6), compared with
    equilateralVertexDeficit sixthTurn k = (6 - k) * sixthTurn of DiscreteGaussBonnet.lean,
    reimplemented here as integer arithmetic; the boundaries of the regular tetrahedron,
    octahedron and icosahedron with unit edges, every vertex a hinge, give total deficit 2
    (the platonic_triangulated_gauss_bonnet values 4 * 3, 6 * 2, 12 * 1 sixth turns) and
    V - E + F = 2; a mixed star of three equilateral and two right isosceles triangles is
    flat (deficit 0).
    Obtuse fixtures, which exercise the sign of cos in the angle key: a single triangle with
    squared sides 1, 1, 3 at its apex (angle 1/3, deficit 2/3), 1, 2, 5 (angle 3/8, deficit
    5/8) and 1, 3, 7 (angle 5/12, deficit 7/12); and a vertex star of one 120-degree triangle
    (squared sides 1, 1, 3) and four unit equilateral triangles, deficit 1 - 1/3 - 4/6 = 0.
    With the sign dropped from the key, each of these would read as the acute angle of the
    same cos^2 and be refused as a deficit mismatch.
 4. Two leading-minor countermodels. The source's own negative instance, a tetrahedron cell
    with squared lengths 9, 1, 9, 2, 38, 18, has Gram determinant 13 > 0 and second minor
    -7, so a full-determinant test admits it and the minor test refuses it
    (R005_INDEFINITE_GRAM). The matrix diag(0, 2, -1) of ComponentQuantum.lean:
    leading_minor_trap has leading minors 0, 0, 0 (all >= 0) and value -1 on e3, so a
    non-strict minor test would admit it; the strict test used here refuses it. Through
    decide(), the collinear triangle with squared sides 1, 1, 4 has Gram minors 1, 0 and is
    refused as R005_INDEFINITE_GRAM (a refusal control below), which pins the strict test
    inside the decision itself.

Admissions: Sylvester's criterion (positive definite iff every leading principal minor is
positive) is taken as given; Niven's list of rational cosines at rational turns is taken as
given; squared lengths are supplied exact rationals; only vertex hinges in triangle cells
are decided, anything else is R005_UNSUPPORTED_HINGE, and an angle outside the table is
R005_IRRATIONAL_ANGLE, never approximated. The cell list of a hinge record is taken as
supplied: completeness of the star around the hinge is not checked (four cells of a
five-triangle star, declared with deficit 1/3, are accepted, as in the source).

Refusal controls (each must be refused with its code): the indefinite-Gram tetrahedron
(R005_INDEFINITE_GRAM); a missing edge length (R005_INCOMPLETE_LENGTHS); a zero squared
length (R005_NONPOSITIVE_LENGTH); a hinge cell that is not declared (R005_INCIDENCE); an edge
listed as hinge of a triangle (R005_HINGE_NOT_CODIM_TWO); an edge hinge in a tetrahedron
(R005_UNSUPPORTED_HINGE); a triangle with squared sides 1, 4, 4 at the apex, cos^2 = 1/16
(R005_IRRATIONAL_ANGLE); five equilateral triangles declared with deficit 0
(R005_DEFICIT_MISMATCH); a float squared length (R_NOT_EXACT); a verdict-named field
(R_VERDICT_FIELD); an unknown top-level field (R_SCHEMA); the collinear triangle with squared
sides 1, 1, 4, decided with an apex hinge (R005_INDEFINITE_GRAM).

Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, path
pfp/infrastructure/adapters/mssn_research/checkers/stage_005.py (_decide, _angle, _TURNS,
OWN_NEGATIVE) with the shared preamble in the same directory (preamble.py: _admit, _rat,
R_SCHEMA, R_NOT_EXACT, R_VERDICT_FIELD). No source file is imported or read at run time.
Omega references: lean4/WitnessedDifference/DiscreteGaussBonnet.lean (DAG node DER-53:
equilateralVertexDeficit, obl_r03_zero_cochain_curvature_with_positive_regge_deficit for
sixthTurn deficits, platonic_triangulated_gauss_bonnet) and
lean4/WitnessedDifference/ComponentQuantum.lean:leading_minor_trap. DER-53 decides
equilateral (sixth-turn) deficits only; the right-angle, eighth-turn and twelfth-turn rows
here have no Lean counterpart.

A pass shows: the listed deficits and refusals on these payloads and the agreement of the
derived and ported Niven tables. A pass does not show: Sylvester's or Niven's theorem,
curvature for hinges other than vertices of triangles, embeddability of a whole complex (only
each cell is tested), or any continuum statement.

AuthorityEffect: None; finite rational check.
"""
from __future__ import annotations

import copy
import itertools
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"
ROOT = Path(__file__).resolve().parents[1]
LEAN_GB = ROOT / "lean4/WitnessedDifference/DiscreteGaussBonnet.lean"
LEAN_CQ = ROOT / "lean4/WitnessedDifference/ComponentQuantum.lean"
FIELDS = ("cells", "hinges", "squared_lengths", "vertices")
VERDICT_KEY = re.compile(r"^(is_.*|has_.*|.*_verified|verified|passes|passed|valid|ok|accepted|"
                         r"verdict|outcome|status|certified)$", re.IGNORECASE)
RATIONAL = re.compile(r"(-?)(0|[1-9][0-9]*)/([1-9][0-9]*)")

# Ported from stage_005._TURNS: (cos^2, sign of cos) -> angle in turns.
PORTED_TURNS = {
    (Fraction(1, 4), 1): Fraction(1, 6),
    (Fraction(1, 4), -1): Fraction(1, 3),
    (Fraction(1, 2), 1): Fraction(1, 8),
    (Fraction(1, 2), -1): Fraction(3, 8),
    (Fraction(3, 4), 1): Fraction(1, 12),
    (Fraction(3, 4), -1): Fraction(5, 12),
}
# Admitted (Niven): rational values of cos at rational turns t in [0, 1/2], with t.
NIVEN = ((Fraction(1), Fraction(0)), (Fraction(1, 2), Fraction(1, 6)), (Fraction(0), Fraction(1, 4)),
         (Fraction(-1, 2), Fraction(1, 3)), (Fraction(-1), Fraction(1, 2)))


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


# ------------------------------------------------------------------ Niven table
def derived_turns():
    """Triangle angles theta in (0, 1/2) turn with rational cos^2, from the Niven list."""
    table, right = {}, None
    for cos2t, t0 in NIVEN:
        cos_sq = (1 + cos2t) / 2
        for two_theta in {t0, 1 - t0}:
            theta = two_theta / 2
            if not (0 < theta < Fraction(1, 2)):
                continue
            if theta == Fraction(1, 4):
                right = (cos_sq, theta)
                continue
            table[(cos_sq, 1 if theta < Fraction(1, 4) else -1)] = theta
    return table, right


# ------------------------------------------------------------------ exact linear algebra
def det(matrix) -> Fraction:
    rows = [list(r) for r in matrix]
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
            rows[r] = [a - fac * b for a, b in zip(rows[r], rows[col])]
    return out


def leading_minors(g):
    return [det([row[:k] for row in g[:k]]) for k in range(1, len(g) + 1)]


def minors_test(g, strict: bool = True) -> bool:
    return all((x > 0) if strict else (x >= 0) for x in leading_minors(g))


# ------------------------------------------------------------------ payload admission
def _walk(value, leaves, keys):
    if isinstance(value, dict):
        for k, v in value.items():
            keys.append(k)
            _walk(v, leaves, keys)
    elif isinstance(value, list):
        for v in value:
            _walk(v, leaves, keys)
    else:
        leaves.append(value)


def _nat(v) -> int:
    require(isinstance(v, int) and not isinstance(v, bool) and v >= 0, "R_SCHEMA", repr(v))
    return v


def _rat(v) -> Fraction:
    require(isinstance(v, str), "R_NOT_EXACT" if isinstance(v, float) else "R_SCHEMA", repr(v))
    mt = RATIONAL.fullmatch(v)
    require(mt is not None, "R_SCHEMA", repr(v))
    q = Fraction(int(mt.group(2)), int(mt.group(3)))
    return -q if mt.group(1) else q


def _seq(v, n=None):
    require(isinstance(v, list) and (n is None or len(v) == n), "R_SCHEMA")
    return v


def _angle(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    num = a + b - c
    if num == 0:
        return Fraction(1, 4)
    cos_sq = num * num / (4 * a * b)
    key = (cos_sq, 1 if num > 0 else -1)
    require(key in PORTED_TURNS, "R005_IRRATIONAL_ANGLE", "cos^2 = %s" % cos_sq)
    return PORTED_TURNS[key]


def decide(payload) -> dict:
    """Return the recomputed deficits per hinge, or raise Refusal."""
    require(isinstance(payload, dict) and payload, "R_EMPTY_INPUT")
    leaves, keys = [], []
    _walk(payload, leaves, keys)
    require(not any(not isinstance(k, str) or VERDICT_KEY.match(k) for k in keys), "R_VERDICT_FIELD")
    require(not any(isinstance(x, float) for x in leaves), "R_NOT_EXACT")
    require(set(payload) == set(FIELDS), "R_SCHEMA")
    vertices = [_nat(v) for v in _seq(payload["vertices"])]
    require(len(set(vertices)) == len(vertices), "R_SCHEMA")
    known = set(vertices)
    lengths = {}
    for entry in _seq(payload["squared_lengths"]):
        _seq(entry, 3)
        lo, hi, val = _nat(entry[0]), _nat(entry[1]), _rat(entry[2])
        require(lo < hi and lo in known and hi in known and (lo, hi) not in lengths, "R_SCHEMA")
        require(val > 0, "R005_NONPOSITIVE_LENGTH", str((lo, hi)))
        lengths[(lo, hi)] = val

    def sq(a, b):
        return Fraction(0) if a == b else lengths[(min(a, b), max(a, b))]

    cells = []
    for cell in _seq(payload["cells"]):
        vs = tuple(_nat(v) for v in _seq(cell))
        require(len(vs) >= 2 and list(vs) == sorted(set(vs)) and set(vs) <= known, "R_SCHEMA")
        require(vs not in cells, "R_SCHEMA")
        for pair in itertools.combinations(vs, 2):
            require(pair in lengths, "R005_INCOMPLETE_LENGTHS", str(pair))
        cells.append(vs)
    for vs in cells:
        base, rest = vs[0], vs[1:]
        g = [[(sq(base, a) + sq(base, b) - sq(a, b)) / 2 for b in rest] for a in rest]
        require(minors_test(g, strict=True), "R005_INDEFINITE_GRAM", str(vs))
    declared = set(cells)
    out = []
    for rec in _seq(payload["hinges"]):
        require(isinstance(rec, dict) and set(rec) == {"cells", "deficit", "hinge"}, "R_SCHEMA")
        hinge = [_nat(v) for v in _seq(rec["hinge"])]
        around = [tuple(_nat(v) for v in _seq(c)) for c in _seq(rec["cells"])]
        require(around and len(set(around)) == len(around) and len(set(hinge)) == len(hinge), "R_SCHEMA")
        for c in around:
            require(c in declared and set(hinge) <= set(c), "R005_INCIDENCE", str(c))
        for c in around:
            require(len(hinge) == len(c) - 2, "R005_HINGE_NOT_CODIM_TWO", str(c))
        require(all(len(c) == 3 for c in around), "R005_UNSUPPORTED_HINGE")
        total = Fraction(0)
        apex = hinge[0]
        for c in around:
            a, b = [v for v in c if v != apex]
            total += _angle(sq(apex, a), sq(apex, b), sq(a, b))
        deficit = 1 - total
        require(_rat(rec["deficit"]) == deficit, "R005_DEFICIT_MISMATCH",
                "declared %s, computed %s" % (rec["deficit"], deficit))
        out.append({"hinge": hinge, "deficit": deficit})
    return {"deficits": out}


# ------------------------------------------------------------------ payload builders
def frac_text(q: Fraction) -> str:
    return "%d/%d" % (q.numerator, q.denominator)


def payload_from(faces, squared, deficits=None) -> dict:
    """Triangle faces; every vertex of a face is a hinge whose cells are its faces."""
    verts = sorted({v for f in faces for v in f})
    edges = sorted({e for f in faces for e in itertools.combinations(sorted(f), 2)})
    cells = sorted(tuple(sorted(f)) for f in faces)
    hinges = []
    for v in verts:
        around = [list(c) for c in cells if v in c]
        d = deficits[v] if deficits is not None else None
        hinges.append({"hinge": [v], "cells": around, "deficit": frac_text(d) if d is not None else "0/1"})
    return {"vertices": verts, "cells": [list(c) for c in cells],
            "squared_lengths": [[a, b, frac_text(Fraction(squared(a, b)))] for a, b in edges],
            "hinges": hinges}


def star(k: int):
    """k unit equilateral triangles around apex 0; only the apex is a hinge."""
    faces = [(0, i, i % k + 1) if k > 1 else (0, 1, 2) for i in range(1, k + 1)]
    if k == 2:
        faces = [(0, 1, 2), (0, 2, 3)]
    p = payload_from(faces, lambda a, b: 1)
    p["hinges"] = [h for h in p["hinges"] if h["hinge"] == [0]]
    p["hinges"][0]["deficit"] = frac_text(Fraction(6 - k, 6))
    return p


def tetrahedron_faces():
    return list(itertools.combinations(range(4), 3))


def octahedron_faces():
    # poles 0, 5; equator 1..4
    eq = [1, 2, 3, 4]
    return [(0, eq[i], eq[(i + 1) % 4]) for i in range(4)] + [(5, eq[i], eq[(i + 1) % 4]) for i in range(4)]


def icosahedron_faces():
    up = [1 + i for i in range(5)]
    lo = [6 + i for i in range(5)]
    f = []
    for i in range(5):
        j = (i + 1) % 5
        f += [(0, up[i], up[j]), (11, lo[i], lo[j]), (up[i], up[j], lo[i]), (up[j], lo[i], lo[j])]
    return f


def platonic(faces, deficit: Fraction):
    verts = sorted({v for f in faces for v in f})
    return payload_from(faces, lambda a, b: 1, {v: deficit for v in verts})


def mixed_star():
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)]
    two = {(4, 5), (1, 5)}
    p = payload_from(faces, lambda a, b: 2 if (a, b) in two else 1)
    p["hinges"] = [h for h in p["hinges"] if h["hinge"] == [0]]
    p["hinges"][0]["deficit"] = "0/1"
    return p


def single_triangle(a: int, b: int, c: int, deficit: str):
    """One triangle 0, 1, 2 with squared sides |01| = a, |02| = b, |12| = c; apex 0 a hinge."""
    return {"vertices": [0, 1, 2], "cells": [[0, 1, 2]],
            "squared_lengths": [[0, 1, "%d/1" % a], [0, 2, "%d/1" % b], [1, 2, "%d/1" % c]],
            "hinges": [{"hinge": [0], "cells": [[0, 1, 2]], "deficit": deficit}]}


def obtuse_star():
    """Apex 0, rim 1..5; triangle (0, 1, 2) has |12|^2 = 3 (120 degrees at 0), the four others
    are unit equilateral."""
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)]
    p = payload_from(faces, lambda a, b: 3 if (a, b) == (1, 2) else 1)
    p["hinges"] = [h for h in p["hinges"] if h["hinge"] == [0]]
    p["hinges"][0]["deficit"] = "0/1"
    return p


OWN_NEGATIVE = {
    "cells": [[0, 1, 2, 3]],
    "hinges": [],
    "squared_lengths": [[0, 1, "9/1"], [0, 2, "1/1"], [0, 3, "9/1"], [1, 2, "2/1"],
                        [1, 3, "38/1"], [2, 3, "18/1"]],
    "vertices": [0, 1, 2, 3],
}


def equilateral_vertex_deficit(sixth_turn: int, k: int) -> int:
    """DiscreteGaussBonnet.lean: reggeVertexDeficit (6 * sixthTurn) (k * sixthTurn)."""
    return 6 * sixth_turn - k * sixth_turn


def euler(faces) -> int:
    verts = {v for f in faces for v in f}
    edges = {e for f in faces for e in itertools.combinations(sorted(f), 2)}
    return len(verts) - len(edges) + len(faces)


# ------------------------------------------------------------------ refusal controls
def refusal_controls():
    rows = []

    def attempt(name, code, p):
        try:
            decide(p)
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    attempt("own_negative_indefinite_gram", "R005_INDEFINITE_GRAM", OWN_NEGATIVE)
    p = star(5)
    p["squared_lengths"] = p["squared_lengths"][1:]
    attempt("missing_edge_length", "R005_INCOMPLETE_LENGTHS", p)
    p = star(5)
    p["squared_lengths"][0][2] = "0/1"
    attempt("zero_squared_length", "R005_NONPOSITIVE_LENGTH", p)
    p = star(5)
    p["hinges"][0]["cells"].append([1, 2, 3])
    attempt("undeclared_hinge_cell", "R005_INCIDENCE", p)
    p = star(5)
    p["hinges"] = [{"hinge": [0, 1], "cells": [[0, 1, 2]], "deficit": "0/1"}]
    attempt("edge_hinge_in_triangle", "R005_HINGE_NOT_CODIM_TWO", p)
    tet = {"vertices": [0, 1, 2, 3], "cells": [[0, 1, 2, 3]],
           "squared_lengths": [[a, b, "1/1"] for a, b in itertools.combinations(range(4), 2)],
           "hinges": [{"hinge": [0, 1], "cells": [[0, 1, 2, 3]], "deficit": "0/1"}]}
    attempt("edge_hinge_in_tetrahedron", "R005_UNSUPPORTED_HINGE", tet)
    irr = {"vertices": [0, 1, 2], "cells": [[0, 1, 2]],
           "squared_lengths": [[0, 1, "1/1"], [0, 2, "4/1"], [1, 2, "4/1"]],
           "hinges": [{"hinge": [0], "cells": [[0, 1, 2]], "deficit": "0/1"}]}
    attempt("irrational_angle_cos2_1_16", "R005_IRRATIONAL_ANGLE", irr)
    p = star(5)
    p["hinges"][0]["deficit"] = "0/1"
    attempt("five_triangles_declared_flat", "R005_DEFICIT_MISMATCH", p)
    p = star(5)
    p["squared_lengths"][0][2] = 1.0
    attempt("float_squared_length", "R_NOT_EXACT", p)
    p = star(5)
    p["is_flat"] = False
    attempt("verdict_named_field", "R_VERDICT_FIELD", p)
    p = star(5)
    p["note"] = "x"
    attempt("unknown_field", "R_SCHEMA", p)
    attempt("collinear_triangle_1_1_4", "R005_INDEFINITE_GRAM", single_triangle(1, 1, 4, "1/2"))
    attempt("star_5_accepted", None, star(5))
    return rows


# ------------------------------------------------------------------ computation
def compute() -> dict:
    derived, right = derived_turns()
    stars = {}
    for k in range(1, 8):
        d = decide(star(k))["deficits"][0]["deficit"]
        stars[str(k)] = {"deficit": frac_text(d),
                         "lean_sixth_turns": equilateral_vertex_deficit(1, k),
                         "agrees": d == Fraction(equilateral_vertex_deficit(1, k), 6)}
    plat = {}
    for name, faces, per in (("tetrahedron", tetrahedron_faces(), Fraction(1, 2)),
                             ("octahedron", octahedron_faces(), Fraction(1, 3)),
                             ("icosahedron", icosahedron_faces(), Fraction(1, 6))):
        res = decide(platonic(faces, per))["deficits"]
        total = sum(r["deficit"] for r in res)
        plat[name] = {"vertices": len(res), "total_deficit": frac_text(total), "euler": euler(faces)}
    lean_plat = [4 * equilateral_vertex_deficit(1, 3), 6 * equilateral_vertex_deficit(1, 4),
                 12 * equilateral_vertex_deficit(1, 5)]
    g = [[Fraction(9), Fraction(4), Fraction(-10)], [Fraction(4), Fraction(1), Fraction(-4)],
         [Fraction(-10), Fraction(-4), Fraction(9)]]
    trap = [[Fraction(0), 0, 0], [0, Fraction(2), 0], [0, 0, Fraction(-1)]]
    e3 = [0, 0, 1]
    trap_value = sum(e3[i] * trap[i][j] * e3[j] for i in range(3) for j in range(3))
    gb_text = LEAN_GB.read_text(encoding="utf-8")
    cq_text = LEAN_CQ.read_text(encoding="utf-8")
    return {
        "niven_table_agrees": derived == PORTED_TURNS,
        "right_angle": [frac_text(right[0]), frac_text(right[1])],
        "stars": stars,
        "platonic": plat,
        "lean_platonic_sixth_turns": lean_plat,
        "mixed_star_deficit": frac_text(decide(mixed_star())["deficits"][0]["deficit"]),
        "obtuse": {name: frac_text(decide(single_triangle(a, b, c, d))["deficits"][0]["deficit"])
                   for name, (a, b, c, d) in (("120", (1, 1, 3, "2/3")), ("135", (1, 2, 5, "5/8")),
                                              ("150", (1, 3, 7, "7/12")))},
        "obtuse_star_deficit": frac_text(decide(obtuse_star())["deficits"][0]["deficit"]),
        "own_negative": {"gram_det": frac_text(det(g)),
                         "minors": [frac_text(x) for x in leading_minors(g)]},
        "trap": {"minors": [frac_text(x) for x in leading_minors(trap)],
                 "nonstrict_admits": minors_test(trap, strict=False),
                 "strict_admits": minors_test(trap, strict=True),
                 "value_on_e3": int(trap_value)},
        "lean_names_present": all(n in gb_text for n in (
            "def equilateralVertexDeficit",
            "obl_r03_zero_cochain_curvature_with_positive_regge_deficit",
            "platonic_triangulated_gauss_bonnet")) and "theorem leading_minor_trap" in cq_text,
    }


EXPECTED = {
    "niven_table_agrees": True,
    "right_angle": ["0/1", "1/4"],
    "stars": {str(k): {"deficit": frac_text(Fraction(6 - k, 6)), "lean_sixth_turns": 6 - k,
                       "agrees": True} for k in range(1, 8)},
    "platonic": {"tetrahedron": {"vertices": 4, "total_deficit": "2/1", "euler": 2},
                 "octahedron": {"vertices": 6, "total_deficit": "2/1", "euler": 2},
                 "icosahedron": {"vertices": 12, "total_deficit": "2/1", "euler": 2}},
    "lean_platonic_sixth_turns": [12, 12, 12],
    "mixed_star_deficit": "0/1",
    "obtuse": {"120": "2/3", "135": "5/8", "150": "7/12"},
    "obtuse_star_deficit": "0/1",
    "own_negative": {"gram_det": "13/1", "minors": ["9/1", "-7/1", "13/1"]},
    "trap": {"minors": ["0/1", "0/1", "0/1"], "nonstrict_admits": True, "strict_admits": False,
             "value_on_e3": -1},
    "lean_names_present": True,
    "refusals_refused": 12,
}


def run_checks(expected=EXPECTED):
    try:
        got = compute()
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    mism = []
    for k, e in expected.items():
        if k != "refusals_refused" and got.get(k) != e:
            mism.append({"count": k, "got": got.get(k), "expected": e})
    rows = refusal_controls()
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

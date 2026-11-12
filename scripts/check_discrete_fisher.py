#!/usr/bin/env python3
"""Finite computation: a finite Fisher form on a closed ring of points, three ways to write it.

What is computed (exact fractions throughout, no floating point).
A ring is a table a_0 .. a_{N-1} of positive integers read cyclically; rho_k = a_k^2.
    G(a)      = sum_k (a_{k+1} - a_k)^2
    F_mid     = sum_k (rho_{k+1} - rho_k)^2 / ((a_k + a_{k+1}) / 2)^2
    F_forward = sum_k (rho_{k+1} - rho_k)^2 / rho_k
    F_mean    = sum_k (rho_{k+1} - rho_k)^2 / ((rho_k + rho_{k+1}) / 2)
    Lap(a)_j  = a_{j+1} + a_{j-1} - 2 a_j
 1. Ring step. For every ring with N = 3..6 and entries in 1..3, every j and every move e in
    a fixed list: G(a + e at j) - G(a) = -2 e Lap(a)_j + 2 e^2. This is the ring form of
    energy_bump in lean4/WitnessedDifference/DiscreteFisher.lean, which is stated for a chain.
 2. Three forms. On every such ring: F_mid = 4 G; F_forward - 4 G = sum (b - a)^3 (b + 3a) / a^2
    over neighbouring pairs (a, b); F_mean - 4 G = -2 sum (b - a)^4 / (a^2 + b^2). Counted:
    rings where the forward remainder is positive, negative, zero; rings where the mean
    remainder is positive (must be none).
 3. Flat rings. The rings where Lap(a)_j = 0 for every j are counted and compared with the
    constant rings.
 4. Exact first-order change in rho. Each form is a rational function of the entries of rho
    (F_mid through a = sqrt rho, taken on the table a). Its partial derivative in rho_j is
    computed exactly by carrying (value, first-order coefficient) pairs through +, -, *, /.
    Checked: d(4 G)/d rho_j = -4 Lap(a)_j / a_j on every ring. Reported: on how many (ring, j)
    the forward and mean forms give the same number, and whether they do on constant rings.
 5. One family. Rings a_k = M + s_k with s = (0, 1, 0, -1) and M = 10, 100, 1000: the
    difference between the forward form's first-order coefficient and -4 Lap(a)_j / a_j,
    divided by the latter, at j = 1, as an exact fraction for each M. Reported, and checked
    to shrink in absolute value along these three values. No limit is claimed.

Task, comparison class, cost measure of the one minimum (statement 3 with step 1). Task:
choose the entry a_j given its two neighbours. Comparison class: all rational moves e of
that one entry. Cost measure: G. By step 1 the cost changes by -2 e Lap(a)_j + 2 e^2, so the
entry is the least-cost choice exactly when Lap(a)_j = 0.

Negative cases, each must be refused: "the forward form equals 4 G on every ring"; "the
forward remainder has one sign"; "some ring that is not constant has Lap(a)_j = 0 for all j";
"the mean form exceeds 4 G on some ring"; "the ring step has a remainder beyond 2 e^2".

Source: new code for the slice "discrete Fisher form" of the study "Three action principles,
one witness?" (2026-11-12). Nothing is copied from a legacy repository. The form follows
L. Smolin, arXiv:1506.02938 v1, eq. (31), as recorded in docs/wdp_discrete_fisher.md.

Bound: N = 3..6, entries 1..3, moves e in MOVES; three rings of 4 points in step 5.
A pass shows only the counts printed, at these bounds.
"""
import argparse
import itertools
import json
import sys
from fractions import Fraction

MOVES = [Fraction(1), Fraction(-1), Fraction(2), Fraction(1, 2), Fraction(-3, 2)]
SIZES = [3, 4, 5, 6]
ENTRIES = [1, 2, 3]


class Jet:
    """A value with its first-order coefficient in one chosen variable; exact."""

    def __init__(self, value, slope=0):
        self.value = Fraction(value)
        self.slope = Fraction(slope)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Jet) else Jet(x)

    def __add__(self, other):
        other = Jet.lift(other)
        return Jet(self.value + other.value, self.slope + other.slope)

    __radd__ = __add__

    def __sub__(self, other):
        other = Jet.lift(other)
        return Jet(self.value - other.value, self.slope - other.slope)

    def __rsub__(self, other):
        return Jet.lift(other) - self

    def __mul__(self, other):
        other = Jet.lift(other)
        return Jet(self.value * other.value,
                   self.slope * other.value + self.value * other.slope)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Jet.lift(other)
        return Jet(self.value / other.value,
                   (self.slope * other.value - self.value * other.slope) / (other.value ** 2))


def lap(a, j):
    n = len(a)
    return a[(j + 1) % n] + a[(j - 1) % n] - 2 * a[j]


def energy(a):
    n = len(a)
    total = 0
    for k in range(n):
        d = a[(k + 1) % n] - a[k]
        total = total + d * d
    return total


def form_forward(rho):
    n = len(rho)
    total = 0
    for k in range(n):
        d = rho[(k + 1) % n] - rho[k]
        total = total + d * d / rho[k]
    return total


def form_mean(rho):
    n = len(rho)
    total = 0
    for k in range(n):
        d = rho[(k + 1) % n] - rho[k]
        total = total + 2 * (d * d) / (rho[k] + rho[(k + 1) % n])
    return total


def form_mid(a):
    n = len(a)
    total = 0
    for k in range(n):
        x, y = a[k], a[(k + 1) % n]
        d = y * y - x * x
        total = total + 4 * (d * d) / ((x + y) * (x + y))
    return total


def slope_in_rho(form, rho, j):
    """Exact partial derivative of a form of rho in rho_j."""
    jets = [Jet(r, 1 if k == j else 0) for k, r in enumerate(rho)]
    return form(jets).slope


def slope_of_energy_in_rho(a, j):
    """Exact partial derivative of 4 G(a) in rho_j = a_j^2: the slope in a_j divided by the
    slope of rho_j in a_j, both computed by Jet."""
    jets = [Jet(x, 1 if k == j else 0) for k, x in enumerate(a)]
    top = (4 * energy(jets)).slope
    bottom = (jets[j] * jets[j]).slope
    return top / bottom


def run():
    report = {"work_units": 0}
    ok = True
    step_cases = step_failures = 0
    rings = 0
    mid_failures = split_failures = 0
    forward = {"positive": 0, "negative": 0, "zero": 0}
    mean_positive = 0
    flat = constant = flat_not_constant = 0
    slope_cases = slope_failures = 0
    forward_same = mean_same = 0
    forward_differs_on_constant = mean_differs_on_constant = 0
    for n in SIZES:
        for table in itertools.product(ENTRIES, repeat=n):
            a = [Fraction(x) for x in table]
            rho = [x * x for x in a]
            rings += 1
            report["work_units"] += 1
            g = energy(a)
            for j in range(n):
                for e in MOVES:
                    moved = list(a)
                    moved[j] = moved[j] + e
                    step_cases += 1
                    if energy(moved) - g != -2 * e * lap(a, j) + 2 * e * e:
                        step_failures += 1
            pairs = [(a[k], a[(k + 1) % n]) for k in range(n)]
            f_fwd, f_mean = form_forward(rho), form_mean(rho)
            if form_mid(a) != 4 * g:
                mid_failures += 1
            rem_fwd = sum((y - x) ** 3 * (y + 3 * x) / (x * x) for x, y in pairs)
            rem_mean = -2 * sum((y - x) ** 4 / (x * x + y * y) for x, y in pairs)
            if f_fwd - 4 * g != rem_fwd or f_mean - 4 * g != rem_mean:
                split_failures += 1
            forward["positive" if rem_fwd > 0 else "negative" if rem_fwd < 0 else "zero"] += 1
            mean_positive += rem_mean > 0
            is_flat = all(lap(a, j) == 0 for j in range(n))
            is_constant = len(set(table)) == 1
            flat += is_flat
            constant += is_constant
            flat_not_constant += is_flat and not is_constant
            for j in range(n):
                target = -4 * lap(a, j) / a[j]
                slope_cases += 1
                if slope_of_energy_in_rho(a, j) != target:
                    slope_failures += 1
                same_fwd = slope_in_rho(form_forward, rho, j) == target
                same_mean = slope_in_rho(form_mean, rho, j) == target
                forward_same += same_fwd
                mean_same += same_mean
                if is_constant:
                    forward_differs_on_constant += not same_fwd
                    mean_differs_on_constant += not same_mean

    family = {}
    previous = None
    shrinking = True
    for m in (10, 100, 1000):
        a = [Fraction(m + s) for s in (0, 1, 0, -1)]
        rho = [x * x for x in a]
        target = -4 * lap(a, 1) / a[1]
        ratio = (slope_in_rho(form_forward, rho, 1) - target) / target
        family[str(m)] = str(ratio)
        if previous is not None and not abs(ratio) < abs(previous):
            shrinking = False
        previous = ratio

    report.update({
        "rings": rings,
        "ring_step_cases": step_cases,
        "ring_step_failures": step_failures,
        "mid_form_differs_from_4G": mid_failures,
        "remainder_formula_failures": split_failures,
        "forward_remainder_sign_counts": forward,
        "mean_remainder_positive": mean_positive,
        "flat_rings": flat,
        "constant_rings": constant,
        "flat_rings_not_constant": flat_not_constant,
        "slope_cases": slope_cases,
        "energy_slope_failures": slope_failures,
        "forward_slope_equals_target": forward_same,
        "mean_slope_equals_target": mean_same,
        "forward_slope_differs_on_constant_rings": forward_differs_on_constant,
        "mean_slope_differs_on_constant_rings": mean_differs_on_constant,
        "family_relative_difference_at_j1": family,
        "family_shrinks_over_the_three_values": shrinking,
    })
    report["negative_cases"] = {
        "forward_equals_4G_on_every_ring":
            "REFUSED" if forward["positive"] + forward["negative"] > 0 else "NOT REFUSED",
        "forward_remainder_has_one_sign":
            "REFUSED" if forward["positive"] and forward["negative"] else "NOT REFUSED",
        "a_ring_that_is_not_constant_is_flat":
            "REFUSED" if flat_not_constant == 0 else "NOT REFUSED",
        "mean_form_exceeds_4G": "REFUSED" if mean_positive == 0 else "NOT REFUSED",
        "ring_step_has_a_further_remainder":
            "REFUSED" if step_failures == 0 else "NOT REFUSED",
    }
    if (step_failures or mid_failures or split_failures or slope_failures
            or forward_differs_on_constant or mean_differs_on_constant or not shrinking
            or flat != constant or "NOT REFUSED" in report["negative_cases"].values()):
        ok = False
    report["verdict"] = "PASS" if ok else "FAIL"
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", help="write the JSON report to this path")
    args = parser.parse_args()
    report = run()
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text + "\n")
    print(text)
    return 0 if report["verdict"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())

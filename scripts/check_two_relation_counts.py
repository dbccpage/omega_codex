#!/usr/bin/env python3
"""Finite computation: orbit counts of two-relation states up to renaming the terms,
the comparison with the product of one-relation counts, the two-term round closed form
and the shortest-sequence count of one-term states.

What is computed. A state on n terms is a PAIR of n x n tables of non-negative integer
multiplicities (relation r and relation s; a multiset of atoms (relation, x, y), which is
the PairExcessCost carrier read up to List.Perm). Its total is the sum of all entries of
both tables, its size (round) is n + total. A permutation of the terms acts on both tables
at once, new(p x, p y) = e(x, y) (permute_table of scripts/check_pair_excess_counts.py,
imported, not edited). Results are counted up to renaming:
  (i)  by canonical representatives: joint_min(tables, n) returns the least tuple of
       tables over all n! permutations together with a permutation reaching it;
  (ii) by Burnside: the average over the n! permutations of the number of fixed states of
       each total (coefficient of a product of 1/(1 - x^L) over the cycles of the
       permutation on the 2 n^2 cells).
Both are compared at every (n, total) in the bound. Further: the one-relation counts (one
table, same renaming), their per-total convolution (the product count of two independent
relations) against the two-relation count; the closed form
[r=0] + [r>=1] r + [r>=2] (C(r+5,7) + [r even] C(r/2+2,3)) / 2 against the brute-force
number of results of round r with at most two terms; and the number of shortest change
sequences from the empty state to a one-term state with p atoms of r and q atoms of s,
counted by a layered path count over the four changes (add a term, add an atom between
present terms, remove an atom, identify two terms with the sum reading) against C(p+q, p).
The closed form counts results of round r with at most two terms: the empty state at r=0,
one-term states of total r-1 (that is r of them), two-term states of total r-2.

Source: H3V7N5QF at revision e38945d146faaa2c60dcae96cb6b6c6c5123bf38, paths
code/ninth/orbits.py, evidence/ninth/counts.csv, evidence/ninth/summary.json (read as
statements of what is counted and which numbers are reported; the code here is written
anew and does not read those files).

Bound: terms n <= 3 and total <= 6 for the two-relation and one-relation counts (so n = 0
only at total 0); rounds r <= 8 for the closed form (one-term totals <= 7, two-term totals
<= 6); one-term shortest sequences for p + q <= 3. Legacy tables go to total 10 and
n <= 5; the values beyond this bound are not recomputed.

Cost measure: permutations examined, n! per state in joint_min, summed over every state
examined in the canonical-representative counts (one- and two-relation). This is NOT a
bound on work: the real work per state is n! times the number of tables times the table
size (n^2), plus the Burnside series and the path counts, which are not counted here.

Replay. replay_joint(tables, n, representative, witness) accepts any witness permutation
that reproduces the representative and refuses a witness that does not; it also refuses a
representative that is not the least image (that check costs n! permutations per call).
Several witnesses can reach one representative when the pair has a symmetry.

A pass shows: at the stated bound the two counting methods agree on every (n, total), the
numbers equal the legacy numbers named in EXPECTED, the two-relation count differs from the
product exactly where EXPECTED says, the closed form equals the brute-force round count for
r <= 8, and the sequence counts equal the binomials for p + q <= 3.
A pass does not show: any statement beyond total 6 (or n > 3, rounds > 8, p + q > 3);
that the closed form holds for every r; that the counts are the minimum of anything; any
statement about the legacy code, which is not run.

Lean counterpart: lean4/WitnessedDifference/TwoRelationChangeCost.lean (DER-99, receipt
docs/wdp_two_relation_change_cost_verification.json) with the carrier of
lean4/WitnessedDifference/PairExcessCost.lean (DER-88). Those modules state costs of change
sequences (fewest_changes_size: the fewest changes to a well-formed state is its size), not
counts of orbits. This census uses the same states and the reading round = size, but no
theorem of the modules states a count that this script instantiates, so none is listed.
Differences: Lean compares states as lists at a fixed writing; here states are multisets up
to renaming of terms.

Arithmetic is int only. No floats, no random.
"""
from __future__ import annotations

import importlib.util
import itertools
import json
import sys
from collections import Counter
from math import comb, factorial
from pathlib import Path

LABEL = "FINITE_COMPUTATION"
BOUND = ("terms n<=3, total<=6 (orbit counts); rounds r<=8 (closed form, n<=2); "
         "one-term shortest sequences p+q<=3")
MAX_T = 6
MAX_N = 3
MAX_ROUND = 8
MAX_PQ = 3

_HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location(
    "check_pair_excess_counts", _HERE / "check_pair_excess_counts.py")
_pec = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_pec)
permute_table = _pec.permute_table

EXPECTED = {
    # two-relation results by total 0..6
    "two_n1": [1, 2, 3, 4, 5, 6, 7],
    "two_n2": [1, 4, 20, 60, 170, 396, 868],
    "two_n3": [1, 4, 34, 202, 1030, 4444, 16969],
    # one relation, by total 0..6
    "one_n1": [1, 1, 1, 1, 1, 1, 1],
    "one_n2": [1, 2, 6, 10, 19, 28, 44],
    "one_n3": [1, 2, 10, 31, 90, 222, 520],
    # product (convolution) of the one-relation counts, by total 0..6
    "product_n1": [1, 2, 3, 4, 5, 6, 7],
    "product_n2": [1, 4, 16, 44, 114, 252, 528],
    "product_n3": [1, 4, 24, 102, 404, 1424, 4689],
    # results of round 0..8 with at most two terms
    "rounds_le2_terms": [1, 1, 3, 7, 24, 65, 176, 403, 876],
    # shortest sequences to the one-term state (p, q), p+q<=3, listed by (p, q)
    "one_term_sequences": {"0,0": 1, "1,0": 1, "0,1": 1, "2,0": 1, "1,1": 2,
                           "0,2": 1, "3,0": 1, "2,1": 3, "1,2": 3, "0,3": 1},
    "two_exceeds_product_first_total": {"2": 2, "3": 2},
    "disagreements_canonical_vs_burnside": 0,
    "disagreements_closed_form": 0,
    "disagreements_two_term_count_formula": 0,
    "control_two_witnesses_accepted": True,
    "neg_wrong_witness_refused": True,
    "neg_wrong_representative_refused": True,
    "neg_nonminimal_representative_refused": True,
    "neg_wrong_closed_form_disagrees": True,
    "neg_product_is_not_count": True,
}


# ---------------------------------------------------------------- states and orbits

def compositions(total: int, parts: int):
    """All tuples of `parts` non-negative integers with the given sum."""
    if parts == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for rest in compositions(total - head, parts - 1):
            yield (head,) + rest


def states(n: int, total: int, relations: int):
    """All states: tuples of `relations` tables of n*n entries, entries summing to total."""
    cells = n * n
    for flat in compositions(total, relations * cells) if cells else (
            [()] if total == 0 else []):
        yield tuple(flat[i * cells:(i + 1) * cells] for i in range(relations))


def joint_min(tables: tuple, n: int):
    """Least tuple of tables over all n! permutations (applied to every table at once) and
    the first permutation reaching it."""
    best = None
    witness = None
    for p in itertools.permutations(range(n)):
        cand = tuple(permute_table(t, n, p) for t in tables)
        if best is None or cand < best:
            best, witness = cand, p
    return best, witness


def replay_joint(tables: tuple, n: int, representative: tuple, witness: tuple) -> bool:
    """Accept any witness that reproduces the representative, provided the representative
    is the least image. Refuse otherwise."""
    if sorted(witness) != list(range(n)):
        return False
    image = tuple(permute_table(t, n, tuple(witness)) for t in tables)
    if image != representative:
        return False
    for p in itertools.permutations(range(n)):
        if tuple(permute_table(t, n, p) for t in tables) < representative:
            return False
    return True


def canonical_counts(n: int, max_total: int, relations: int):
    """Orbit counts by total via joint_min; also the permutations examined and the number
    of states whose own tuple is its representative (an independent tally)."""
    counts, cost, fixed_reps = [], 0, []
    for t in range(max_total + 1):
        reps = set()
        selfmin = 0
        for st in states(n, t, relations):
            rep, wit = joint_min(st, n)
            cost += factorial(n)
            reps.add(rep)
            if rep == st:
                selfmin += 1
        counts.append(len(reps))
        fixed_reps.append(selfmin)
    return counts, cost, fixed_reps


def cycle_lengths(perm: tuple):
    seen, out = set(), []
    for i in range(len(perm)):
        if i not in seen:
            length, j = 0, i
            while j not in seen:
                seen.add(j)
                j = perm[j]
                length += 1
            out.append(length)
    return out


def burnside_counts(n: int, max_total: int, relations: int):
    """Average over permutations of the number of fixed states, by total."""
    acc = [0] * (max_total + 1)
    perms = list(itertools.permutations(range(n)))
    for p in perms:
        on_cells = tuple(p[x] * n + p[y] for x in range(n) for y in range(n))
        lengths = cycle_lengths(on_cells) * relations
        series = [1] + [0] * max_total
        for length in lengths:
            new = [0] * (max_total + 1)
            for i, a in enumerate(series):
                if a:
                    for k in range(0, max_total - i + 1, length):
                        new[i + k] += a
            series = new
        acc = [a + b for a, b in zip(acc, series)]
    nfact = len(perms)
    if any(a % nfact for a in acc):
        raise AssertionError("Burnside sum not divisible by n!")
    return [a // nfact for a in acc]


def convolve(a: list, b: list):
    return [sum(a[i] * b[t - i] for i in range(t + 1)) for t in range(len(a))]


# ---------------------------------------------------------------- closed forms

def two_term_count(t: int) -> int:
    fixed = comb(t // 2 + 3, 3) if t % 2 == 0 else 0
    return (comb(t + 7, 7) + fixed) // 2


def round_closed_form(r: int) -> int:
    out = 1 if r == 0 else 0
    if r >= 1:
        out += r
    if r >= 2:
        even = comb(r // 2 + 2, 3) if r % 2 == 0 else 0
        out += (comb(r + 5, 7) + even) // 2
    return out


def round_closed_form_wrong(r: int) -> int:
    """Negative case: drops the swap-fixed term."""
    out = 1 if r == 0 else 0
    if r >= 1:
        out += r
    if r >= 2:
        out += comb(r + 5, 7) // 2
    return out


# ---------------------------------------------------------------- shortest sequences

def _add_term(st):
    n, atoms = st
    return (n + 1, atoms)


def _neighbours(st):
    n, atoms = st
    yield (n + 1, atoms)
    for q in (0, 1):
        for x in range(n):
            for y in range(n):
                yield (n, tuple(sorted(atoms + ((q, x, y),))))
    for a in set(atoms):
        lst = list(atoms)
        lst.remove(a)
        yield (n, tuple(lst))
    for x in range(n):
        for y in range(x + 1, n):
            def mv(v):
                v = x if v == y else v
                return v - 1 if v > y else v
            yield (n - 1, tuple(sorted((q, mv(a), mv(b)) for q, a, b in atoms)))


def shortest_sequence_count(p: int, q: int) -> int:
    """Number of sequences of the shortest length from the empty state (0 terms, no atoms)
    to the one-term state with p atoms of r and q atoms of s; also checks no shorter
    sequence reaches it."""
    target = (1, tuple([(0, 0, 0)] * p + [(1, 0, 0)] * q))
    length = 1 + p + q
    layer = {(0, ()): 1}
    for k in range(length + 1):
        if k < length and target in layer:
            raise AssertionError("a shorter sequence exists")
        if k == length:
            return layer.get(target, 0)
        nxt = Counter()
        for st, w in layer.items():
            for nb in _neighbours(st):
                nxt[nb] += w
        layer = dict(nxt)
    return 0


# ---------------------------------------------------------------- controls

def symmetric_pair():
    """n=2 pair fixed by the swap of the terms: r = identity pattern, s = off-diagonal."""
    return ((1, 0, 0, 1), (0, 1, 1, 0))


def controls():
    tabs = symmetric_pair()
    rep, _ = joint_min(tabs, 2)
    both = replay_joint(tabs, 2, rep, (0, 1)) and replay_joint(tabs, 2, rep, (1, 0)) \
        and rep == tabs
    asym = ((1, 0, 0, 0), (0, 0, 0, 0))
    arep, awit = joint_min(asym, 2)
    # hand answer: swapping the terms moves the single atom to the other loop
    hand_ok = arep == ((0, 0, 0, 1), (0, 0, 0, 0)) and awit == (1, 0)
    wrong_wit = not replay_joint(asym, 2, arep, (0, 1))
    wrong_rep = not replay_joint(asym, 2, ((0, 0, 1, 1), (0, 0, 0, 0)), (1, 0))
    nonmin = not replay_joint(asym, 2, asym, (0, 1))
    return {
        "control_two_witnesses_accepted": bool(both and hand_ok and replay_joint(asym, 2, arep, awit)),
        "neg_wrong_witness_refused": wrong_wit,
        "neg_wrong_representative_refused": wrong_rep,
        "neg_nonminimal_representative_refused": nonmin,
    }


# ---------------------------------------------------------------- driver

def run_checks(expected=EXPECTED) -> dict:
    res = {}
    cost = 0
    disagree = 0
    for n in (1, 2, 3):
        for rel, name in ((2, "two"), (1, "one")):
            counts, c, selfmin = canonical_counts(n, MAX_T, rel)
            cost += c
            burn = burnside_counts(n, MAX_T, rel)
            disagree += sum(1 for a, b in zip(counts, burn) if a != b)
            disagree += sum(1 for a, b in zip(counts, selfmin) if a != b)
            res[f"{name}_n{n}"] = counts
    res["product_n1"] = convolve(res["one_n1"], res["one_n1"])
    res["product_n2"] = convolve(res["one_n2"], res["one_n2"])
    res["product_n3"] = convolve(res["one_n3"], res["one_n3"])
    first = {}
    for n in (2, 3):
        diffs = [t for t in range(MAX_T + 1) if res[f"two_n{n}"][t] != res[f"product_n{n}"][t]]
        first[str(n)] = diffs[0] if diffs else None
        if any(res[f"two_n{n}"][t] < res[f"product_n{n}"][t] for t in range(MAX_T + 1)):
            disagree += 1
    res["two_exceeds_product_first_total"] = first
    res["disagreements_canonical_vs_burnside"] = disagree

    # rounds with at most two terms: n=1 totals up to 7 (own run), n=2 totals up to 6
    one_term, c1, _ = canonical_counts(1, MAX_ROUND - 1, 2)
    cost += c1
    two_term = res["two_n2"]
    brute_rounds = []
    for r in range(MAX_ROUND + 1):
        v = 1 if r == 0 else 0
        if r >= 1:
            v += one_term[r - 1]
        if r >= 2:
            v += two_term[r - 2]
        brute_rounds.append(v)
    res["rounds_le2_terms"] = brute_rounds
    res["disagreements_closed_form"] = sum(
        1 for r in range(MAX_ROUND + 1) if round_closed_form(r) != brute_rounds[r])
    res["disagreements_two_term_count_formula"] = sum(
        1 for t in range(MAX_T + 1) if two_term_count(t) != two_term[t])
    wrong_dis = [r for r in range(MAX_ROUND + 1) if round_closed_form_wrong(r) != brute_rounds[r]]
    res["neg_wrong_closed_form_disagrees"] = 2 in wrong_dis
    res["neg_product_is_not_count"] = (res["two_n2"][2] != res["product_n2"][2]
                                       and (res["two_n2"][2], res["product_n2"][2]) == (20, 16))

    seqs = {}
    for p in range(MAX_PQ + 1):
        for q in range(MAX_PQ + 1 - p):
            seqs[f"{p},{q}"] = shortest_sequence_count(p, q)
    res["one_term_sequences"] = seqs
    res["one_term_sequences_binomial_disagreements"] = sum(
        1 for k, v in seqs.items() if v != comb(sum(map(int, k.split(","))), int(k.split(",")[0])))
    res.update(controls())

    mismatches = []
    for key, want in expected.items():
        if res.get(key) != want:
            mismatches.append(f"{key}: got {res.get(key)!r}, expected {want!r}")
    if res["one_term_sequences_binomial_disagreements"]:
        mismatches.append("one_term_sequences_binomial_disagreements: nonzero")
    out = dict(res)
    out.update({"ok": not mismatches, "mismatches": mismatches, "label": LABEL,
                "bound": BOUND, "cost": cost,
                "cost_measure": "permutations examined (n! per state), not a bound on work"})
    return out


def main(argv=None) -> int:
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print(f"{LABEL} at bound: {BOUND}")
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

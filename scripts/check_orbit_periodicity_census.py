#!/usr/bin/env python3
"""Finite computation: eventual periodicity of orbits of self-maps of a finite carrier, as a
bounded census (a recorded 192-run setting, and every total function on n points, n = 1..5).

What is computed.
- Census A (recorded setting). A carrier of 3 data and 3 operations, each a table on the
  carrier (the tables are embedded below as data). A deterministic program enables at most one
  operation at each datum, so there are (3 + 1)^3 = 64 programs; with each of the 3 starts that
  is 192 runs. The run semantics written here: at a datum with exactly one enabled operation the
  run fires it (moves to the table value and appends it to the tape, spending one fuel); at a
  datum with no enabled operation the run HALTS (the tape stops growing; the datum orbit stays
  at that datum); fuel 12 stops the run after 12 firings. For each run: the preperiod and
  period of the datum orbit, their sum checked to be at most 3, and the realised tape checked to
  repeat with that period from the preperiod on. The tape check has content only on a run whose
  tape is longer than preperiod + period (at least one index compared); on a run that halts
  early it compares no index and is empty. Both kinds of run are counted and reported.
- Census B (no legacy data). Every total function g on {0..n-1} for n = 1..5 (n^n functions),
  every start x < n: preperiod i and period k of the orbit x, g(x), g(g(x)), ...
- Both preperiod/period pairs are computed twice: by first-repeat detection with a visited
  map, and by a brute-force scan over all (i, k), k >= 1, for the least i and then the least k
  with state(i) = state(i + k). The number of disagreements is reported.
- Operation order. The three tables are listed in sorted order. The legacy runs use the index
  order (1,2,0), (0,0,0), (1,2,2). The census over all 64 programs does not depend on the
  labelling of the operations. The valid control (1,1,1) is the legacy "forever" program under
  the sorted labelling (legacy index 0 everywhere, which is table (1,2,0), is label 1 here).
- Negative cases: a claimed period halved on a named run is refused by the tape-repeat check;
  the claimed bound "preperiod + period <= n - 1" is refuted by the named n-cycle (task: find a
  repetition in the orbit of x under g; class: every g on [0,n) and every x < n, all admissible
  index pairs (i, k); cost: i + k; for the n-cycle from 0 every admissible pair (i, k) with
  i, k <= 2n is checked, not only the least one).

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/coherent_process_limits/limits.py, research/coherent_process_limits/CLAIMS.md,
research/coherent_process_limits/evidence/limits.json, research/represented_execution/control.py,
research/represented_execution/evidence/process.json. The code here is written anew from what
those files compute.

Bound: carrier size 3 with 3 operations and fuel 12 (192 runs) for census A; carrier sizes
n = 1..5 for census B (1 + 8 + 81 + 1024 + 15625 = 16739 runs).
Cost measure: runs examined (orbits computed), 192 + 16739 = 16931; this counts examined
instances, it is not a bound on the work of the two period computations.

A pass shows: at these bounds, every examined run has preperiod + period at most the carrier
size, no examined tape fails to repeat with the orbit period (the tape check has content on 104
of the 192 runs of census A and is empty on the 88 runs that halt early), the two period computations agree, and the
carrier-size bound n is attained (n-cycle for the sum, chain for the preperiod).
A pass does not show: any statement for larger carriers, other operation tables, other fuels,
or any physical or general claim; it is a finite computation. Legacy statements in the Lean
proof layer are not re-derived here.

Lean counterpart: WitnessedDifference.PrefixThreads (DAG node DER-126). The orbit there is
orbit g x 0 = x, orbit g x (t + 1) = g (orbit g x t), on values below n; the script uses the
same orbit. Instantiated: orbit_eventually_periodic (every examined run gives i + k <= n with
0 < k), cycle_period_sum_ge and cycle_period_sum_eq (the n-cycle attains i + k = n and nothing
lower is admissible), cycle_fixture_four (the 4-cycle orbit is t mod 4 for t < 8; checked
here for n = 4). Differences: the Lean works with any g on Nat that maps [0, n) into itself;
the script enumerates all such g on [0, n) for n <= 5, and in census A the map g sends a datum
to itself where no operation is enabled (the run halts there).

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
BOUND = ("census A: carrier 3, 3 operations, 64 programs x 3 starts = 192 runs at fuel 12; "
         "census B: all n^n functions on n points, n = 1..5, 16739 runs")
FUEL = 12
# Operation tables of the recorded setting (carrier {0,1,2}); read from
# research/represented_execution/evidence/process.json (19L57G1), key control_runs[].setting_json.ops.
# Listed in sorted order (as setting_json.ops). The legacy runs use the index order
# (1,2,0), (0,0,0), (1,2,2) (ops_in_index_order). The census over all programs does not depend on
# the labelling; the valid control (1,1,1) is the legacy "forever" program under this labelling.
OPS = ((0, 0, 0), (1, 2, 0), (1, 2, 2))
N_A = 3

EXPECTED = {
    "runs_A": 192,
    "largest_preperiod_A": 2,
    "largest_period_A": 3,
    "largest_sum_A": 3,
    "tape_repeat_failures_A": 0,
    "tape_checked_runs_A": 104,
    "tape_empty_runs_A": 88,
    "sum_exceeds_carrier_A": 0,
    "disagreements_A": 0,
    "runs_B_n1": 1, "runs_B_n2": 8, "runs_B_n3": 81, "runs_B_n4": 1024, "runs_B_n5": 15625,
    "largest_sum_B_n1": 1, "largest_sum_B_n2": 2, "largest_sum_B_n3": 3,
    "largest_sum_B_n4": 4, "largest_sum_B_n5": 5,
    "largest_preperiod_B_n5": 4,
    "largest_period_B_n5": 5,
    "disagreements_B": 0,
    "sum_exceeds_carrier_B": 0,
}


# ------------------------------------------------------------------ orbits (two ways)

def orbit_states(g, x, length):
    """x, g(x), ..., `length` entries (the Lean orbit g x 0..length-1)."""
    out = [x]
    while len(out) < length:
        out.append(g[out[-1]])
    return out


def period_by_visit_map(g, x):
    """(preperiod, period) by first repeat, using a map from state to first step."""
    first = {}
    s, t = x, 0
    while s not in first:
        first[s] = t
        s = g[s]
        t += 1
    return first[s], t - first[s]


def period_by_scan(g, x, n):
    """(preperiod, period): least i, then least k >= 1, with state(i) = state(i + k).
    Scans i in 0..n, k in 1..n over an explicit state list; no visit map."""
    st = orbit_states(g, x, 2 * n + 2)
    for i in range(n + 1):
        for k in range(1, n + 1):
            if st[i] == st[i + k]:
                return i, k
    raise AssertionError("no repeat found within the carrier: input is not a self-map")


def function_table(choice, ops):
    """g(x) = ops[choice[x]][x] where an operation is enabled, else x (halt = stay)."""
    return tuple(x if c < 0 else ops[c][x] for x, c in enumerate(choice))


def realised_tape(choice, ops, start, fuel):
    """Run: fire the enabled operation (at most one per datum), append the value; halt where
    none is enabled; stop after `fuel` firings."""
    tape = [start]
    x = start
    for _ in range(fuel):
        c = choice[x]
        if c < 0:
            break
        x = ops[c][x]
        tape.append(x)
    return tape


def tape_repeats(tape, pre, period):
    """tape[j] == tape[j - period] for every index j >= pre + period inside the tape."""
    return all(tape[j] == tape[j - period] for j in range(pre + period, len(tape)))


# ------------------------------------------------------------------ census A

def census_a(ops=OPS, n=N_A, fuel=FUEL):
    runs = 0
    maxpre = maxper = maxsum = 0
    tape_fail = over = disagree = checked = empty = 0
    first_period2 = None
    first_period3 = None
    for choice in itertools.product(range(-1, len(ops)), repeat=n):
        g = function_table(choice, ops)
        for start in range(n):
            runs += 1
            pre, per = period_by_visit_map(g, start)
            pre2, per2 = period_by_scan(g, start, n)
            if (pre, per) != (pre2, per2):
                disagree += 1
            if pre + per > n:
                over += 1
            tape = realised_tape(choice, ops, start, fuel)
            if len(tape) > pre + per:
                checked += 1
            else:
                empty += 1
            if not tape_repeats(tape, pre, per):
                tape_fail += 1
            maxpre, maxper, maxsum = max(maxpre, pre), max(maxper, per), max(maxsum, pre + per)
            if per == 2 and first_period2 is None:
                first_period2 = (choice, start)
            if per == 3 and first_period3 is None:
                first_period3 = (choice, start)
    return {"runs_A": runs, "largest_preperiod_A": maxpre, "largest_period_A": maxper,
            "largest_sum_A": maxsum, "tape_repeat_failures_A": tape_fail,
            "sum_exceeds_carrier_A": over, "disagreements_A": disagree,
            "tape_checked_runs_A": checked, "tape_empty_runs_A": empty,
            "named_period2_run": first_period2, "named_period3_run": first_period3}


# ------------------------------------------------------------------ census B

def census_b(max_n=5):
    out = {"disagreements_B": 0, "sum_exceeds_carrier_B": 0}
    for n in range(1, max_n + 1):
        runs = 0
        best = bestpre = bestper = 0
        for g in itertools.product(range(n), repeat=n):
            for x in range(n):
                runs += 1
                a = period_by_visit_map(g, x)
                b = period_by_scan(g, x, n)
                if a != b:
                    out["disagreements_B"] += 1
                if a[0] + a[1] > n:
                    out["sum_exceeds_carrier_B"] += 1
                best = max(best, a[0] + a[1])
                bestpre, bestper = max(bestpre, a[0]), max(bestper, a[1])
        out[f"runs_B_n{n}"] = runs
        out[f"largest_sum_B_n{n}"] = best
        if n == max_n:
            out[f"largest_preperiod_B_n{n}"] = bestpre
            out[f"largest_period_B_n{n}"] = bestper
    return out


def cycle_map(n):
    return tuple(0 if y + 1 == n else y + 1 for y in range(n))     # Lean cyc n


def chain_map(n):
    return tuple(min(y + 1, n - 1) for y in range(n))


def cycle_and_chain_attain(max_n=5):
    """The n-cycle from 0 has (0, n); the chain from 0 has (n - 1, 1); both sum to n.
    Also the 4-cycle orbit is t mod 4 for t < 8 (cycle_fixture_four)."""
    ok = True
    for n in range(1, max_n + 1):
        ok &= period_by_visit_map(cycle_map(n), 0) == (0, n)
        ok &= period_by_visit_map(chain_map(n), 0) == (n - 1, 1)
    ok &= orbit_states(cycle_map(4), 0, 8) == [t % 4 for t in range(8)]
    return ok


# ------------------------------------------------------------------ controls and negatives

def valid_control():
    """Program (1,1,1) (operation 1 enabled everywhere): datum orbit 0,1,2,0,... so by hand
    preperiod 0, period 3 and tape[t] = t mod 3. Verified by a direct comparison, not the helper."""
    choice = (1, 1, 1)
    g = function_table(choice, OPS)
    tape = realised_tape(choice, OPS, 0, FUEL)
    by_hand = [t % 3 for t in range(FUEL + 1)]
    return (period_by_visit_map(g, 0) == (0, 3) and period_by_scan(g, 0, 3) == (0, 3)
            and tape == by_hand)


def refused_halved_period(run):
    """Claim period/2 on a named run of period 2 or 3 (3 -> claim 1); the tape check must refuse."""
    if run is None:
        return False
    choice, start = run
    g = function_table(choice, OPS)
    pre, per = period_by_visit_map(g, start)
    claimed = per // 2
    if claimed < 1:
        return False
    tape = realised_tape(choice, OPS, start, FUEL)
    return tape_repeats(tape, pre, per) and not tape_repeats(tape, pre, claimed)


def admissible_pairs(g, x, n):
    """All (i, k), 0 <= i, 1 <= k, i, k <= 2n, with orbit(i + k + t) = orbit(i + t) for every
    t < 3n (a full window: the orbit is eventually periodic with period at most n)."""
    st = orbit_states(g, x, 2 * n + 2 * n + 3 * n + 1)
    return [(i, k) for i in range(2 * n + 1) for k in range(1, 2 * n + 1)
            if all(st[i + k + t] == st[i + t] for t in range(3 * n))]


def refuted_smaller_bound(max_n=5):
    """Task: find a repetition in the orbit of x under g; class: g = the n-cycle, x = 0, every
    admissible pair (i, k) with i, k <= 2n; cost: i + k. Every such pair has i + k >= n, so the
    claim 'i + k <= n - 1' is refuted for the n-cycle (n = 1..max_n); the least pair is (0, n)."""
    for n in range(1, max_n + 1):
        pairs = admissible_pairs(cycle_map(n), 0, n)
        if not pairs or min(i + k for i, k in pairs) != n or (0, n) not in pairs:
            return False
        if any(i + k < n for i, k in pairs):
            return False
    return True


# ------------------------------------------------------------------ driver

def run_checks(expected=EXPECTED):
    a = census_a()
    b = census_b()
    counts = {k: v for k, v in a.items() if not k.startswith("named_")}
    counts.update(b)
    mism = [{"count": k, "expected": expected[k], "got": counts.get(k)}
            for k in expected if counts.get(k) != expected[k]]
    checks = {
        "valid_control": valid_control(),
        "cycle_chain_attain": cycle_and_chain_attain(),
        "refused_halved_period_2": refused_halved_period(a["named_period2_run"]),
        "refused_halved_period_3": refused_halved_period(a["named_period3_run"]),
        "refuted_bound_n_minus_1": refuted_smaller_bound(),
    }
    for k, v in checks.items():
        if v is not True:
            mism.append({"count": k, "expected": True, "got": v})
    cost = a["runs_A"] + sum(b[f"runs_B_n{n}"] for n in range(1, 6))
    res = dict(counts)
    res.update({"checks": checks, "label": LABEL, "bound": BOUND, "cost": cost,
                "named_period2_run": a["named_period2_run"],
                "named_period3_run": a["named_period3_run"],
                "mismatches": mism, "ok": not mism})
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

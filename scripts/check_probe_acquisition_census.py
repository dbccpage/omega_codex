#!/usr/bin/env python3
"""Finite computation: worst-case equality-probe cost of acquiring a partition, for the
family of all partitions, the family "exactly N classes" and the family "at most N classes".

What is computed. An actor on n points is known only through equality probes: the probe
(i, j) answers whether the actor treats i and j as the same, and the actor's capability is
the partition of {0..n-1} it induces. A strategy is adaptive (the next probe is chosen from
the answers so far). A transcript ACQUIRES the actor within a family when at most one
partition of the family is consistent with the answers, so the answers fix the partition.
TASK: determine the partition. COMPARISON CLASS: all adaptive equality-probe strategies
(a probe whose answer the answers so far already decide is allowed but never helps).
COST MEASURE of the reported value: the number of probes in the worst case over the
actors of the family (the game value). For each n and each family the value is computed by
two code paths: (i) memoised minimax over bitmask sets of still-consistent partitions;
(ii) a recursion over explicit transcripts (partial answer tables) that recomputes the
consistent members from the partitions themselves, for n <= BOUND_PATH2. The script
reports every disagreement between the two paths. The independence is of the search: path
(ii) shares the partition generator partitions() with path (i), so an error in that
generator would affect both.

Reported tables: unpromised value against n(n-1)/2 (n <= 6); "exactly N classes" for all
1 <= N <= n <= 6, with the n = N diagonal (a one-member family, value 0) beside the
count N(N-1)/2 + (n-N)(N-1) that the legacy text promised; "at most N classes" for all
1 <= N <= n <= 6 as a FINITE OBSERVATION only (the general case is an open item in the
legacy claims list; no closed form is asserted here).

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/actor_institution/model.py, research/actor_institution/verify.py,
research/actor_institution/CLAIMS.md, research/actor_institution/RECEIPT.md,
research/actor_institution/input.json, research/actor_institution/tests/test_model.py.
The code here is written anew from what those files compute.

Bound: n <= 6 points (203 partitions at n = 6, 15 pairs) for path (i); n <= 5 for path (ii)
(52 partitions, 3^10 transcripts at most); negative cases at n <= 4.

Cost measure: distinct consistent-family states visited by path (i), summed
over all families and all n (reported as "cost"); path (ii) states are reported separately
as "cost_path2". Neither is a bound on any strategy's probe count.

A pass shows: at the bound, the exact game value of the family of all partitions equals
n(n-1)/2 for n = 1..6; the exactly-N value is 0 on the diagonal n = N, one partition in the family, which
differs from the promised count N(N-1)/2 for each N from 2 to 6 (the Lean module decides only
n = N = 2; the other cells are finite observations of this script); the stated values for the
other families, including that the at-most-N table equals N(N-1)/2 + (n-N)(N-1) in all 21
cells with n <= 6 (an observation at this bound, no closed form asserted); two code paths for the search agree for n <= 5; the negative cases are refused. The n = 3
negative case covers fixed (non-adaptive) probe orders only; adaptive strategies at n = 3
are covered by the game value 3 of path (i).
A pass does not show: any value for n >= 7; any closed form for the "at most N" or the
"exactly N, N < n" families; the statement for every n; anything about probe grammars other
than pair-equality probes.

Omega Lean module: lean4/WitnessedDifference/ProbeAcquisition.lean (node DER-122, receipt
docs/wdp_probe_acquisition_verification.json). Difference of objects: the module states
Sharp evaluators (a verdict function sharp for the actor on 0..n-1) computed by a rule from a
protocol's transcript, with actors any function Nat -> Nat; here the actor is its induced
partition and acquisition is "at most one partition of the family is consistent with the
transcript", the module's Fixes reading. The module carries the implication from an evaluator
to Fixes (acquires_implies_fixes); the converse, from fixing to an evaluator, is recorded there
as open. Instantiated: empty_transcript_fixes_nothing (acquires(2, all, []) is false);
uncovered_pair and lower_bound (a transcript shorter than the pair list leaves an unasked
pair, and the merge partition gives the same transcript, checked for fixed probe orders at
n = 3 and for the complete table minus one probe at n = 3, 4). Related, not instantiated
(they are about Sharp evaluators or about FamilyKnowledge.information): acquisition_cost_exact,
no_acquisition_in_fewer_steps, complete_table_acquires, fixed_family_cheap,
acquires_implies_fixes, promised_count_refuted, classes_two_iff. The values n(n-1)/2 agree
numerically with acquisition_cost_exact, and the n = N = 2 value 0 with promised_count_refuted.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
BOUND_PATH1 = 6
BOUND_PATH2 = 5
BOUND = ("n <= 6 points for the minimax over consistent-partition sets; n <= 5 for the "
         "transcript recursion; negative cases at n <= 4")


def partitions(n):
    """All set partitions of 0..n-1 as restricted growth strings (tuple of class labels)."""
    out = []

    def go(prefix, used):
        if len(prefix) == n:
            out.append(tuple(prefix))
            return
        for c in range(used + 1):
            go(prefix + [c], max(used, c + 1))

    go([], 0)
    return out


def pairs_of(n):
    return list(itertools.combinations(range(n), 2))


def class_count(p):
    return len(set(p))


def families(n):
    """Named families as lists of partition indices: 'all', ('eq', N), ('le', N)."""
    ps = partitions(n)
    fam = {"all": list(range(len(ps)))}
    for N in range(1, n + 1):
        fam[("eq", N)] = [i for i, p in enumerate(ps) if class_count(p) == N]
        fam[("le", N)] = [i for i, p in enumerate(ps) if class_count(p) <= N]
    return ps, fam


def promised_count(n, N):
    return N * (N - 1) // 2 + (n - N) * (N - 1)


# ---------------------------------------------------------------- path (i): bitmask minimax
def value_masks(n, members):
    """Game value for the family `members` (partition indices). Returns (value, states)."""
    ps = partitions(n)
    prs = pairs_of(n)
    same = []
    for (x, y) in prs:
        m = 0
        for i, p in enumerate(ps):
            if p[x] == p[y]:
                m |= 1 << i
        same.append(m)
    memo = {}

    def val(S):
        if S & (S - 1) == 0:
            return 0
        if S in memo:
            return memo[S]
        floor = (S.bit_count() - 1).bit_length()  # each probe splits into at most two parts
        best = None
        for m in same:
            a, b = S & m, S & ~m
            if a == 0 or b == 0:
                continue
            v = 1 + max(val(a), val(b))
            if best is None or v < best:
                best = v
                if best == floor:
                    break
        memo[S] = best
        return best

    start = 0
    for i in members:
        start |= 1 << i
    return val(start), len(memo)


# ---------------------------------------------------------------- path (ii): transcripts
def consistent_members(ps, members, transcript):
    """Members whose own equalities agree with every (pair, answer) entry."""
    return [i for i in members
            if all((ps[i][x] == ps[i][y]) == ans for (x, y), ans in transcript)]


def value_transcripts(n, members):
    """Game value by recursion on explicit transcripts. Returns (value, states)."""
    ps = partitions(n)
    prs = pairs_of(n)
    memo = {}

    def val(T):
        key = frozenset(T)
        if key in memo:
            return memo[key]
        cons = consistent_members(ps, members, T)
        if len(cons) <= 1:
            memo[key] = 0
            return 0
        asked = {pr for pr, _ in T}
        best = None
        for pr in prs:
            if pr in asked:
                continue
            outcomes = []
            for ans in (True, False):
                if consistent_members(ps, cons, [(pr, ans)]):
                    outcomes.append(ans)
            if len(outcomes) < 2:
                continue  # an already decided pair: no progress
            v = 1 + max(val(T + [(pr, a)]) for a in outcomes)
            if best is None or v < best:
                best = v
        memo[key] = best
        return best

    return val([]), len(memo)


# ---------------------------------------------------------------- acquisition / witnesses
def acquires(n, members, transcript):
    ps = partitions(n)
    return len(consistent_members(ps, members, transcript)) <= 1


def complete_table(n, partition):
    return [(pr, partition[pr[0]] == partition[pr[1]]) for pr in pairs_of(n)]


def verify_unacquired_witness(n, members, transcript, p, q):
    """Independent check: p and q are distinct partitions of the family, both agree with
    the transcript, so the transcript does not fix the partition."""
    ps = partitions(n)
    return (p != q and ps[p] != ps[q] and p in members and q in members
            and all((ps[i][x] == ps[i][y]) == a for i in (p, q) for (x, y), a in transcript))


def short_table_case(n):
    """All-apart answers on every pair but one: the missing pair leaves two partitions."""
    ps = partitions(n)
    prs = pairs_of(n)
    missing = prs[-1]
    transcript = [(pr, False) for pr in prs[:-1]]
    allp = list(range(len(ps)))
    cons = consistent_members(ps, allp, transcript)
    return missing, transcript, cons


def adversary_pair_for_order(n, order):
    """Strategy 'probe the pairs in `order`, then stop' run against the all-apart actor
    leaves some pair unasked when len(order) < n(n-1)/2; return (unasked pair, all-apart
    index, merged index) with the merge partition giving the same transcript."""
    ps = partitions(n)
    asked = set(order)
    free = [pr for pr in pairs_of(n) if pr not in asked]
    if not free:
        return None
    x, y = free[0]
    apart = ps.index(tuple(range(n)))
    merged = [z for z in range(n)]
    merged[y] = merged[x]
    # relabel to a restricted growth string
    lab, out = {}, []
    for c in merged:
        lab.setdefault(c, len(lab))
        out.append(lab[c])
    return (x, y), apart, ps.index(tuple(out))


# ---------------------------------------------------------------- the census
def census():
    res = {"unpromised": {}, "exactly": {}, "at_most": {}, "path2_disagreements": [],
           "path2_checked": 0}
    cost1 = cost2 = 0
    for n in range(1, BOUND_PATH1 + 1):
        ps, fam = families(n)
        for key, members in fam.items():
            v1, s1 = value_masks(n, members)
            cost1 += s1
            if n <= BOUND_PATH2:
                v2, s2 = value_transcripts(n, members)
                cost2 += s2
                res["path2_checked"] += 1
                if v1 != v2:
                    res["path2_disagreements"].append([n, str(key), v1, v2])
            if key == "all":
                res["unpromised"][str(n)] = v1
            else:
                kind, N = key
                tab = res["exactly"] if kind == "eq" else res["at_most"]
                tab["%d,%d" % (n, N)] = v1
    res["cost"] = cost1
    res["cost_path2"] = cost2
    return res


def negative_cases():
    """Each entry is (name, refused: bool). The script fails if any is not refused."""
    out = []
    # 1. transcript one probe short at n = 3 and n = 4 leaves two partitions: refused
    for n in (3, 4):
        missing, tr, cons = short_table_case(n)
        ps = partitions(n)
        allp = list(range(len(ps)))
        ok_refused = (not acquires(n, allp, tr)) and len(cons) == 2 and \
            verify_unacquired_witness(n, allp, tr, cons[0], cons[1])
        out.append(("short_table_n%d_missing_%d%d" % (n, missing[0], missing[1]), ok_refused))
        full = tr + [(missing, False)]
        out.append(("full_table_n%d_acquires" % n, acquires(n, allp, full)))
    # 2. strategies of cost < 3 at n = 3 (every ordered choice of up to 2 probes along the
    # all-apart run): the adversary exhibits two partitions with the same transcript
    prs = pairs_of(3)
    ps3 = partitions(3)
    allp = list(range(len(ps3)))
    refused_all = True
    count = 0
    for k in (0, 1, 2):
        for order in itertools.permutations(prs, k):
            pair, i_apart, i_merge = adversary_pair_for_order(3, order)
            tr_a = [(pr, ps3[i_apart][pr[0]] == ps3[i_apart][pr[1]]) for pr in order]
            tr_m = [(pr, ps3[i_merge][pr[0]] == ps3[i_merge][pr[1]]) for pr in order]
            same_tr = tr_a == tr_m
            differ = ps3[i_apart][pair[0]] != ps3[i_apart][pair[1]] and \
                ps3[i_merge][pair[0]] == ps3[i_merge][pair[1]]
            refused_all = refused_all and same_tr and differ and \
                verify_unacquired_witness(3, allp, tr_a, i_apart, i_merge)
            count += 1
    out.append(("n3_strategies_cost_below_3_all_%d_orders_refused" % count, refused_all))
    out.append(("n3_game_value_is_3_not_2", value_masks(3, allp)[0] == 3))
    # 3. the fixed two-member family {all apart, merge 0 1} needs one probe at n = 2 and 4
    for n in (2, 4):
        ps = partitions(n)
        apart = ps.index(tuple(range(n)))
        m = list(range(n))
        m[1] = 0
        lab, o = {}, []
        for c in m:
            lab.setdefault(c, len(lab))
            o.append(lab[c])
        two = [apart, ps.index(tuple(o))]
        v = value_masks(n, two)[0]
        # refuse "zero probes acquire it"; accept cost 1; refuse the n(n-1)/2 comparison at n=4
        out.append(("fixed_family_n%d_zero_probes_refused" % n,
                    v == 1 and not acquires(n, two, [])))
        out.append(("fixed_family_n%d_one_probe_acquires" % n,
                    acquires(n, two, [((0, 1), True)]) and acquires(n, two, [((0, 1), False)])))
        if n == 4:
            out.append(("fixed_family_n4_cheaper_than_all_partitions_6", v < n * (n - 1) // 2))
    # 4. the empty transcript fixes nothing at n = 2 (module fixture)
    out.append(("empty_transcript_n2_not_acquiring", not acquires(2, [0, 1], [])))
    # 5. the promised count is not met on the diagonal n = N = 2..6 (value 0, count > 0)
    diag = True
    for N in range(2, BOUND_PATH1 + 1):
        ps, fam = families(N)
        v = value_masks(N, fam[("eq", N)])[0]
        diag = diag and v == 0 and promised_count(N, N) == N * (N - 1) // 2 > v
    out.append(("diagonal_value_0_below_promised_count_N2_to_6", diag))
    return out


EXPECTED = {
    "unpromised": {"1": 0, "2": 1, "3": 3, "4": 6, "5": 10, "6": 15},
    "exactly": {
        "1,1": 0,
        "2,1": 0, "2,2": 0,
        "3,1": 0, "3,2": 2, "3,3": 0,
        "4,1": 0, "4,2": 3, "4,3": 5, "4,4": 0,
        "5,1": 0, "5,2": 4, "5,3": 7, "5,4": 9, "5,5": 0,
        "6,1": 0, "6,2": 5, "6,3": 9, "6,4": 12, "6,5": 14, "6,6": 0,
    },
    "at_most": {
        "1,1": 0,
        "2,1": 0, "2,2": 1,
        "3,1": 0, "3,2": 2, "3,3": 3,
        "4,1": 0, "4,2": 3, "4,3": 5, "4,4": 6,
        "5,1": 0, "5,2": 4, "5,3": 7, "5,4": 9, "5,5": 10,
        "6,1": 0, "6,2": 5, "6,3": 9, "6,4": 12, "6,5": 14, "6,6": 15,
    },
    "partition_counts": {"1": 1, "2": 2, "3": 5, "4": 15, "5": 52, "6": 203},
    "path2_disagreements": 0,
    "path2_checked": 35,
    "negative_refused": 13,
    "at_most_cells_equal_promised": 21,
    "cost": 320200,
    "cost_path2": 95571,
}


def run_checks(expected=EXPECTED):
    c = census()
    mism = []

    def cmp(name, got, exp):
        if got != exp:
            mism.append({"count": name, "got": got, "expected": exp})

    for tab in ("unpromised", "exactly", "at_most"):
        for k, e in expected[tab].items():
            cmp("%s[%s]" % (tab, k), c[tab].get(k), e)
        for k in c[tab]:
            if k not in expected[tab]:
                mism.append({"count": "%s[%s]" % (tab, k), "got": c[tab][k], "expected": None})
    pc = {str(n): len(partitions(n)) for n in range(1, BOUND_PATH1 + 1)}
    for k, e in expected["partition_counts"].items():
        cmp("partition_counts[%s]" % k, pc.get(k), e)
    cmp("path2_disagreements", len(c["path2_disagreements"]), expected["path2_disagreements"])
    cmp("path2_checked", c["path2_checked"], expected["path2_checked"])
    # criteria against the module and the legacy text
    for n in range(1, BOUND_PATH1 + 1):
        cmp("unpromised_vs_half_square[%d]" % n, c["unpromised"][str(n)], n * (n - 1) // 2)
    neg = negative_cases()
    not_refused = [name for name, ok in neg if not ok]
    for name in not_refused:
        mism.append({"count": "negative:" + name, "got": "not refused", "expected": "refused"})
    cmp("negative_refused", sum(1 for _, ok in neg if ok), expected["negative_refused"])
    # valid control: n = 3 all partitions, complete table acquires every member, value 3
    ps = partitions(3)
    allp = list(range(len(ps)))
    ctrl_ok = all(acquires(3, allp, complete_table(3, p)) for p in ps) and \
        value_masks(3, allp)[0] == 3
    if not ctrl_ok:
        mism.append({"count": "control_n3", "got": False, "expected": True})
    cmp("cost", c["cost"], expected["cost"])
    cmp("cost_path2", c["cost_path2"], expected["cost_path2"])
    cmp("at_most_cells_equal_promised",
        sum(1 for k, v in c["at_most"].items()
            if v == promised_count(*[int(t) for t in k.split(",")])),
        expected["at_most_cells_equal_promised"])
    # observation: where the legacy promised count differs from the computed values
    obs = {}
    for tab in ("exactly", "at_most"):
        obs[tab + "_differs_from_promised_count"] = sorted(
            k for k, v in c[tab].items()
            if v != promised_count(*[int(t) for t in k.split(",")]))
    return {
        "ok": not mism, "mismatches": mism, "label": LABEL, "bound": BOUND,
        "cost": c["cost"], "cost_path2": c["cost_path2"],
        "unpromised": c["unpromised"], "exactly": c["exactly"], "at_most": c["at_most"],
        "path2_disagreements": c["path2_disagreements"], "path2_checked": c["path2_checked"],
        "negative_refused": sum(1 for _, ok in neg if ok), "negative_total": len(neg),
        "observation": obs,
    }


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("%s bound: %s" % (LABEL, BOUND))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

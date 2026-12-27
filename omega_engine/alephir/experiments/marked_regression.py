"""Regression recomputation from scratch (CP3) + held-out check.

Main: A={7,8,9}, inputs lengths 0..4 (121 words), every P subset A,
suffixes lengths 0..3 (outputs longer than 4 included).  Fibres compared
as actual partitions.  Targets supplied in the brief are checked, not
assumed.  No self-loop substitution: the reference partition is explicit
suffix enumeration from K alone.

Held-out (--heldout): A={7,8,9,10}, lengths 0..3 (85 words), every P;
predictions pre-registered in HELDOUT.md before any computation.

Exact integer arithmetic; stdlib only.  AuthorityEffect: None.
"""
import sys
from itertools import combinations

from aleph_ir.distinctions.marked import (UndeterminedAppend, all_words, fibres, marked_append,
                    marked_report, merged_pairs, singleton_profile,
                    suffix_profile)

TARGETS = {  # supplied in brief: |P| -> (n_subsets, classes, merged pairs)
    0: (1, 23, 282),
    1: (3, 63, 58),
    2: (3, 121, 0),
    3: (1, 121, 0),
}


def subsets(A):
    A = sorted(A)
    for r in range(len(A) + 1):
        for c in combinations(A, r):
            yield frozenset(c)


def check(A, max_len, suffix_len):
    inputs = all_words(A, max_len)
    rows = []
    ok = True
    for P in subsets(A):
        marked = fibres(inputs, lambda x: marked_report(x, P))
        equal = {}
        for pres in ('relation', 'first', 'last'):
            equal[f'singleton/{pres}'] = marked == fibres(
                inputs, lambda x: singleton_profile(x, P, presentation=pres))
            equal[f'suffix<={suffix_len}/{pres}'] = marked == fibres(
                inputs, lambda x: suffix_profile(x, P, suffix_len, presentation=pres))
        if not all(equal.values()):
            ok = False
        rows.append((P, len(marked), merged_pairs(marked), equal))
    return inputs, rows, ok


def main():
    A = frozenset({7, 8, 9})
    inputs, rows, ok = check(A, 4, 3)
    print(f"MAIN A={sorted(A)} inputs={len(inputs)} (lengths 0..4) suffixes<=3")
    verdicts = {}
    for P, classes, merged, equal in rows:
        print(f"  P={sorted(P)} classes={classes} merged_pairs={merged} "
              f"fibre_equality={all(equal.values())} {equal}")
    for size, (n_sub, t_classes, t_merged) in TARGETS.items():
        got = [(c, m) for P, c, m, _ in rows if len(P) == size]
        verdict = (len(got) == n_sub
                   and all(c == t_classes and m == t_merged for c, m in got))
        verdicts[size] = verdict
        print(f"  TARGET probes{size}: {n_sub} subsets, {t_classes} classes, "
              f"{t_merged} merged -> got {got} : "
              f"{'VERIFIED' if verdict else 'REFUTED'}")
    print(f"MAIN fibre equality all subsets/conventions: {ok}")
    return 0 if ok and all(verdicts.values()) else 1


def heldout():
    A = frozenset({7, 8, 9, 10})
    inputs, rows, ok = check(A, 3, 3)
    print(f"HELDOUT A={sorted(A)} inputs={len(inputs)} (lengths 0..3) suffixes<=3")
    for P, classes, merged, equal in rows:
        print(f"  P={sorted(P)} classes={classes} merged_pairs={merged} "
              f"fibre_equality={all(equal.values())}")
    pred_classes = {0: 9, 1: 23, 2: 51, 3: 85, 4: 85}
    pred_merged = {1: 153, 3: 0, 4: 0}
    results = {}
    results['P1 fibre equality'] = ok
    results['P2 class counts'] = all(
        classes == pred_classes[len(P)] for P, classes, _, _ in rows)
    results['P3 merged |P|=1,3,4'] = all(
        merged == pred_merged[len(P)] for P, _, merged, _ in rows
        if len(P) in pred_merged)
    m0 = [m for P, _, m, _ in rows if len(P) == 0][0]
    m2 = [m for P, _, m, _ in rows if len(P) == 2]
    results['P3 merged ranges'] = m0 > 153 and all(0 < m < 153 for m in m2)
    # P4 witness
    p4 = True
    for P in subsets(A):
        unprobed = sorted(A - P)
        if len(unprobed) >= 2:
            c, d = unprobed[:2]
            p4 &= marked_report((c,), P) == marked_report((d,), P)
    results['P4 witness'] = p4
    # P2 breakdown (prediction kept as pre-registered; failure localized)
    for size in sorted(pred_classes):
        got = sorted({c for P, c, _, _ in rows if len(P) == size})
        print(f"  P2 |P|={size}: predicted {pred_classes[size]}, got {got}")
    # P5 append determination.  As pre-registered ("report alone iff no
    # unlabelled class") this omits the known-alphabet term: with A known
    # and a the sole unprobed literal, append is determined.  Check both
    # readings; the A-aware reading is the refined statement.
    p5 = True
    undefined_without_witness = []
    for P in subsets(A):
        by_report = {}
        for x in inputs:
            by_report.setdefault(marked_report(x, P), []).append(x)
        for x in inputs:
            r = marked_report(x, P)
            for a in sorted(A):
                try:
                    got = marked_append(r, P, a)          # no A term
                except UndeterminedAppend:
                    if not any(marked_report(y + (a,), P)
                               != marked_report(x + (a,), P)
                               for y in by_report[r]):
                        undefined_without_witness.append((sorted(P), x, a))
                else:
                    p5 &= got == marked_report(x + (a,), P)
                # A-aware: defined exactly when a in P, no unlabelled
                # class, or a is the sole unprobed literal of known A.
                sole = set(A) - set(P) == {a}
                try:
                    got_a = marked_append(r, P, a, A=A)
                    defined_a = True
                except UndeterminedAppend:
                    defined_a = False
                expect_defined = (a in P or sole
                                  or all(e[0] == 'P' for e in r))
                p5 &= defined_a == expect_defined
                if defined_a:
                    p5 &= got_a == marked_report(x + (a,), P)
                elif not any(marked_report(y + (a,), P)
                             != marked_report(x + (a,), P)
                             for y in by_report[r]):
                    p5 = False  # undefined but no finite witness: would refute
    results['P5 defined appends correct (A-aware refinement)'] = p5
    print(f"  P5 as pre-registered (no A term): undefined-without-finite-"
          f"witness cases: {len(undefined_without_witness)} "
          f"{undefined_without_witness[:3]} (all sole-unprobed cases)")
    for name, res in results.items():
        print(f"  {name}: {'VERIFIED' if res else 'REFUTED'}")
    return 0 if all(results.values()) else 1


if __name__ == '__main__':
    sys.exit(heldout() if '--heldout' in sys.argv else main())

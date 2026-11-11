#!/usr/bin/env python3
"""Brute-force replay of the retention (64 -> 19) and functional (32 -> 20) signature
censuses of lean4/WitnessedDifference/SignatureCensus.lean. Every figure is
FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795,
  code/rust/src/category_theory/finite_functional_classification.rs
  (`RetentionSignature::is_realizable`, `FunctionalSignature::is_realizable`, the two
  implication-countermodel functions).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
  code/rust/tests/core_category_theory/finite_functional_classification.rs (19 and 20
  realised, exhaustive necessity check over machines with at most three states).

Retention model: n >= 1 states, raw reports, recognized reports (refused unless they
factor through raw report equality), and one successor table per input. Signature
(N, V, O, T, K, A): two states; every input column a permutation; raw injective; two
different raw reports with one recognition; the behavioral quotient (Moore partition
refinement on recognized reports) has n classes; some input moves some state.
Functional model: presentation q, report s, context t (a total map on the states),
target b. Signature (F, P, S, C, B): s constant on q-fibres; q t-stable; s t-stable;
s = b; q not injective.

What is checked.
1. Necessity corroboration: every retention model with n <= 3, raw labels in range(n),
   recognized labels in {0, 1}, one input, and every functional model with n <= 3, all
   labels in range(n), has a signature accepted by the criterion.
2. Sufficiency by search, independent of the Lean tables: the accepted signatures are
   exactly those found by search over n <= 4 (retention) and n <= 3 (functional).
3. The Lean witness tables `rreports` and `fdata`, parsed from the match arms in
   lean4/WitnessedDifference/SignatureCensus.lean, with the `rsucc` and `fwit` rules,
   realise the signature they are built for.
4. Implication countermodels (the legacy checker): a literal implication fails exactly
   when an accepted signature satisfies the premises and refutes the conclusion.
5. Refusals: invalid models (non-factoring recognition, wrong lengths, out-of-range
   successor) and out-of-range literal indices raise ValueError.

Not checked: models with several inputs beyond the fixtures, infinite carriers, or
anything beyond these finite searches; the Lean module carries the general statements.

Usage: python3 scripts/check_signature_census.py [--json]
Exit status 0 exactly when every case passes.
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import sys
from pathlib import Path

RETENTION_FIELDS = ("N", "V", "O", "T", "K", "A")
FUNCTIONAL_FIELDS = ("F", "P", "S", "C", "B")


# ---------------------------------------------------------------- criteria
def rcrit(sig):
    n, v, o, t, k, a = sig
    if not n:
        return v and o and not t and k and not a
    if o and not t and not k:
        return False
    return a or (v and k == (o and not t))


def fcrit(sig):
    f, p, s, _c, b = sig
    return (b or f) and not (f and p and not s)


ALL_R = [tuple(bits) for bits in itertools.product((False, True), repeat=6)]
ALL_F = [tuple(bits) for bits in itertools.product((False, True), repeat=5)]


# ---------------------------------------------------------------- retention models
def _check_int_list(xs, name):
    if not isinstance(xs, (list, tuple)) or any(type(x) is not int or x < 0 for x in xs):
        raise ValueError(f"{name} must be a list of non-negative ints")


def behavioral_classes(recognized, columns):
    """Number of classes of the coarsest partition refining recognized reports and
    preserved by every successor column (Moore minimisation)."""
    n = len(recognized)
    block = list(recognized)
    while True:
        keys = [(block[x],) + tuple(block[col[x]] for col in columns) for x in range(n)]
        index = {}
        new = [index.setdefault(key, len(index)) for key in keys]
        if len(index) == len(set(block)):
            return len(index)
        block = new


def retention_signature(raw, recognized, columns):
    _check_int_list(raw, "raw")
    _check_int_list(recognized, "recognized")
    n = len(raw)
    if n == 0 or len(recognized) != n:
        raise ValueError("raw and recognized must have the same positive length")
    factor = {}
    for r, s in zip(raw, recognized):
        if factor.setdefault(r, s) != s:
            raise ValueError("recognized report does not factor through raw report")
    for col in columns:
        _check_int_list(col, "successor")
        if len(col) != n or any(y >= n for y in col):
            raise ValueError("successor column must be a total map on the states")
    tolerance = len(set(raw)) != len(set(recognized))
    return (
        n > 1,
        all(len(set(col)) == n for col in columns),
        len(set(raw)) == n,
        tolerance,
        behavioral_classes(recognized, columns) == n,
        any(col[x] != x for col in columns for x in range(n)),
    )


def retention_models(n, raw_labels, rec_labels):
    for raw in itertools.product(range(raw_labels), repeat=n):
        values = sorted(set(raw))
        for rmap in itertools.product(range(rec_labels), repeat=len(values)):
            lookup = dict(zip(values, rmap))
            recognized = [lookup[r] for r in raw]
            for succ in itertools.product(range(n), repeat=n):
                yield list(raw), recognized, [list(succ)]


# ---------------------------------------------------------------- functional models
def functional_signature(q, s, t, b):
    for xs, name in ((q, "q"), (s, "s"), (t, "t"), (b, "b")):
        _check_int_list(xs, name)
    n = len(q)
    if n == 0 or len(s) != n or len(t) != n or len(b) != n or any(y >= n for y in t):
        raise ValueError("functional model needs equal positive lengths and total t")
    factor = {}
    linked = True
    for qx, sx in zip(q, s):
        if factor.setdefault(qx, sx) != sx:
            linked = False
    return (
        linked,
        all(q[x] == q[t[x]] for x in range(n)),
        all(s[x] == s[t[x]] for x in range(n)),
        list(s) == list(b),
        len(set(q)) < n,
    )


def functional_models(n):
    labels = range(n)
    for q in itertools.product(labels, repeat=n):
        for s in itertools.product(labels, repeat=n):
            for t in itertools.product(range(n), repeat=n):
                yield list(q), list(s), list(t), list(s)
                bad = list(s)
                bad[0] += 1
                yield list(q), list(s), list(t), bad


# ---------------------------------------------------------------- Lean witness tables
LEAN_SOURCE = Path(__file__).resolve().parents[1] / "lean4/WitnessedDifference/SignatureCensus.lean"
ARM = re.compile(r"^\s*\|\s*([a-z_, ]+?)\s*=>\s*\(\[([0-9, ]*)\],\s*\[([0-9, ]*)\]\)\s*$")


def _nums(text):
    return [int(x) for x in text.replace(" ", "").split(",") if x]


def parse_lean_table(name, source=None):
    """Match arms of `def <name>` in the Lean module, in source order, as
    (patterns, (first list, second list)); a pattern is True, False or None for `_`."""
    text = source if source is not None else LEAN_SOURCE.read_text(encoding="utf-8")
    lines = text.split("\n")
    try:
        i = next(k for k, row in enumerate(lines) if row.startswith(f"def {name} "))
    except StopIteration:
        raise ValueError(f"def {name} not found in the Lean source")
    arms = []
    for row in lines[i + 1:]:
        if not row.strip():
            break
        m = ARM.match(row)
        if not m:
            continue
        pats = tuple({"true": True, "false": False, "_": None}[w.strip()]
                     for w in m.group(1).split(","))
        arms.append((pats, (_nums(m.group(2)), _nums(m.group(3)))))
    if not arms:
        raise ValueError(f"no match arms parsed for {name}")
    return arms


def lookup(arms, key):
    for pats, value in arms:
        if len(pats) == len(key) and all(p is None or p == k for p, k in zip(pats, key)):
            return value
    raise ValueError("no arm matches " + str(key))


# Lean lines whose rule the Python functions below restate; each must occur once.
LEAN_RULES = (
    "if !A then x else if V then (x + 1) % n else if K then min (x + 1) (n - 1) else 0",
    "else ⟨1, [0], [0], [0]⟩",
    "let p := rreports b.O b.T b.K",
    "let q := if b.B then [0, 0, 1] else [0, 1]",
    "let d := fdata b.F b.P b.S b.B",
    "| r :: rs => (if b.C then r else r + 1) :: rs",
    "fun _ x => ⟨m.succ.getD x.val 0 % m.n, Nat.mod_lt _ x.pos⟩",
    "def RWit.recog (m : RWit) : Nat → Nat := fun r => m.rmap.getD r 0",
)


def lean_rwit(sig, source=None):
    """Witness of `rwit`: reports parsed from `rreports` (match on K, O, T), successor by
    the `rsucc` rule (identity, cycle, saturating step, constant 0)."""
    n_, v, o, t, k, a = sig
    if not n_:
        return [0], [0], [[0]]
    raw, rmap = lookup(parse_lean_table("rreports", source), (k, o, t))
    n = len(raw)

    def succ(x):
        if not a:
            return x
        if v:
            return (x + 1) % n
        if k:
            return min(x + 1, n - 1)
        return 0

    recognized = [rmap[r] if r < len(rmap) else 0 for r in raw]
    return raw, recognized, [[succ(x) for x in range(n)]]


def lean_fwit(sig, source=None):
    """Witness of `fwit`: report and context parsed from `fdata` (match on B, F, P, S)."""
    f, p, s_, c, b = sig
    q = [0, 0, 1] if b else [0, 1]
    s, t = lookup(parse_lean_table("fdata", source), (b, f, p, s_))
    target = list(s)
    if not c:
        target[0] += 1
    # the Lean witness reads t mod n
    return q, list(s), [x % len(q) for x in t], target


# ---------------------------------------------------------------- implication checker
def implication_countermodel(kind, premises, conclusion):
    """Return an accepted signature satisfying every premise literal (index, value)
    and refuting the conclusion literal, or None when the implication holds on the
    whole class (also when the premises contradict each other)."""
    width, universe, crit = (6, ALL_R, rcrit) if kind == "retention" else (5, ALL_F, fcrit)
    for index, value in list(premises) + [conclusion]:
        if type(index) is not int or not 0 <= index < width or type(value) is not bool:
            raise ValueError("literal index out of range")
    ci, cv = conclusion
    for sig in universe:
        if sig[ci] != cv and all(sig[i] == v for i, v in premises) and crit(sig):
            return sig
    return None


# ---------------------------------------------------------------- searches
def search_retention():
    """(signatures seen with n <= 3, signatures seen with n <= 4, models whose signature
    the criterion rejects). The n = 4 pass stops once every accepted tuple is seen."""
    accepted = {sig for sig in ALL_R if rcrit(sig)}
    seen_small, bad = set(), []
    for n in range(1, 4):
        for raw, rec, cols in retention_models(n, n, 2):
            sig = retention_signature(raw, rec, cols)
            seen_small.add(sig)
            if not rcrit(sig):
                bad.append((raw, rec, cols))
    seen = set(seen_small)
    missing = accepted - seen
    for raw, rec, cols in retention_models(4, 4, 2):
        if not missing:
            break
        sig = retention_signature(raw, rec, cols)
        if not rcrit(sig):
            bad.append((raw, rec, cols))
        seen.add(sig)
        missing.discard(sig)
    return seen_small, seen, bad


def search_functional():
    """(signatures seen with n <= 3, models whose signature the criterion rejects)."""
    seen, bad = set(), []
    for n in range(1, 4):
        for q, s, t, b in functional_models(n):
            sig = functional_signature(q, s, t, b)
            seen.add(sig)
            if not fcrit(sig):
                bad.append((q, s, t, b))
    return seen, bad


# ---------------------------------------------------------------- cases
def _case(name, ok, detail):
    return {"case": name, "ok": bool(ok), "detail": detail}


def run_cases():
    res = []
    accepted_r = {sig for sig in ALL_R if rcrit(sig)}
    accepted_f = {sig for sig in ALL_F if fcrit(sig)}
    res.append(_case("retention_count", len(accepted_r) == 19,
                     f"{len(accepted_r)} of {len(ALL_R)} accepted"))
    res.append(_case("functional_count", len(accepted_f) == 20,
                     f"{len(accepted_f)} of {len(ALL_F)} accepted"))

    # necessity corroboration and search, retention
    seen_small, seen, bad = search_retention()
    res.append(_case("retention_necessity_n_le_3", not bad and seen_small <= accepted_r,
                     f"{len(seen_small)} signatures seen, {len(bad)} rejected models"))
    res.append(_case("retention_search_n_le_4", seen == accepted_r and not bad,
                     f"found {len(seen & accepted_r)} of 19; needing 4 states: "
                     f"{sorted(''.join('1' if b else '0' for b in s) for s in accepted_r - seen_small)}"))

    # necessity and search, functional
    seen_f, bad_f = search_functional()
    res.append(_case("functional_necessity_and_search_n_le_3",
                     seen_f == accepted_f and not bad_f,
                     f"{len(seen_f)} signatures seen, {len(bad_f)} rejected models"))

    # Lean witness tables
    wrong = [sig for sig in accepted_r
             if retention_signature(*lean_rwit(sig)) != sig or len(lean_rwit(sig)[0]) > 4]
    res.append(_case("lean_retention_witnesses", not wrong, f"{len(wrong)} mismatches"))
    wrong_f = [sig for sig in accepted_f
               if functional_signature(*lean_fwit(sig)) != sig or len(lean_fwit(sig)[0]) > 3]
    res.append(_case("lean_functional_witnesses", not wrong_f, f"{len(wrong_f)} mismatches"))

    # the hand-written rules mirror these exact Lean lines
    text = LEAN_SOURCE.read_text(encoding="utf-8")
    rules = LEAN_RULES
    absent = [r for r in rules if text.count(r) != 1]
    arms = (len(parse_lean_table("rreports")), len(parse_lean_table("fdata")))
    res.append(_case("lean_rules_and_tables_parsed", not absent and arms == (8, 10),
                     f"arms parsed {arms}, rule lines absent {absent}"))

    # multi-input fixture: two inputs, one a swap, one the identity, report injective
    sig2 = retention_signature([0, 1], [0, 1], [[1, 0], [0, 1]])
    res.append(_case("two_input_fixture", sig2 == (True, True, True, False, True, True)
                     and rcrit(sig2), str(sig2)))

    # implication checker cases (legacy test literals)
    c1 = implication_countermodel("retention", [(1, True)], (2, True))
    c2 = implication_countermodel("retention", [(2, True), (3, False)], (4, True))
    c3 = implication_countermodel("functional", [(1, True)], (2, True))
    c4 = implication_countermodel("functional", [(0, True), (1, True)], (2, True))
    c5 = implication_countermodel("functional", [(0, True), (0, False)], (3, True))
    ok_imp = (c1 is not None and c1[1] and not c1[2] and c2 is None
              and c3 is not None and c3[1] and not c3[2] and not c3[0]
              and c4 is None and c5 is None)
    res.append(_case("implication_countermodels", ok_imp, str([c1, c2, c3, c4, c5])))

    # refusals
    refusals = [
        lambda: retention_signature([0, 0], [0, 1], [[0, 1]]),      # recognition not a factor
        lambda: retention_signature([0, 1], [0], [[0, 1]]),         # length mismatch
        lambda: retention_signature([0, 1], [0, 1], [[0, 2]]),      # successor out of range
        lambda: retention_signature([], [], []),                    # empty carrier
        lambda: functional_signature([0], [0], [1], [0]),           # context out of range
        lambda: functional_signature([0], [], [0], [0]),            # length mismatch
        lambda: retention_signature([0, 1.0], [0, 1], [[0, 1]]),    # non-int label
        lambda: implication_countermodel("retention", [], (6, True)),
        lambda: implication_countermodel("functional", [(5, False)], (0, True)),
    ]
    refused = 0
    for fn in refusals:
        try:
            fn()
        except ValueError:
            refused += 1
    res.append(_case("refusals", refused == len(refusals),
                     f"{refused} of {len(refusals)} refused"))

    # negative controls: a mutated criterion is caught by the search
    loose = {sig for sig in ALL_R if sig[0] and rcrit(sig)} | {sig for sig in ALL_R if not sig[0]}
    res.append(_case("negative_loose_retention_criterion_detected",
                     loose != seen, f"loose accepts {len(loose)}, search finds {len(seen)}"))
    tight = {sig for sig in ALL_F if sig[0] and fcrit(sig)}
    res.append(_case("negative_tight_functional_criterion_detected",
                     tight != seen_f, f"tight accepts {len(tight)}, search finds {len(seen_f)}"))
    return res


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
            print(("PASS " if r["ok"] else "FAIL ") + r["case"] + ": " + r["detail"])
        print("FINITE_COMPUTATION " + ("OK" if good else "FAILED"))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())

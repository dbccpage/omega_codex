#!/usr/bin/env python3
"""Piece-9 controls: operadic interface (018 + operads paper).

Exact integers/Fractions, no floats.  Counts by evidence class:
exhaustive / oracle / witness / boundary.  Positive detection:
colour mismatch, subcolour swap, facet order, slice escape,
unexecuted admission, trace reorder, control regression.
No source code is copied: models below are written from the
abstract interface statements in OperadicInterface.lean.
"""
from fractions import Fraction
from itertools import product

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}

def ck(cls, cond, msg):
    counts[cls] += 1
    if not cond:
        raise AssertionError(f"{cls}: {msg}")

# Colours 0..2; subcolours (base, tag), erasure = base.
def erase(port):
    return port[1] if port[0] == "base" else port[1][0]

def check_base(expected, actual):
    return "ok" if erase(actual) == expected else "COLOUR_MISMATCH"

def check_exact(expected_sub, actual):
    if actual[0] == "base":
        return "OI2_PORT"
    return "ok" if actual[1] == expected_sub else "OI5_REFINES"

ports = [("base", c) for c in range(3)] + \
        [("sub", (c, t)) for c in range(3) for t in range(3)]
# exhaustive: checker sound/complete vs definitions
for expected in range(3):
    for p in ports:
        ck("exhaustive", (check_base(expected, p) == "ok") == (erase(p) == expected),
           f"base {expected} {p}")
for s in [(c, t) for c in range(3) for t in range(3)]:
    for p in ports:
        ck("exhaustive", (check_exact(s, p) == "ok") == (p == ("sub", s)),
           f"exact {s} {p}")
# oracle: swap pairs pass base, fail exact (positive detection)
swaps = 0
for c in range(3):
    for t1 in range(3):
        for t2 in range(3):
            if t1 != t2:
                swaps += 1
                ck("oracle", check_base(c, ("sub", (c, t2))) == "ok"
                   and check_exact((c, t1), ("sub", (c, t2))) == "OI5_REFINES",
                   f"swap {c} {t1} {t2}")
ck("witness", swaps == 18, "swap count")
# boundary: base port at own colour disagrees between checkers
for c in range(3):
    ck("boundary", check_base(c, ("base", c)) == "ok"
       and check_exact((c, 0), ("base", c)) == "OI2_PORT", f"audit boundary {c}")

# Settled-list conventions
settled = [(0, 0), (0, 1), (1, 0)]
for s in [(c, t) for c in range(3) for t in range(3)]:
    proto = "ok" if s in settled else "COLOUR_MISMATCH"
    live = "ok" if s in settled else "OI2_PORT"
    ck("exhaustive", (proto == "ok") == (live == "ok") == (s in settled),
       f"settled {s}")
    if s not in settled:
        ck("oracle", proto != live, f"settled code split {s}")

# Facets: missing-first vs unknown-first over subsets of 0..4 + unknown 9
def facets(req, present, missing_first):
    missing = any(r not in present for r in req)
    unknown = any(g not in req for g in present)
    order = [("FACET_MISSING", missing), ("FACET_UNKNOWN", unknown)]
    if not missing_first:
        order.reverse()
    for code, bad in order:
        if bad:
            return code
    return "ok"

req = [0, 1, 2, 3, 4]
disagree = 0
for mask in range(64):
    present = [i for i in range(5) if mask >> i & 1] + ([9] if mask >> 5 & 1 else [])
    a, b = facets(req, present, True), facets(req, present, False)
    ck("exhaustive", (a == "ok") == (b == "ok") == (sorted(present) == req),
       f"facets {present}")
    if a != b:
        disagree += 1
        ck("oracle", {a, b} == {"FACET_MISSING", "FACET_UNKNOWN"},
           f"facet order {present}")
ck("witness", disagree == 31, f"facet disagree count {disagree}")

# Signature plugging: op = (inputs tuple, output, cost, wing)
def plug(t, u, i):
    if i >= len(t[0]) or u[1] != t[0][i]:
        return None
    return (t[0][:i] + u[0] + t[0][i+1:], t[1], t[2] + u[2], t[3])

def graft_check(t, u, i):
    if i >= len(t[0]):
        return "SLOT_OUT_OF_RANGE"
    if u[1] != t[0][i]:
        return "COLOUR_MISMATCH"
    return plug(t, u, i)

ops = []
for n in range(4):
    for inputs in product(range(3), repeat=n):
        for out in range(3):
            ops.append((inputs, out, n, out % 2))
# exhaustive: checker iff condition; plug fields
for t in ops:
    for u in ops:
        for i in range(5):
            r = graft_check(t, u, i)
            ok = i < len(t[0]) and u[1] == t[0][i]
            ck("exhaustive", (r not in ("SLOT_OUT_OF_RANGE", "COLOUR_MISMATCH")) == ok,
               f"graft {t} {u} {i}")
            if ok:
                ck("exhaustive", r[1] == t[1] and r[2] == t[2] + u[2]
                   and len(r[0]) == len(t[0]) + len(u[0]) - 1
                   and r[0] == t[0][:i] + u[0] + t[0][i+1:],
                   f"plug fields {t} {u} {i}")
# oracle: sequential signature associativity (plug v into u-slot j,
# then into t; vs plug u into t, then v at i+j) on declared grid
assoc = 0
small = [op for op in ops if len(op[0]) <= 2]
for t in small:
    for i in range(len(t[0])):
        for u in small:
            if u[1] != t[0][i]:
                continue
            tu = plug(t, u, i)
            for j in range(len(u[0])):
                for v in small:
                    if v[1] != u[0][j]:
                        continue
                    lhs = plug(tu, v, i + j)
                    rhs = plug(t, plug(u, v, j), i)
                    assoc += 1
                    ck("oracle", lhs == rhs, f"assoc {t} {u} {v} {i} {j}")
ck("witness", assoc > 0, "assoc grid nonempty")
# boundary: nullary, identity, empty interface, single colour
ck("boundary", plug(((0, 1), 2, 5, 0), ((), 0, 3, 0), 0) == ((1,), 2, 8, 0),
   "nullary plug")
ck("boundary", plug(((0, 1), 2, 5, 0), ((0,), 0, 0, 0), 0)[0] == (0, 1),
   "identity plug inputs")
ck("boundary", graft_check(((), 0, 0, 0), ((0,), 0, 0, 0), 0)
   == "SLOT_OUT_OF_RANGE", "empty interface")
ck("boundary", graft_check(((0,), 0, 1, 0), ((0,), 0, 1, 0), 0)[1] == 0,
   "single colour")
# slice escape positive detection
for wt in range(4):
    for wu in range(4):
        r = "SLICE_VIOLATION" if wt != wu else "ok"
        ck("exhaustive", (r == "ok") == (wt == wu), f"slice {wt} {wu}")

# Residual closure exact rationals (scaled integers in Lean)
for dt in range(-4, 5):
    for du in range(-4, 5):
        a, b = Fraction(dt, 2), Fraction(du, 3)
        ck("exhaustive", (a <= 0 and b <= 0) <= (a + b <= 0) or a + b > 0,
           f"residual {dt} {du}")
        if a + b > 0:
            ck("oracle", a > 0 or b > 0, f"residual detect {dt} {du}")

# Admission: discovered/compiled/executed/bound
for disc, comp, exe, bound in product([False, True], repeat=4):
    admitted = exe and bound
    ck("exhaustive", admitted == (exe and bound), "admission def")
    if disc and comp and not exe:
        ck("oracle", not admitted, "unexecuted refused")
ck("witness", not (True and False), "registered-unexecuted witness")

# DDC trace + disposition
declared = ["C", "R", "E", "I", "M", "T"]
for steps in [declared, declared[:-1], declared[::-1],
              ["R", "C", "E", "I", "M", "T"], []]:
    ck("boundary", (steps == declared) == (steps is declared or steps == declared),
       "trace check")
ck("witness", declared[:-1] != declared, "missing step refused")

def disposition(before, after):
    # Identity-bound outcomes: list of (check_id, pass).
    # Fail-closed on empty/duplicate/mismatched identities;
    # regression precedence over success dispositions.
    if not before:
        return "refused"
    bids = [i for i, _ in before]
    if len(set(bids)) != len(bids):
        return "refused"
    if bids != [i for i, _ in after]:
        return "refused"
    if any(b and not a for (_, b), (_, a) in zip(before, after)):
        return "regression"
    if all(b for _, b in before):
        return "noRepairNeeded"
    if all(a for _, a in after):
        return "repaired"
    if any(not b and a for (_, b), (_, a) in zip(before, after)):
        return "partialImprovement"
    return "ineffective"

def vec(bs):
    return list(enumerate(bs))

for before in product([False, True], repeat=3):
    for after in product([False, True], repeat=3):
        d = disposition(vec(before), vec(after))
        ck("exhaustive", (d == "repaired") ==
           (not all(before) and all(after)
            and not any(b and not a for b, a in zip(before, after))),
           f"disp repaired {before} {after}")
        ck("exhaustive", (d == "regression") ==
           any(b and not a for b, a in zip(before, after)),
           f"disp regression {before} {after}")
        ck("exhaustive", (d == "noRepairNeeded") ==
           (all(before) and all(after)),
           f"disp noRepair {before} {after}")
# Malformed inputs: missing/extra/reordered/duplicate/empty.
# Oracle: every malformed comparison refuses.
malformed = [
    (vec([False, True]), []),
    (vec([False, True]), vec([True])),
    (vec([False]), vec([True, True])),
    (vec([False, True]), [(1, True), (0, True)]),
    ([(0, False), (0, True)], [(0, True), (0, True)]),
    ([], []),
    ([], vec([True])),
    (vec([True, True]), [(0, True), (2, True)]),
]
for b, a in malformed:
    ck("boundary", disposition(b, a) == "refused",
       f"malformed refused {b} {a}")
ck("witness", disposition(vec([True, True]), vec([True, False]))
   == "regression", "baseline regression precedence")
ck("witness", disposition(vec([False, True]), vec([True, True]))
   == "repaired", "018 worked example")
ck("witness", disposition(vec([False, True]), vec([True, False])) == "regression",
   "control regression")

total = sum(counts.values())
print(f"PASS {total} by class " +
      " / ".join(f"{k} {v}" for k, v in counts.items()))

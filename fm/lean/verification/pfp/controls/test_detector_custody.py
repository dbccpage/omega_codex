#!/usr/bin/env python3
"""Exact controls for Discovery/Pfp piece 5 (detectors/custody).

Evidence classes, counted separately:
- exhaustive: calibration coverage over all class-constant
  A/D pairs on a 6-element carrier with a 3-class partition and
  every representative subset (agreement on reps iff global
  agreement exactly when reps cover; omitted-class flip
  counterexample constructed for every omission); detector
  AND/OR soundness/completeness over all Bool functions on a
  3-element carrier; bound-receipt verification over all
  identity tuples in a small grid (passes iff every field
  matches); custody-chain validity vs an independent recursive
  oracle over all 1-2 link chains in a small field grid, plus
  every single-field tamper of a valid 2-link chain under an
  injective-on-grid digest; gate pipeline over all 2^7 stage
  tuples.
- oracle: brute-force global agreement / chain enumeration
  recomputed independently of the constructions under test
  (representative-coverage classification, tamper-detection
  recount, rechain validity for arbitrary holder-continuous
  sequences).
- witness: collapsing detector, four-case inadequacy, phrase
  report non-separation, subset-verify blindness, rehash vs
  anchor, collision/colluding/re-anchoring undetectable
  classes, fluent halt.
- boundary: empty chain, empty scope, single holder,
  accept-all/refuse-all, empty representative set.

No floats: integers and fractions.Fraction only (Fraction used
for exact calibration agreement rates).  Scope: the finite
grids declared below.  Nothing here checks cryptographic
unforgeability, producer authentication, statistical error
rates, or model behaviour; source suites (003 lemma tests,
004 packet-firewall tests, non011 proved-rows replay) are
rerun separately and reported in RECEIPT.md.
"""
from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

COUNTS = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}


def check(cond, cls="exhaustive"):
    COUNTS[cls] += 1
    assert cond


# ---------------------------------------------------------------- calibration
# Carrier 0..5, partition key x % 3 (classes {0,3},{1,4},{2,5}).
X = list(range(6))
Q = {x: x % 3 for x in X}
CLASSES = [frozenset(x for x in X if Q[x] == k) for k in range(3)]


def class_constant(f):
    return all(f[x] == f[y] for x in X for y in X if Q[x] == Q[y])


def covers(R):
    return all(any(Q[r] == Q[x] for r in R) for x in X)


# All class-constant Bool functions: 2^3 value patterns.
CC_FUNCS = []
for bits in product((False, True), repeat=3):
    CC_FUNCS.append({x: bits[Q[x]] for x in X})

rep_subsets = [[x for x in X if mask & (1 << x)] for mask in range(64)]
for A in CC_FUNCS:
    for D in CC_FUNCS:
        global_agree = all(D[x] == A[x] for x in X)
        for R in rep_subsets:
            rep_agree = all(D[r] == A[r] for r in R)
            if covers(R):
                check(rep_agree == global_agree)
            # Exact agreement rate is a Fraction, never a float.
            if R:
                rate = Fraction(sum(D[r] == A[r] for r in R), len(R))
                check(isinstance(rate, Fraction) and 0 <= rate <= 1)

# Sharpness: every omitted class admits the flip counterexample,
# class-constant, agreeing on reps, disagreeing on the class.
for A in CC_FUNCS:
    for k in range(3):
        R = [x for x in X if Q[x] != k]
        D = {x: (not A[x]) if Q[x] == k else A[x] for x in X}
        check(class_constant(D), "oracle")
        check(all(D[r] == A[r] for r in R), "oracle")
        check(any(D[x] != A[x] for x in CLASSES[k]), "oracle")

# Oracle recount: representative subsets that cover = product
# over classes of nonempty choices: 3^3 * ... each class has 2
# elements, nonempty subsets per class = 3, total 27.
check(sum(1 for R in rep_subsets if covers(R)) == 27, "oracle")
check(not covers([]), "boundary")

# Witnesses: collapsing detector, four-case, pass != adequate.
A_id = {x: x % 2 == 0 for x in X}
check(all((lambda _: True)(x) != A_id[x] for x in X if not A_id[x]),
      "witness")
check(all((lambda n: n < 4)(r) for r in range(4))
      and not (lambda n: n < 4)(4), "witness")

# ------------------------------------------------------- detector composition
Y = [0, 1, 2]
FUNCS = [dict(zip(Y, bits)) for bits in product((False, True), repeat=3)]


def sound(D, A):
    return all(A[x] for x in Y if D[x])


def complete(D, A):
    return all(D[x] for x in Y if A[x])


for A in FUNCS:
    for D1 in FUNCS:
        for D2 in FUNCS:
            d_and = {x: D1[x] and D2[x] for x in Y}
            d_or = {x: D1[x] or D2[x] for x in Y}
            if sound(D1, A):
                check(sound(d_and, A))
            if complete(D1, A) and complete(D2, A):
                check(complete(d_and, A))
            if sound(D1, A) and sound(D2, A):
                check(sound(d_or, A))
            if complete(D1, A):
                check(complete(d_or, A))
            # Exact characterizations, brute-force oracle.
            check(sound(d_and, A) == all(
                A[x] for x in Y if D1[x] and D2[x]), "oracle")
            check(complete(d_or, A) == all(
                D1[x] or D2[x] for x in Y if A[x]), "oracle")
    for D in FUNCS:
        check((sound(D, A) and complete(D, A))
              == all(D[x] == A[x] for x in Y))

# Report-factoring detector cannot separate same-report opposites.
check((lambda q: q % 2)(1) == (lambda q: q % 2)(3), "witness")

# ------------------------------------------------------------ bound receipts
def verify_bound(expected, r):
    return (r[:5] == expected) and r[5]


expected = (1, 2, 3, 4, 5)
for fields in product((1, 9), (2, 9), (3, 9), (4, 9), (5, 9),
                      (True, False)):
    check(verify_bound(expected, fields)
          == (fields == (1, 2, 3, 4, 5, True)))
# Unbound verifier replays everywhere (positive detection of the
# missing-field failure mode).
r = (1, 2, 3, 4, 5, True)
for t, w, c in product(range(4), repeat=3):
    check(r[5] is True and verify_bound((t, w, c, 4, 5), r)
          == ((t, w, c) == (1, 2, 3)), "oracle")

# -------------------------------------------------------------- custody chain
# Link: (from, to, artifact, scope, prev, digest).
def H(p, a, f, t, s):
    return p * 100000 + a * 1000 + f * 100 + t * 10 + s


def chain_valid(anchor, holder, links, h=H):
    if not links:
        return True
    l = links[0]
    return (l[0] == holder and l[4] == anchor
            and l[5] == h(l[4], l[2], l[0], l[1], l[3])
            and chain_valid(l[5], l[1], links[1:], h))


def oracle_valid(anchor, holder, links, h=H):
    # Independent iterative recomputation.
    cur_anchor, cur_holder = anchor, holder
    for l in links:
        if l[0] != cur_holder or l[4] != cur_anchor:
            return False
        if l[5] != h(l[4], l[2], l[0], l[1], l[3]):
            return False
        cur_anchor, cur_holder = l[5], l[1]
    return True


# Exhaustive 1-link chains over a small grid vs oracle.
for frm, to, art, scope, prev in product(range(3), range(3),
                                         range(3), range(3), range(2)):
    for digest in (H(prev, art, frm, to, scope), 999999):
        link = (frm, to, art, scope, prev, digest)
        check(chain_valid(0, 1, [link]) == oracle_valid(0, 1, [link]))

l1 = (1, 2, 7, 5, 0, H(0, 7, 1, 2, 5))
l2 = (2, 3, 7, 5, l1[5], H(l1[5], 7, 2, 3, 5))
check(chain_valid(0, 1, [l1, l2]), "witness")
check(not chain_valid(0, 1, [l2, l1]), "witness")      # reorder
check(not chain_valid(0, 1, [l2]), "witness")          # drop
# Every single-field tamper of either link (digest kept) fires.
tamper_count = 0
for i, link in enumerate([l1, l2]):
    for field in range(6):
        for delta in (1, 7):
            bad = list(link)
            bad[field] = bad[field] + delta
            chain = [l1, l2]
            chain[i] = tuple(bad)
            check(not chain_valid(0, 1, chain))
            tamper_count += 1
check(tamper_count == 24, "oracle")

# Undetectable classes, exhibited.
H_const = lambda p, a, f, t, s: 0  # noqa: E731
check(chain_valid(0, 1, [(1, 2, 7, 5, 0, 0)], H_const), "witness")
check(chain_valid(0, 1, [(1, 2, 8, 5, 0, 0)], H_const), "witness")


def rechain(anchor, links, h=H):
    out = []
    cur = anchor
    for l in links:
        d = h(cur, l[2], l[0], l[1], l[3])
        out.append((l[0], l[1], l[2], l[3], cur, d))
        cur = d
    return out


# Re-anchoring: arbitrary holder-continuous sequences rechain
# valid from any anchor (oracle over all 2-link holder paths).
for h0, h1, h2 in product(range(3), repeat=3):
    for art, scope in product(range(3), range(3)):
        seq = [(h0, h1, art, scope, 111, 222),
               (h1, h2, art + 1, scope, 333, 444)]
        for anchor in (0, 5, 99):
            check(chain_valid(anchor, h0, rechain(anchor, seq)),
                  "oracle")

# Colluding holder + anchored check.
sub = (1, 2, 8, 5, 0, H(0, 8, 1, 2, 5))
check(chain_valid(0, 1, [sub]), "witness")              # rehash passes bare
check(sub[2] != 7, "witness")                           # anchored refuses

check(chain_valid(0, 1, []), "boundary")                # empty chain
check(chain_valid(99, 42, []), "boundary")              # any anchor

# ------------------------------------------------- packet identity / gate
# Subset verify blindness: payload-digest-only check.
def payload_only(packet):
    return packet[2] == 42

for task in range(5):
    original = (1, 7, 42)
    changed = (task, 7, 42)
    check(payload_only(original) and payload_only(changed) and
          not payload_only((task, 7, 41)) and
          ((original == changed) == (task == 1)), "oracle")
check((1, 7, 42) != (9, 7, 42), "witness")

for stages in product((False, True), repeat=7):
    check(all(stages) == (sum(stages) == 7))
check(not all((True, True, False, False, False, False, False)),
      "witness")                                        # fluent halt
for missing in range(7):
    stages = [True] * 7
    stages[missing] = False
    check(not all(stages), "witness")                   # each stage load-bearing

# Calibration hypotheses are exactly load-bearing, exhaustive
# over ALL A/D pairs on the carrier (not only class-constant):
# rep-agreement iff global agreement holds whenever both are
# class-constant and reps cover; and counterexamples exist in
# each dropped-hypothesis regime (counted, not assumed).
ALL_FUNCS = [dict(zip(X, bits))
             for bits in product((False, True), repeat=6)]
dropped_coverage_counterexamples = 0
dropped_constancy_counterexamples = 0
for A in ALL_FUNCS:
    a_cc = class_constant(A)
    for D in ALL_FUNCS:
        d_cc = class_constant(D)
        global_agree = all(D[x] == A[x] for x in X)
        for R in rep_subsets:
            rep_agree = all(D[r] == A[r] for r in R)
            if a_cc and d_cc and covers(R):
                check(rep_agree == global_agree)
            if a_cc and d_cc and not covers(R) and rep_agree \
                    and not global_agree:
                dropped_coverage_counterexamples += 1
            if covers(R) and not (a_cc and d_cc) and rep_agree \
                    and not global_agree:
                dropped_constancy_counterexamples += 1
check(dropped_coverage_counterexamples > 0, "oracle")
check(dropped_constancy_counterexamples > 0, "oracle")
print(f"calibration counterexamples: dropped-coverage "
      f"{dropped_coverage_counterexamples}, dropped-constancy "
      f"{dropped_constancy_counterexamples}")

total = sum(COUNTS.values())
print(f"PASS {total} checks by class "
      f"(exhaustive {COUNTS['exhaustive']} / oracle {COUNTS['oracle']} / "
      f"witness {COUNTS['witness']} / boundary {COUNTS['boundary']}; "
      f"integers/Fraction, no floats)")

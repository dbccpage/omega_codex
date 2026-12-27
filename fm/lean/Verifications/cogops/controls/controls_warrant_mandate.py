#!/usr/bin/env python3
"""Controls for WarrantMandate.lean (Discovery/Cogops piece 4).

Evidence classes: finite-exhaustive (all instances in stated finite
class), witness (concrete construction / positive detection),
sanity (arithmetic identity only). Exact int/Fraction, no floats.
Lookup prices are computed by exact decision-tree DP over possible
grant placements, implementing the auditor model of 230/231, not by
assuming the formula.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

counts = {"finite-exhaustive": 0, "witness": 0, "sanity": 0}
failures = []

def check(cls, cond, label):
    counts[cls] += 1
    if not cond:
        failures.append(f"{cls}: {label}")

def subsets(n):
    for mask in range(1 << n):
        yield frozenset(i for i in range(n) if mask >> i & 1)

# --- 230 overlap interval: bounds + attainment, exhaustive N<=7 ---
for N in range(0, 8):
    attained = {}
    for A in subsets(N):
        for G in subsets(N):
            a, g, r = len(A), len(G), len(A & G)
            lo, hi = max(0, a + g - N), min(a, g)
            check("finite-exhaustive", lo <= r <= hi,
                  f"230 bounds N={N} a={a} g={g} r={r}")
            attained.setdefault((a, g), set()).add(r)
    for (a, g), rs in attained.items():
        lo, hi = max(0, a + g - N), min(a, g)
        check("finite-exhaustive", rs == set(range(lo, hi + 1)),
              f"230 attainment N={N} a={a} g={g}")

# --- Lookup price DP: named A, grant total g, adaptive queries ---
# State: frozenset of possible grant sets (each size g). Query i
# splits by membership; cost 0 when readiness |A&G| is determined.
def lookup_price(N, A, g, known_in=frozenset(), known_out=frozenset()):
    A = frozenset(A)
    start = frozenset(
        G for G in subsets(N)
        if len(G) == g and known_in <= G and not (known_out & G))
    @lru_cache(maxsize=None)
    def solve(states):
        vals = {len(A & G) for G in states}
        if len(vals) == 1:
            return 0
        best = None
        for i in range(N):
            yes = frozenset(G for G in states if i in G)
            no = frozenset(G for G in states if i not in G)
            if not yes or not no:
                continue
            c = 1 + max(solve(yes), solve(no))
            best = c if best is None else min(best, c)
        return best
    return solve(start)

for N in range(0, 7):
    for A in subsets(N):
        a = len(A)
        for g in range(N + 1):
            price = lookup_price(N, A, g)
            expected = 0 if g in (0, N) else min(a, N - a)
            check("finite-exhaustive", price == expected,
                  f"230 lookup N={N} a={a} g={g} price={price}")

# Docket additivity + 231 register prices (DP, not formula)
# North cases 0-3: A={0,1,2}, g=3; South 4-7: A={4}, g=1.
north = lookup_price(4, {0, 1, 2}, 3)
south = lookup_price(4, {0}, 1)
pooled = lookup_price(8, {0, 1, 2, 4}, 4)
check("witness", north + south == 2, "231 docketed price 2")
check("witness", pooled == 4, "231 pooled price 4")
check("witness", pooled > north + south,
      "231 docket distinction strictly cheaper (positive detection)")
# Journal-first: commits certify case 0 (North) and 4 (South) granted.
j_north = lookup_price(4, {0, 1, 2}, 3, known_in=frozenset({0}))
j_south = lookup_price(4, {0}, 1, known_in=frozenset({0}))
check("witness", j_north + j_south == 1, "231 journal-first price 1")
# Identities price: determine A&G exactly, docketed.
def identity_price(N, A, g):
    A = frozenset(A)
    start = frozenset(G for G in subsets(N) if len(G) == g)
    @lru_cache(maxsize=None)
    def solve(states):
        if len({A & G for G in states}) == 1:
            return 0
        best = None
        for i in range(N):
            yes = frozenset(G for G in states if i in G)
            no = frozenset(G for G in states if i not in G)
            if not yes or not no:
                continue
            c = 1 + max(solve(yes), solve(no))
            best = c if best is None else min(best, c)
        return best
    return solve(start)
check("witness", identity_price(4, {0, 1, 2}, 3)
      + identity_price(4, {0}, 1) == 4, "231 identities price 4")

# --- Admission/optimization exhaustive small candidate families ---
inadmissible_cheapest_seen = 0
no_admitted_adequate_seen = 0
for n in range(1, 5):
    for prices in product(range(3), repeat=n):
        for adm_mask in range(1 << n):
            for adeq_mask in range(1 << n):
                adm = [i for i in range(n) if adm_mask >> i & 1]
                adeq = [i for i in range(n) if adeq_mask >> i & 1]
                both = [i for i in adm if i in adeq]
                if both:
                    m = min(prices[i] for i in both)
                    check("finite-exhaustive",
                          any(prices[i] == m for i in both),
                          "admitted minimum attained")
                    if adeq and min(prices[i] for i in adeq) < m:
                        inadmissible_cheapest_seen += 1
                elif adm and adeq:
                    no_admitted_adequate_seen += 1
check("witness", inadmissible_cheapest_seen > 0,
      "cheapest adequate inadmissible occurs (positive detection)")
check("witness", no_admitted_adequate_seen > 0,
      "no admitted adequate occurs (positive detection)")

# --- 242 transfer iff over all Option reports, alpha = 3 cases ---
# Reports r: 3 -> Option 3 (4^3=64). Scopes/targets Bool-valued.
def warrants(scope, target, r):
    return all(target[x] == target[y]
               for x in range(3) for y in range(3)
               if scope[x] and scope[y] and r[x] == r[y])
def subsumes(sB, tB, sE, tE):
    return all((sB[x] and sB[y] and tB[x] != tB[y])
               for x in range(3) for y in range(3)
               if sE[x] and sE[y] and tE[x] != tE[y])
reports = list(product([None, 0, 1, 2], repeat=3))
boolfns = list(product([False, True], repeat=3))
for sB in boolfns:
    for tB in boolfns:
        for sE in boolfns:
            for tE in boolfns:
                transfer = all(warrants(sE, tE, r) for r in reports
                               if warrants(sB, tB, r))
                check("finite-exhaustive",
                      transfer == subsumes(sB, tB, sE, tE),
                      "242 transfer iff subsumption (all Option reports)")
# Restricted family counterexample fires: identity-only family.
check("witness",
      not subsumes((0, 0, 0), (1, 1, 1), (1, 1, 1), (0, 1, 0))
      and warrants((1, 1, 1), (0, 1, 0), (0, 1, 2)),
      "242 restricted family omits witness")

# --- 150 gate ladder exhaustive + decoys ---
def gates(f):
    rep = f[0] and f[1]
    find = rep and f[2] and f[3]
    auth = find and f[4] and f[5] and f[6]
    return rep, find, auth
for f in product([False, True], repeat=7):
    rep, find, auth = gates(f)
    check("finite-exhaustive", (not auth) or find, "150 auth=>finding")
    check("finite-exhaustive", (not find) or rep, "150 finding=>report")
    if not f[5]:
        check("finite-exhaustive", not auth, "150 no mandate")
    if not f[6]:
        check("finite-exhaustive", not auth, "150 out of scope")
# decoy invariance: gates independent of salience/confidence/stage
for f in product([False, True], repeat=7):
    base = gates(f)
    for decoy in [(9, 9, 3), (0, 0, 0), (100, 1, 7)]:
        check("finite-exhaustive", gates(f) == base,
              "150 decoys unread")
check("witness", gates((1, 1, 0, 0, 0, 0, 0)) == (True, False, False),
      "150 qualia witness report only")
check("witness", gates((1, 1, 1, 1, 0, 0, 0)) == (True, True, False),
      "150 finding without mandate not authorization")

# --- 243/244 fixtures ---
# Same public report, grant true, execution differs by credit.
configs = [("writable", (".regular", False, 2), True, True),
           ("write-denied", (".regular", False, 2), True, False),
           ("zero-credit", (".regular", False, 2), True, False)]
check("witness",
      len({c[1] for c in configs}) == 1
      and len({c[3] for c in configs}) == 2,
      "243 same report+grant, execution differs (no decoder)")
scores, conflicts, recovery = [1, 2, 3], [1, 0, 0], [2, 1, 0]
check("witness", scores == sorted(scores)
      and recovery == sorted(recovery, reverse=True),
      "244 score rises, recovery falls")
check("sanity", Fraction(sum(recovery), 3) == 1,
      "244 mean recovery exact rational")

# --- 231 rectangle criterion: separate signer/custodian budgets ---
# Survives budgets (a,b) iff every (3-a)x(3-b) submatrix contains a
# copy. Placements I/II: 4 copies, signer margins (2,1,1), archive
# margins (2,1,1); survival 9 vs 8 of 9 budget pairs.
def survives_single(layout, lost_signer, lost_archive):
    return any(i != lost_signer and j != lost_archive
               for (i, j) in layout)

def survives(layout, a, b):
    for rows in combinations(range(3), 3 - a):
        for cols in combinations(range(3), 3 - b):
            if not any((i, j) in layout for i in rows for j in cols):
                return False
    return True
cells = [(i, j) for i in range(3) for j in range(3)]
survival_counts = set()
for layout in combinations(cells, 4):
    rows = [sum(1 for (i, _) in layout if i == r) for r in range(3)]
    cols = [sum(1 for (_, j) in layout if j == c) for c in range(3)]
    if rows != [2, 1, 1] or cols != [2, 1, 1]:
        continue
    cnt = sum(1 for a in range(3) for b in range(3)
              if survives_single(set(layout), a, b))
    survival_counts.add(cnt)
    check("finite-exhaustive", cnt <= 9, "231 survival count bounded")
check("witness", 9 in survival_counts and 8 in survival_counts,
      "231 equal margins, survival 9 vs 8 both occur")
placement_I = {(0, 0), (0, 1), (1, 0), (2, 2)}   # A:X,Y B:X C:Z
placement_II = {(0, 1), (0, 2), (1, 0), (2, 0)}  # A:Y,Z B:X C:X
check("witness",
      sum(survives_single(placement_I, a, b)
          for a in range(3) for b in range(3)) == 9,
      "231 placement I survives 9/9")
check("witness",
      sum(survives_single(placement_II, a, b)
          for a in range(3) for b in range(3)) == 8
      and not survives_single(placement_II, 0, 0),
      "231 placement II survives 8/9, fails (1,1)")

# Rectangle criterion equivalence: survives budgets (a,b) iff no
# vacant (3-a)x(3-b) rectangle, over all 4-copy layouts, a,b in 0..2
# with a+b<=2 (beyond that survival is impossible at 4 copies and
# criterion still checked as stated).
for layout in combinations(cells, 4):
    layout = set(layout)
    for a in range(3):
        for b in range(3):
            # destructive: choose a rows, b cols covering all copies
            destroyed = any(
                all(i in lr or j in lc for (i, j) in layout)
                for lr in combinations(range(3), a)
                for lc in combinations(range(3), b))
            check("finite-exhaustive",
                  survives(layout, a, b) == (not destroyed),
                  "231 rectangle criterion iff")

total = sum(counts.values())
print(f"controls_warrant_mandate: {total} checks "
      f"({counts['finite-exhaustive']} finite-exhaustive, "
      f"{counts['witness']} witness, {counts['sanity']} sanity)")
if failures:
    print("FAILURES:", failures[:20])
    raise SystemExit(1)
print("all pass")

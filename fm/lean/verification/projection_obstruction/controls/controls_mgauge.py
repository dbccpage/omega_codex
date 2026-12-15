#!/usr/bin/env python3
"""Piece 7 controls: 030 M-compatible + 040 SO(k) gauge finite residue.

Exact int/Fraction only. Classes: E exhaustive finite, W named
witness / positive detection, S supplied-value sanity (none:
manuscript values recomputed or priced, never supplied).
"""
from collections import Counter
from fractions import Fraction

C = Counter()

def check(cls, cond, msg=""):
    C[cls] += 1
    if not cond:
        raise AssertionError(f"{cls} failed: {msg}")

def iabs(a): return abs(a)

GRID = range(-4, 5)

# --- signed-permutation iff over parametric gauge families ---
# nu(a,b) = p|a| + q|b| + r*max(|a|,|b|) + s*a (s breaks unconditionality)
for p in range(0, 3):
    for q in range(0, 3):
        for r in range(0, 3):
            for s in range(-1, 2):
                def nu(a, b, p=p, q=q, r=r, s=s):
                    return p*iabs(a) + q*iabs(b) + r*max(iabs(a), iabs(b)) + s*a
                compat = all(nu(b, a) <= nu(a, b) and nu(-a, b) <= nu(a, b)
                             and nu(a, -b) <= nu(a, b)
                             for a in GRID for b in GRID)
                sym = all(nu(a, b) == nu(b, a) for a in GRID for b in GRID)
                uncond = all(nu(a, b) == nu(iabs(a), iabs(b))
                             for a in GRID for b in GRID)
                check('E', compat == (sym and uncond),
                      f"signedPerm iff p={p} q={q} r={r} s={s}")

# positive detection: weighted gauge fails swap compat, max/l1 pass
check('W', not (0 + 2*1 <= 1 + 2*0), "weighted swap raises")
check('W', max(1, 1) != 1 + 1, "max vs l1 distinct, both signed-perm")

# --- diagonal contractions: monotone => compat; spike boundary ---
def spike(a, b): return 12 if iabs(a) == 2 else iabs(a)
for s in (-1, 0, 1):
    for t in (-1, 0, 1):
        for a in range(-6, 7):
            for b in range(-3, 4):
                check('E', spike(s*a, t*b) <= spike(a, b), "spike diag compat")
check('W', spike(2, 0) == 12 and spike(3, 0) == 3 and 12 > 3,
      "spike not monotone: |2|<=|3| but 12>3 (positive detection)")
# monotone families are diag-compat
for p in range(0, 3):
    for q in range(0, 3):
        for s in (-1, 0, 1):
            for t in (-1, 0, 1):
                for a in GRID:
                    for b in GRID:
                        check('E', p*iabs(s*a) + q*iabs(t*b)
                              <= p*iabs(a) + q*iabs(b), "mono=>diag")

# --- Pythagorean scaled rotations ---
def sq(a, b): return a*a + b*b
triples = []
for m in range(2, 9):
    for n in range(1, m):
        triples.append((m*m - n*n, 2*m*n, m*m + n*n))
for (u, v, w) in triples:
    check('E', u*u + v*v == w*w, "pythagorean triple")
    for x in range(-5, 6):
        for y in range(-5, 6):
            check('E', sq(u*x - v*y, v*x + u*y) == w*w*sq(x, y),
                  "scaled rotation preserves sq gauge")
    # rational rotation entries exact
    check('E', Fraction(u, w)**2 + Fraction(v, w)**2 == 1,
          "rational rotation unit")
# positive detection: l1 and max fail scaled invariance at (3,4,5),(5,0)
check('W', iabs(15) + iabs(20) != 5 * (iabs(5) + iabs(0)), "l1 not rot inv")
check('W', max(15, 20) != 5 * max(5, 0), "max not rot inv")
check('W', sq(15, 20) == 25 * sq(5, 0), "sq rot inv witness")

# --- Prop 7.1 / Thm 3.2 two-edge algebra ---
for w1 in range(0, 5):
    for w2 in range(0, 5):
        for a in GRID:
            for b in GRID:
                if w1 == w2:
                    check('E', w1*iabs(a) + w2*iabs(b)
                          == w1*(iabs(a) + iabs(b)), "uniform collapse")
                if w1 == w2:
                    check('E', w1*sq(a, b) + w2*sq(b, a)
                          == w1*(sq(a, b) + sq(b, a)),
                          "thm32 uniform collapse")
check('W', not any(all(1*sq(a, 0) + 2*sq(d, 0) == c*(sq(a, 0) + sq(d, 0))
                       for a in (0, 1) for d in (0, 1))
                   for c in range(-3, 6)),
      "unequal weights not scalar (detection)")

# --- k=1 boundary: identity invariance vacuous, homog selects shape ---
for c in range(1, 5):
    for x in range(-6, 7):
        check('E', (lambda j: j(x) <= 1*j(x))(lambda t: c*iabs(t)), "k1 id compat")
        for s in range(-3, 4):
            check('E', c*iabs(s*x) == iabs(s)*(c*iabs(x)), "k1 homog")
check('W', 2*iabs(1) != iabs(1), "k1 distinct gauges both invariant")

# --- necessity witnesses S9b ---
check('W', max(1, 1) != max(1, 0) + max(0, 1), "P1: max not additive")
check('W', (lambda nu: nu(1, 0) == 0 and (1, 0) != (0, 0))(lambda a, b: 0), "P2: zero gauge not faithful")
check('W', (0 + 2*1) > (1 + 2*0), "P3: anisotropic swap raises")
check('W', not any(all(iabs(a) + 2*iabs(b) == w*(iabs(a) + iabs(b))
                       for a in (0, 1) for b in (0, 1))
                   for w in range(-2, 6)), "P4: weighted not scalar")

# --- CPTP monotonicity scale-invariance (finite core) ---
for c in range(0, 5):
    for x in range(-20, 21):
        check('E', c*iabs(x // 2 if x >= 0 else -((-x) // 2)) <= c*iabs(x),
              "halving monotone scaled")
check('W', 2*iabs(1) != iabs(1), "monotonicity does not select")

print(f"controls by class: {dict(C)}")
print(f"TOTAL {sum(C.values())} controls, all passed")

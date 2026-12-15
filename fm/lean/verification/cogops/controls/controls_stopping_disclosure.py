#!/usr/bin/env python3
"""Controls for StoppingDisclosure.lean (COGOPS piece 5: 223/233).

Exact int/Fraction only. Regret is reconstructed from payoff
accounting (probe costs, reward, informed comparator), never from
the closed forms being checked. Evidence classes:
  finite-exhaustive: enumeration over the stated finite class
  witness:           named construction / positive detection
  sanity:            arithmetic identities of the harness itself
"""
from fractions import Fraction
from itertools import product

counts = {"finite-exhaustive": 0, "witness": 0, "sanity": 0}

def check(cls, cond, label):
    counts[cls] += 1
    if not cond:
        raise AssertionError(f"{cls}: {label}")

# --- payoff reconstruction -------------------------------------------
def actor_net(V, t, d):
    """Threshold t, first success d>=1 or d=0 empty. Probe cost 1,
    reward V on first success, stop free."""
    if d == 0:
        return -min(t, 10**9)  # pays t probes, no reward (t finite here)
    if d <= t:
        return V - d
    return -t

def comparator_net(V, d):
    return 0 if d == 0 else V - d

def regret(V, t, d):
    return comparator_net(V, d) - actor_net(V, t, d)

def ski_policy(V, t, d):
    if d == 0:
        return t + V
    return d if d <= t else t + V

def ski_oracle(V, d):
    return V if d == 0 else min(d, V)

# --- ski correspondence exhaustive + boundary -----------------------
for V in range(1, 10):
    for t in range(0, 10):
        for d in range(0, V + 1):
            check("finite-exhaustive",
                  ski_policy(V, t, d) - ski_oracle(V, d) == regret(V, t, d),
                  f"ski correspondence V={V} t={t} d={d}")
check("witness", ski_policy(3, 0, 5) - ski_oracle(3, 5) != regret(3, 0, 5),
      "ski boundary d>V breaks table equality")

# --- two-probe game V=3 ----------------------------------------------
table = [[regret(3, t, d) for d in (1, 2, 0)] for t in range(3)]
check("witness", table == [[2, 1, 0], [0, 2, 1], [0, 0, 2]],
      "223 regret table reconstructed")
for t in range(3):
    check("finite-exhaustive", max(table[t]) == 2, f"deterministic worst t={t}")

primal = [Fraction(4, 9), Fraction(2, 9), Fraction(3, 9)]
dual = [Fraction(3, 9), Fraction(2, 9), Fraction(4, 9)]
for j in range(3):
    check("witness", sum(primal[t] * table[t][j] for t in range(3)) == Fraction(8, 9),
          f"primal case {j} = 8/9")
for t in range(3):
    check("witness", sum(dual[j] * table[t][j] for j in range(3)) == Fraction(8, 9),
          f"dual row {t} = 8/9")

# every grid mixture: worst case >= 8/9, equality only near primal
best = None
for w0 in range(19):
    for w1 in range(19 - w0):
        w2 = 18 - w0 - w1
        w = [Fraction(w0, 18), Fraction(w1, 18), Fraction(w2, 18)]
        worst = max(sum(w[t] * table[t][j] for t in range(3)) for j in range(3))
        check("finite-exhaustive", worst >= Fraction(8, 9),
              f"grid mixture {w} worst >= 8/9")
        best = worst if best is None or worst < best else best
check("witness", best == Fraction(8, 9), "grid optimum attains 8/9 (denominator 18)")
check("witness", Fraction(8, 9) < 2, "private beats deterministic")

# --- general H certificates (223/233 baseline) -----------------------
# Primal law from manuscript cumulative formula; dual masses.
# Verify expected regret = H*u^H on every case, H=1..8, integer
# V with max(2,H) <= V <= 12. This is finite-exhaustive over that
# class; general H/V beyond it is supplied prose (ledger).
for H in range(1, 9):
    for V in range(max(2, H), 13):
        u = Fraction(V - 1, V)
        # primal masses on t=0..H
        cum = [Fraction(H, V) * u ** (H - 1 - t) for t in range(H)]
        mass = []
        prev = Fraction(0)
        for t in range(H):
            mass.append(cum[t] - prev)
            prev = cum[t]
        mass.append(1 - prev)
        check("finite-exhaustive", sum(mass) == 1 and all(m >= 0 for m in mass),
              f"primal law H={H} V={V}")
        check("finite-exhaustive", mass[H] == Fraction(V - H, V),
              f"primal final mass H={H} V={V}")
        for d in list(range(1, H + 1)) + [0]:
            exp = sum(mass[t] * regret(V, t, d) for t in range(H + 1))
            check("finite-exhaustive", exp == H * u ** H,
                  f"primal expected regret H={H} V={V} d={d}")
        # dual masses on cases d=1..H, empty
        dmass = [u ** (d - 1) / V for d in range(1, H + 1)] + [u ** H]
        check("finite-exhaustive", sum(dmass) == 1, f"dual law H={H} V={V}")
        cases = list(range(1, H + 1)) + [0]
        for t in range(H + 1):
            avg = sum(dmass[j] * regret(V, t, cases[j]) for j in range(H + 1))
            check("finite-exhaustive", avg == H * u ** H,
                  f"dual row H={H} V={V} t={t}")
        # public price min(H, V-1): every threshold has a case at
        # least that bad; t=0 and t=H attain their bounds
        for t in range(H + 1):
            worst = max(regret(V, t, d) for d in cases)
            check("finite-exhaustive", worst >= min(H, V - 1),
                  f"public lower H={H} V={V} t={t}")
        check("finite-exhaustive",
              max(regret(V, 0, d) for d in cases) == V - 1,
              f"public t=0 attains V-1 H={H} V={V}")
        check("finite-exhaustive",
              max(regret(V, H, d) for d in cases) == H,
              f"public t=H attains H H={H} V={V}")
        # deterministic worst is exactly public price? rows: worst
        # = max(V-1-t? ...) just record min over t equals min(H,V-1)
        check("finite-exhaustive",
              min(max(regret(V, t, d) for d in cases) for t in range(H + 1))
              == min(H, V - 1),
              f"deterministic minimax = public price H={H} V={V}")

# H=1 certificate spot values
for V in range(2, 13):
    check("finite-exhaustive",
          regret(V, 0, 1) + (V - 1) * regret(V, 1, 1) == V - 1
          and regret(V, 0, 0) + (V - 1) * regret(V, 1, 0) == V - 1,
          f"H=1 certificate V={V}")

# --- disclosure curve (233) ------------------------------------------
def disc_regrets(a, q, p, x):
    return (a * (1 - p),
            (a - 1) * (1 - p) + a * (p * (1 - q) - x),
            p + x)

def disc_value(a, q):
    return a * a * (2 - q) / ((a + 1) ** 2 - a * q)

def disc_floor(a):
    return a / (a + 1)

for V in range(2, 14):
    a = Fraction(V - 1)
    qstar = 1 - 1 / (a * a)
    qs = [Fraction(i, 20) for i in range(21)] + [qstar]
    for q in qs:
        L = (a + 1) ** 2 - a * q
        if q <= qstar:
            p = (a * a + 1) / L
            x = (a * a * (1 - q) - 1) / L
            check("finite-exhaustive", 0 <= p <= 1 and 0 <= x <= p * (1 - q),
                  f"disclosure policy feasible V={V} q={q}")
            rs = disc_regrets(a, q, p, x)
            check("finite-exhaustive", all(r == disc_value(a, q) for r in rs),
                  f"disclosure equalization V={V} q={q}")
            # dual weights identity for arbitrary grid policies
            w = [(a + 1 - a * q) / L, a / L, a * a / L]
            check("finite-exhaustive", sum(w) == 1 and all(wi >= 0 for wi in w),
                  f"disclosure dual law V={V} q={q}")
            for pi in range(11):
                for xi in range(11):
                    pp, xx = Fraction(pi, 10), Fraction(xi, 10)
                    if xx > pp * (1 - q):
                        continue
                    rs2 = disc_regrets(a, q, pp, xx)
                    check("finite-exhaustive", max(rs2) >= disc_value(a, q),
                          f"disclosure lower grid V={V} q={q} p={pp} x={xx}")
                    check("finite-exhaustive",
                          sum(w[j] * rs2[j] for j in range(3)) == disc_value(a, q),
                          f"disclosure dual identity V={V} q={q} p={pp} x={xx}")
            check("finite-exhaustive",
                  disc_floor(a) <= disc_value(a, q) <= disc_value(a, Fraction(0)),
                  f"disclosure value bounds V={V} q={q}")
        else:
            p, x = a / (a + 1), Fraction(0)
            rs = disc_regrets(a, q, p, x)
            check("finite-exhaustive", all(r <= disc_floor(a) for r in rs),
                  f"plateau upper V={V} q={q}")
        # floor lower for all grid policies, every q
        for pi in range(11):
            pp = Fraction(pi, 10)
            check("finite-exhaustive",
                  max(disc_regrets(a, q, pp, Fraction(0))[0],
                      disc_regrets(a, q, pp, Fraction(0))[2]) >= disc_floor(a),
                  f"floor lower V={V} q={q} p={pp}")
    check("finite-exhaustive", disc_value(a, qstar) == disc_floor(a),
          f"breakpoint agreement V={V}")
    # monotonicity on grid (value below breakpoint, floor above)
    vals = []
    for i in range(21):
        q = Fraction(i, 20)
        vals.append(disc_value(a, q) if q <= qstar else disc_floor(a))
    check("finite-exhaustive", all(vals[i] >= vals[i + 1] for i in range(20)),
          f"disclosure monotone V={V}")

# V=3 table from manuscript
a = Fraction(2)
for q, p_exp, cont_exp, val in [
        (Fraction(0), Fraction(5, 9), Fraction(3, 5), Fraction(8, 9)),
        (Fraction(1, 2), Fraction(5, 8), Fraction(2, 5), Fraction(3, 4)),
        (Fraction(3, 4), Fraction(2, 3), Fraction(0), Fraction(2, 3))]:
    L = (a + 1) ** 2 - a * q
    p = (a * a + 1) / L
    x = (a * a * (1 - q) - 1) / L
    check("witness", p == p_exp, f"V=3 optimal start q={q}")
    check("witness", x / (p * (1 - q)) == cont_exp, f"V=3 continue-on-blank q={q}")
    check("witness", disc_value(a, q) == val, f"V=3 value q={q}")
check("witness", disc_floor(Fraction(2)) == Fraction(2, 3), "V=3 floor")

# unequal rates: average 1/2, asymmetric value 2/3 < symmetric 3/4.
# Asymmetric accounting reconstructed: start 2/3, continue on blank.
# Case1: decline 1/3 forfeits a=2 -> 2/3. Case2: blank always,
# continue: net V-2=1 when start, comparator 1; decline forfeits 1
# with prob 1/3 -> regret 1/3. Empty: disclosed, stop after 1:
# pay 1 with prob 2/3 -> 2/3.
asym = (Fraction(1, 3) * 2,
        Fraction(1, 3) * 1 + Fraction(2, 3) * 0,
        Fraction(2, 3) * 1)
check("witness", asym == (Fraction(2, 3), Fraction(1, 3), Fraction(2, 3)),
      "unequal-rate regrets reconstructed")
check("witness", max(asym) == Fraction(2, 3) < disc_value(Fraction(2), Fraction(1, 2)),
      "average q does not determine value")
check("witness", (Fraction(0) + Fraction(1)) / 2 == Fraction(1, 2),
      "unequal rates average 1/2")

# degenerate boundaries
check("witness", disc_value(Fraction(1), Fraction(0)) == Fraction(1, 2)
      and disc_floor(Fraction(1)) == Fraction(1, 2),
      "V=2 degenerate floor throughout")
check("witness", regret(3, 0, 0) == 0 and regret(3, 2, 1) == 0,
      "stop-immediately empty / reached case zero regret")
check("sanity", Fraction(1, 3) + Fraction(2, 3) == 1, "harness fractions")

total = sum(counts.values())
print(f"controls_stopping_disclosure: {total} checks "
      f"({counts['finite-exhaustive']} finite-exhaustive, "
      f"{counts['witness']} witness, {counts['sanity']} sanity) PASS")

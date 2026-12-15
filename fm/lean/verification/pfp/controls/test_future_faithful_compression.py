#!/usr/bin/env python3
"""Exact controls for Discovery/Pfp piece 3 (016 future-faithful
compression and cost).

Evidence classes, counted separately:
- exhaustive: all deterministic tables on 3 states / 2 actions
  with costs in {1,2} (Fraction) against several fixed
  label/report patterns -- stability iff quotient descent on the
  image, stable => word legality/report/cost preservation for all
  words of length <= 3, resolution-cost-set equality, splitting
  iteration reaches a stable coarsest refinement with at most
  |X|-1 proper splits; all tables on 2 states / 1 action for the
  horizon and class-monotonicity directions.
- oracle: future-indistinguishability decided by an independent
  product-automaton reachability oracle (pair graph), compared (every 4th table of the grid, declared subsample)
  against the profile kernel and the splitting-iteration kernel;
  best resolution cost by Dijkstra over Fraction costs compared
  against simple-path enumeration (positive costs).
- witness: the paper's section 4/5 tables exactly (cost 1 vs 3,
  enablement variant, direct 5 vs next+finish 2, positive loop),
  horizon countermodel family h = 0..6, class-enlargement
  countermodel, resumption-record shape (enablement split).
- boundary: empty word, horizon 0, injective report, no-action
  table, singleton carrier, disabled-action cost inertness.

No floats: costs are fractions.Fraction throughout.
Scope: the finite carriers/grids declared below.  Nothing here
checks a stochastic/adversarial adapter, a physical observer, or
model behaviour; the source replay (016 code/replay.py) is rerun
separately and reported in RECEIPT.md.
"""
from fractions import Fraction
from itertools import product
import heapq

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

COUNTS = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}


def check(cond, cls="exhaustive"):
    COUNTS[cls] += 1
    assert cond


# Table: label[x], step[a][x] in {None} | states, cost[a][x] Fraction.
def run_word(T, w, x):
    for a in w:
        x = T["step"][a][x]
        if x is None:
            return None
    return x


def word_cost(T, w, x):
    total = Fraction(0)
    for a in w:
        nxt = T["step"][a][x]
        if nxt is None:
            return None
        total += T["cost"][a][x]
        x = nxt
    return total


def stable(T, q):
    X = range(len(T["label"]))
    for x in X:
        for y in X:
            if q[x] != q[y]:
                continue
            if T["label"][x] != T["label"][y]:
                return False
            for a in range(len(T["step"])):
                sx, sy = T["step"][a][x], T["step"][a][y]
                if (sx is None) != (sy is None):
                    return False
                if sx is not None:
                    if q[sx] != q[sy]:
                        return False
                    if T["cost"][a][x] != T["cost"][a][y]:
                        return False
    return True


def descends(T, q):
    """Quotient ops on the image exist iff fibre conditions hold;
    construct from first representatives and verify reflection."""
    rep = {}
    for x, z in enumerate(q):
        rep.setdefault(z, x)
    for x, z in enumerate(q):
        r = rep[z]
        if T["label"][r] != T["label"][x]:
            return False
        for a in range(len(T["step"])):
            sr, sx = T["step"][a][r], T["step"][a][x]
            if (sr is None) != (sx is None):
                return False
            if sr is not None and (q[sr] != q[sx]
                                   or T["cost"][a][r] != T["cost"][a][x]):
                return False
    return True


def future_eq_oracle(T, q0, x, y):
    """Independent oracle: BFS on the pair graph.  x,y are
    future-indistinguishable iff no reachable pair (u,v) (same word
    from x,y) disagrees on q0, legality of a next action, or its
    enabled cost.  Exact; no horizon bound."""
    seen = {(x, y)}
    frontier = [(x, y)]
    while frontier:
        u, v = frontier.pop()
        if q0[u] != q0[v]:
            return False
        for a in range(len(T["step"])):
            su, sv = T["step"][a][u], T["step"][a][v]
            if (su is None) != (sv is None):
                return False
            if su is not None:
                if T["cost"][a][u] != T["cost"][a][v]:
                    return False
                if (su, sv) not in seen:
                    seen.add((su, sv))
                    frontier.append((su, sv))
    return True


def split_refine(T, q0):
    """Paper section 3 splitting; returns (colors, proper_splits)."""
    colors = list(q0)
    splits = 0
    while True:
        sig = {}
        new = []
        for x in range(len(T["label"])):
            key = (T["label"][x], colors[x], tuple(
                None if T["step"][a][x] is None
                else (T["cost"][a][x], colors[T["step"][a][x]])
                for a in range(len(T["step"]))))
            sig.setdefault(key, len(sig))
            new.append(sig[key])
        same = all((colors[i] == colors[j]) == (new[i] == new[j])
                   for i in range(len(colors)) for j in range(len(colors)))
        if same:
            return colors, splits
        splits += 1
        colors = new


def resolution_costs(T, x, target, max_len):
    out = set()
    words = [()]
    for _ in range(max_len + 1):
        for w in words:
            end = run_word(T, w, x)
            if end is not None and T["label"][end] == target:
                out.add(word_cost(T, w, x))
        words = [w + (a,) for w in words for a in range(len(T["step"]))]
    return out


def dijkstra_best(T, x, target):
    dist = {x: Fraction(0)}
    pq = [(Fraction(0), x)]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist.get(u):
            continue
        if T["label"][u] == target:
            return d
        for a in range(len(T["step"])):
            v = T["step"][a][u]
            if v is not None:
                nd = d + T["cost"][a][u]
                if v not in dist or nd < dist[v]:
                    dist[v] = nd
                    heapq.heappush(pq, (nd, v))
    return None


def simple_path_best(T, x, target):
    best = [None]

    def go(u, seen, acc):
        if T["label"][u] == target:
            if best[0] is None or acc < best[0]:
                best[0] = acc
            return
        for a in range(len(T["step"])):
            v = T["step"][a][u]
            if v is not None and v not in seen:
                go(v, seen | {v}, acc + T["cost"][a][u])

    go(x, {x}, Fraction(0))
    return best[0]


WORDS3 = [w for n in range(4) for w in product(range(2), repeat=n)]

# ---------- exhaustive: 3 states, 2 actions, costs {1,2} ----------
# step choices per (a,x): None,0,1,2 -> 4^6 tables; costs 2^6.
# Fixed patterns keep the grid finite and declared; several
# label/report patterns rotate through the grid deterministically.
PATTERNS = [
    ([0, 0, 1], [0, 0, 1], [0, 0, 1]),
    ([0, 0, 1], [0, 0, 0], [0, 1, 1]),
    ([0, 1, 1], [0, 0, 1], [0, 0, 0]),
    ([0, 0, 0], [0, 1, 2], [0, 0, 1]),
]
step_choices = [None, 0, 1, 2]
table_index = 0
for steps in product(step_choices, repeat=6):
    for costs in product([Fraction(1), Fraction(2)], repeat=6):
        label, q, q0 = PATTERNS[table_index % len(PATTERNS)]
        table_index += 1
        T = {"label": label,
             "step": [[steps[0], steps[1], steps[2]],
                      [steps[3], steps[4], steps[5]]],
             "cost": [[costs[0], costs[1], costs[2]],
                      [costs[3], costs[4], costs[5]]]}
        st = stable(T, q)
        res_cache = ({x: resolution_costs(T, x, 1, 3) for x in range(3)}
                     if st else {})
        check(st == descends(T, q))                      # quotient iff
        if st:
            for x in range(3):
                for y in range(3):
                    if q[x] == q[y]:
                        for w in WORDS3:
                            ex, ey = run_word(T, w, x), run_word(T, w, y)
                            check((ex is None) == (ey is None))
                            if ex is not None:
                                check(q[ex] == q[ey])
                                check(T["label"][ex] == T["label"][ey])
                            check(word_cost(T, w, x) == word_cost(T, w, y))
                        check(res_cache[x] == res_cache[y])
        # splitting: stable, refines q0, split bound, coarsest =
        # future-indistinguishability kernel (oracle comparison).
        # Declared subsample: every 4th table (stability/word
        # checks above run on the full grid).
        if table_index % 4:
            continue
        colors, splits = split_refine(T, q0)
        check(stable(T, colors))
        check(all(colors[x] != colors[y] or q0[x] == q0[y]
                  for x in range(3) for y in range(3)))  # refines q0
        check(splits <= 2)                               # |X|-1 = 2
        for x in range(3):
            for y in range(3):
                # profile/coarsest kernel = oracle, provided q0
                # carries labels (patterns 0,1 do for label==q0;
                # in general splitting also splits on label).
                lab_ok = all(q0[u] != q0[v] or label[u] == label[v]
                             for u in range(3) for v in range(3))
                if lab_ok:
                    check((colors[x] == colors[y])
                          == future_eq_oracle(T, q0, x, y), "oracle")
        # best cost: Dijkstra oracle vs simple-path enumeration
        if True:
            for x in range(3):
                check(dijkstra_best(T, x, 1) == simple_path_best(T, x, 1),
                      "oracle")

# ---------- exhaustive: horizon + class monotonicity (2 states) --
for steps in product([None, 0, 1], repeat=2):
    for costs in product([Fraction(1), Fraction(2)], repeat=2):
        for q0 in product(range(2), repeat=2):
            T = {"label": [0, 0], "step": [list(steps)],
                 "cost": [list(costs)]}
            def horizon_eq(h, x=0, y=1):
                return all(
                    (lambda ex, ey: (ex is None) == (ey is None)
                     and (ex is None or q0[ex] == q0[ey])
                     and word_cost(T, w, x) == word_cost(T, w, y))(
                        run_word(T, w, x), run_word(T, w, y))
                    for n in range(h + 1)
                    for w in product(range(1), repeat=n))
            for h in range(4):
                if horizon_eq(h + 1):
                    check(horizon_eq(h))                 # monotone down
            check(horizon_eq(0) == (q0[0] == q0[1]))     # horizon 0
            if future_eq_oracle(T, list(q0), 0, 1):
                check(all(horizon_eq(h) for h in range(4)))

# ---------- witnesses: paper sections 4-5 exactly ----------
cost_table = {"label": [0, 0, 1], "step": [[2, 2, None]],
              "cost": [[Fraction(1), Fraction(3), Fraction(1)]]}
cur = [0, 0, 1]
check(cur[0] == cur[1], "witness")                       # same report
check(not stable(cost_table, cur), "witness")            # not faithful
check(not future_eq_oracle(cost_table, cur, 0, 1), "witness")
check(word_cost(cost_table, (0,), 0) == Fraction(1), "witness")
check(word_cost(cost_table, (0,), 1) == Fraction(3), "witness")
colors, splits = split_refine(cost_table, cur)
check(colors[0] != colors[1] and splits == 1, "witness")

enable_table = {"label": [0, 0, 1], "step": [[2, None, None]],
                "cost": [[Fraction(1)] * 3]}
check(not stable(enable_table, cur), "witness")          # enablement
check(not future_eq_oracle(enable_table, cur, 0, 1), "witness")

route = {"label": [0, 0, 1],
         "step": [[2, None, None], [1, None, None],
                  [None, 2, None], [0, None, None]],
         "cost": [[Fraction(5)] * 3, [Fraction(1)] * 3,
                  [Fraction(1)] * 3, [Fraction(1)] * 3]}
check(word_cost(route, (0,), 0) == Fraction(5), "witness")
check(word_cost(route, (1, 2), 0) == Fraction(2), "witness")
check(word_cost(route, (3, 1, 2), 0) == Fraction(3), "witness")
check(dijkstra_best(route, 0, 1) == Fraction(2), "oracle")
check(simple_path_best(route, 0, 1) == Fraction(2), "oracle")
# positive loop cannot improve: loop-prefixed words cost more
for w in [(0,), (1, 2), (3, 1, 2)]:
    check(word_cost(route, (3,) + w, 0) > word_cost(route, w, 0), "witness")

# horizon countermodel family h = 0..6 (successor chain, report
# fires only at h+2; states 0,1 split exactly at horizon h+1)
for h in range(7):
    T = {"label": [0] * (h + 4),
         "step": [[min(x + 1, h + 3) for x in range(h + 4)]],
         "cost": [[Fraction(1)] * (h + 4)]}
    q0 = [1 if z == h + 2 else 0 for z in range(h + 4)]
    def heq(hh):
        return all(
            q0[run_word(T, w, 0)] == q0[run_word(T, w, 1)]
            and word_cost(T, w, 0) == word_cost(T, w, 1)
            for n in range(hh + 1) for w in product(range(1), repeat=n))
    check(heq(h), "witness")
    check(not heq(h + 1), "witness")

# class enlargement: faithful for {empty word}, not for all words
check(all(cur[run_word(cost_table, w, 0)] == cur[run_word(cost_table, w, 1)]
          for w in [()]), "witness")
check(not future_eq_oracle(cost_table, cur, 0, 1), "witness")

# ---------- boundary ----------
check(run_word(cost_table, (), 0) == 0, "boundary")      # empty word
check(word_cost(cost_table, (), 0) == Fraction(0), "boundary")
check(stable(cost_table, [0, 1, 2]), "boundary")         # injective
noact = {"label": [0, 0, 1], "step": [], "cost": []}
check(stable(noact, cur), "boundary")                    # no actions
check(not stable(noact, [0, 0, 0]), "boundary")          # label split
single = {"label": [1], "step": [[None]], "cost": [[Fraction(7)]]}
check(stable(single, [0]), "boundary")                   # singleton
# disabled-action cost is inert: changing it preserves stability
alt = {"label": [0, 0, 1], "step": [[2, 2, None]],
       "cost": [[Fraction(1), Fraction(1), Fraction(99)]]}
check(stable(alt, [0, 0, 1]), "boundary")
check(dijkstra_best(single, 0, 1) == Fraction(0), "boundary")
check(dijkstra_best(cost_table, 2, 1) == Fraction(0), "boundary")
check(simple_path_best(enable_table, 1, 1) is None, "boundary")

total = sum(COUNTS.values())
print(f"PASS {total} checks by class: " +
      " / ".join(f"{k} {v}" for k, v in COUNTS.items()))

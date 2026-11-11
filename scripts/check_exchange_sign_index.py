#!/usr/bin/env python3
"""Finite computation: sign rephasing of two-occupant exchange structures on all
labelled simple graphs with 2 to 5 sites, with checkable certificates, against the
graph condition "linear forest" and against the condition "bipartite".

What is computed. For every labelled simple graph G on sites 0..n-1 (n = 2..5, every
subset of the n(n-1)/2 site pairs, edgeless graphs included) the CONFIGURATION GRAPH is
built: its vertices are the sorted two-element subsets of the sites (two occupants,
at most one per site); two configurations are joined when one occupant hops along an
edge of G and the other stays. The hop amplitude is minus the ordered-occupancy sign
(insertion and removal each weighted by (-1) to the number of occupied earlier sites),
so a hop has amplitude -1 unless the staying occupant lies strictly between the two
hop sites, where it is +1. Each configuration edge carries a Boolean label c, true
exactly when the amplitude is +1. A REPHASING (gauge) is a map alpha from configurations
to Bool with alpha(u) xor alpha(v) = c on every configuration edge; it exists exactly
when every nonzero off-diagonal entry can be made -1 by a diagonal +1/-1 basis change.
Certificates: a rephasing (checked edge by edge) or a closed walk of configuration
steps whose labels have odd xor (checked step by step). For every graph where a
rephasing is found, the fundamental closed walks of a breadth-first spanning forest
(tree path out, one non-tree edge, tree path back) are also built and each is checked
step by step to close and to have even label xor; these are counted. Two further code paths share
only the encoding of graphs: a graph-condition function (linear forest: every
component is a path or an isolated site) and, for n <= 4, exhaustive search over all
assignments. Disagreements between the certificate search and each of them are counted.
The odd certificate of this script is any nonempty closed walk with odd label xor; the
legacy verifier accepts only a simple cycle of length at least 4, so the counts here
are counts of this script's certificate, not of the legacy one.
Also counted: how many graphs the condition "site graph bipartite" would misjudge.
The agreement with the linear-forest condition is OBSERVED ON THESE 1,098 GRAPHS ONLY;
the general criterion is not established here.

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/exchange_coefficients/bipartite_index.py,
research/exchange_coefficients/evidence/bipartite_summary.json,
research/exchange_coefficients/EXCHANGE_SIGN_INDEX.md. The code here is written anew
from what those files state and compute; the legacy numbers are in EXPECTED.

Bound: simple labelled graphs on 2, 3, 4 and 5 sites, no isomorphism quotient:
2 + 8 + 64 + 1024 = 1098 graphs; two occupants; diagonal +1/-1 rephasing only.

Cost measure: graphs examined (n = 1098). This counts enumerated instances; it is not
a bound on the work of a search (configuration graphs have up to 10 vertices).

A pass shows: at this bound, the counts of EXPECTED are reproduced; every one of the
1098 verdicts carries a certificate that an independent function accepts; the
certificate search and the linear-forest condition give the same verdict on every one
of the 1098 graphs (observed on these 1,098 graphs); the exhaustive assignment search
agrees with the certificate search on the graphs with at most 4 sites; the condition
"bipartite" alone disagrees with the search on named graphs; corrupted certificates
are refused.
A pass does not show: any statement for graphs with 6 or more sites, any general
criterion for rephasability, anything about other occupant numbers, other basis
changes, other representations or other coefficient conventions, or a physical reading.

Lean counterpart: lean4/WitnessedDifference/SignedGraphBalance.lean (node DER-155).
Matching encoding: an edge is a record (u, v, c) with c a Bool, a gauge satisfies
alpha u xor alpha v = c on every edge, a step is an edge with a direction, the parity
of a walk is the xor of its labels. Instances: a rephasing found is a gauge in the
sense of that module; the certified odd closed walk instantiates odd_closed_walk_no_gauge
(one odd closed walk rules out every gauge). even_of_gauge is instantiated at the
fundamental closed walks only: the gauge hypothesis is checked edge by edge and the
conclusion (parity false) is evaluated for each walk of the cycle basis of every
rephasable graph, not for every closed walk. gauge_walk_parity, gauge_or_odd_closed_walk
and gauge_iff_even_closed are related, not instantiated: the first is not evaluated
(walk parity against alpha at the endpoints is not computed), and the other two need
the hypothesis RootPaths (root paths covering every vertex with the stated edge
membership), which is not verified here.
Differences: the module has no two-occupant configuration graph; that construction
(configurations, hop amplitudes) is made here and is not in the module. The module
admits loops and repeated edges; configuration graphs here have neither. Walks here may
repeat vertices (as in the module). The legacy odd-loop certificate is a simple cycle
of length at least 4; the odd walk here may be any nonempty closed walk.

AuthorityEffect: None; finite check, integers only.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import deque

LABEL = "FINITE_COMPUTATION"
BOUND = ("simple labelled graphs on 2..5 sites (2+8+64+1024 = 1098), two occupants, "
         "diagonal +1/-1 rephasing; no isomorphism quotient")
SIZES = (2, 3, 4, 5)
BRUTE_MAX_SITES = 4

EXPECTED = {
    "graphs": 1098,
    "graphs_by_sites": {"2": 2, "3": 8, "4": 64, "5": 1024},
    "bipartite_rephasable": 249,
    "bipartite_obstructed": 177,
    "nonbipartite_obstructed": 672,
    "nonbipartite_rephasable": 0,
    "by_sites": {
        "2": {"bipartite_rephasable": 2},
        "3": {"bipartite_rephasable": 7, "nonbipartite_obstructed": 1},
        "4": {"bipartite_rephasable": 34, "bipartite_obstructed": 7,
              "nonbipartite_obstructed": 23},
        "5": {"bipartite_rephasable": 206, "bipartite_obstructed": 170,
              "nonbipartite_obstructed": 648},
    },
    "certificates_verified": 1098,
    "linear_forest_graphs": 249,
    "search_vs_linear_forest_disagreements": 0,
    "brute_force_graphs": 74,
    "search_vs_brute_force_disagreements": 0,
    "bipartite_criterion_disagreements": 177,
    "smallest_bipartite_obstructed": [4, [[0, 1], [0, 2], [0, 3]]],
    "control_ok": True,
    "even_cycles_checked": 330,
    "negative_cases_refused": 6,
    "cost": 1098,
}


# ---------------------------------------------------------------- encoding

def all_graphs(n):
    """Every edge set on sites 0..n-1, as a tuple of sorted pairs."""
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield tuple(p for i, p in enumerate(pairs) if mask >> i & 1)


def hop_amplitude(config, q, p):
    """Amplitude of c_p^dagger c_q on a sorted two-occupant tuple, ordered-occupancy
    convention, unit negative coefficient; None when the hop is not allowed."""
    if q not in config or p in config:
        return None
    pos_q = config.index(q)
    rest = [s for s in config if s != q]
    pos_p = sum(1 for s in rest if s < p)
    sign = (-1) ** (pos_q + pos_p)
    return -sign


def config_graph(n, edges):
    """Return (configs, ledges): configs are sorted pairs; ledges are (u, v, c) with
    u < v indices and c True iff the hop amplitude is +1."""
    configs = list(itertools.combinations(range(n), 2))
    index = {c: i for i, c in enumerate(configs)}
    found = {}
    for a, b in edges:
        for q, p in ((a, b), (b, a)):
            for src in configs:
                amp = hop_amplitude(src, q, p)
                if amp is None:
                    continue
                dst = tuple(sorted([s for s in src if s != q] + [p]))
                key = tuple(sorted((index[src], index[dst])))
                if found.setdefault(key, amp) != amp:
                    raise ValueError("asymmetric hop amplitude")
    return configs, [(u, v, amp == 1) for (u, v), amp in sorted(found.items())]


# ------------------------------------------------- certificate search + verifiers

def search(size, ledges):
    """Return ("gauge", alpha) or ("odd", (start, steps)); steps are (edge_index, fwd)."""
    adj = [[] for _ in range(size)]
    for k, (u, v, _c) in enumerate(ledges):
        adj[u].append((v, k, True))
        adj[v].append((u, k, False))
    alpha = [None] * size
    path = [None] * size
    for root in range(size):
        if alpha[root] is not None:
            continue
        alpha[root] = False
        path[root] = []
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b, k, fwd in adj[a]:
                want = alpha[a] != ledges[k][2]
                if alpha[b] is None:
                    alpha[b] = want
                    path[b] = path[a] + [(k, fwd)]
                    queue.append(b)
                elif alpha[b] != want:
                    back = [(kk, not ff) for kk, ff in reversed(path[b])]
                    return "odd", (root, path[a] + [(k, fwd)] + back)
    return "gauge", tuple(alpha)


def verify_gauge(size, ledges, alpha):
    """Edge by edge: alpha u xor alpha v == c, alpha Boolean on every configuration."""
    if len(alpha) != size or any(type(x) is not bool for x in alpha):
        return False
    return all((alpha[u] != alpha[v]) == c for u, v, c in ledges)


def closed_walk_parity(ledges, start, steps):
    """Step by step: edges exist, steps chain from start, the walk closes. Returns the
    xor of labels, or None when the steps do not form a nonempty closed walk."""
    if not steps:
        return None
    here = start
    parity = False
    for k, fwd in steps:
        if type(k) is not int or not 0 <= k < len(ledges) or type(fwd) is not bool:
            return None
        u, v, c = ledges[k]
        src, dst = (u, v) if fwd else (v, u)
        if src != here:
            return None
        here = dst
        parity ^= c
    return parity if here == start else None


def verify_odd_walk(ledges, start, steps):
    """Nonempty closed walk with xor of labels true."""
    return closed_walk_parity(ledges, start, steps) is True


def verify_even_walk(ledges, start, steps):
    """Nonempty closed walk with xor of labels false."""
    return closed_walk_parity(ledges, start, steps) is False


def fundamental_walks(size, ledges):
    """Closed walks of a breadth-first spanning forest: for each non-tree edge (u, v),
    the tree path root->u, the edge forward, the tree path v->root. Yields (root, steps)."""
    adj = [[] for _ in range(size)]
    for k, (u, v, _c) in enumerate(ledges):
        adj[u].append((v, k, True))
        adj[v].append((u, k, False))
    path = [None] * size
    tree = set()
    root_of = [None] * size
    for root in range(size):
        if path[root] is not None:
            continue
        path[root] = []
        root_of[root] = root
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b, k, fwd in adj[a]:
                if path[b] is None:
                    path[b] = path[a] + [(k, fwd)]
                    root_of[b] = root
                    tree.add(k)
                    queue.append(b)
    for k, (u, v, _c) in enumerate(ledges):
        if k in tree:
            continue
        back = [(kk, not ff) for kk, ff in reversed(path[v])]
        yield root_of[u], path[u] + [(k, True)] + back


def verify_verdict(size, ledges, verdict):
    kind, cert = verdict
    if kind == "gauge":
        return verify_gauge(size, ledges, cert)
    if kind == "odd":
        return verify_odd_walk(ledges, cert[0], cert[1])
    return False


# ---------------------------------------------------- independent graph criteria

def components(n, edges):
    seen = {}
    comps = []
    for s in range(n):
        if s in seen:
            continue
        stack, comp = [s], []
        seen[s] = len(comps)
        while stack:
            x = stack.pop()
            comp.append(x)
            for a, b in edges:
                for y, z in ((a, b), (b, a)):
                    if y == x and z not in seen:
                        seen[z] = len(comps)
                        stack.append(z)
        comps.append(comp)
    return comps


def is_linear_forest(n, edges):
    """Every component is a path or an isolated site: all degrees <= 2 and no cycle
    (edges = sites - components)."""
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return max(deg) <= 2 and len(edges) == n - len(components(n, edges))


def is_bipartite(n, edges):
    color = {}
    for s in range(n):
        if s in color:
            continue
        color[s] = 0
        stack = [s]
        while stack:
            x = stack.pop()
            for a, b in edges:
                for y, z in ((a, b), (b, a)):
                    if y != x:
                        continue
                    if z not in color:
                        color[z] = 1 - color[x]
                        stack.append(z)
                    elif color[z] == color[x]:
                        return False
    return True


def brute_force_rephasable(size, ledges):
    """Exhaustive search over all 2^size assignments (no certificate reuse)."""
    for bits in itertools.product((False, True), repeat=size):
        if all((bits[u] != bits[v]) == c for u, v, c in ledges):
            return True
    return False


# ------------------------------------------------------------------ the census

def census():
    out = {"by_sites": {}, "graphs_by_sites": {}, "graphs": 0, "certs": 0,
           "lf_graphs": 0, "lf_dis": 0, "bf_graphs": 0, "bf_dis": 0,
           "bip_dis": 0, "bad_cert": 0, "even_cycles": 0, "bad_even": 0, "smallest": None,
           "classes": {"bipartite_rephasable": 0, "bipartite_obstructed": 0,
                       "nonbipartite_obstructed": 0, "nonbipartite_rephasable": 0}}
    for n in SIZES:
        per = out["by_sites"].setdefault(str(n), {})
        for edges in all_graphs(n):
            out["graphs"] += 1
            out["graphs_by_sites"][str(n)] = out["graphs_by_sites"].get(str(n), 0) + 1
            configs, ledges = config_graph(n, edges)
            verdict = search(len(configs), ledges)
            if verify_verdict(len(configs), ledges, verdict):
                out["certs"] += 1
            else:
                out["bad_cert"] += 1
            rephasable = verdict[0] == "gauge"
            if rephasable:
                for root, steps in fundamental_walks(len(configs), ledges):
                    if verify_even_walk(ledges, root, steps):
                        out["even_cycles"] += 1
                    else:
                        out["bad_even"] += 1
            bip = is_bipartite(n, edges)
            name = ("bipartite" if bip else "nonbipartite") + (
                "_rephasable" if rephasable else "_obstructed")
            out["classes"][name] += 1
            per[name] = per.get(name, 0) + 1
            lf = is_linear_forest(n, edges)
            out["lf_graphs"] += lf
            out["lf_dis"] += lf != rephasable
            out["bip_dis"] += bip != rephasable
            if n <= BRUTE_MAX_SITES:
                out["bf_graphs"] += 1
                out["bf_dis"] += brute_force_rephasable(len(configs), ledges) != rephasable
            if bip and not rephasable:
                key = (n, len(edges), edges)
                if out["smallest"] is None or key < out["smallest"]:
                    out["smallest"] = key
    return out


# ------------------------------------------------- controls and negative cases

def controls():
    """Valid controls with hand-known answers, certificates re-verified."""
    ok = True
    # path 0-1-2-3: a linear forest, rephasable
    cfg, le = config_graph(4, ((0, 1), (1, 2), (2, 3)))
    v = search(len(cfg), le)
    ok &= v[0] == "gauge" and verify_verdict(len(cfg), le, v)
    # square 0-1-3-2-0: bipartite, obstructed; walk {0,1}->{0,3}->{0,2}->{1,2}->{0,1}
    sq = ((0, 1), (0, 2), (1, 3), (2, 3))
    cfg, le = config_graph(4, sq)
    v = search(len(cfg), le)
    ok &= v[0] == "odd" and verify_verdict(len(cfg), le, v)
    # triangle: nonbipartite, obstructed
    cfg, le = config_graph(3, ((0, 1), (0, 2), (1, 2)))
    v = search(len(cfg), le)
    ok &= v[0] == "odd" and verify_verdict(len(cfg), le, v)
    # single edge on 2 sites: one configuration, trivial rephasing
    cfg, le = config_graph(2, ((0, 1),))
    ok &= len(cfg) == 1 and le == [] and search(1, le)[0] == "gauge"
    # hand check of the square walk through named configurations
    cfg, le = config_graph(4, sq)
    idx = {c: i for i, c in enumerate(cfg)}
    walk = [(0, 1), (0, 3), (0, 2), (1, 2), (0, 1)]
    lab = {}
    for u, v2, c in le:
        lab[(u, v2)] = lab[(v2, u)] = c
    par = False
    for a, b in zip(walk, walk[1:]):
        par ^= lab[(idx[a], idx[b])]
    ok &= par is True
    return bool(ok)


def negative_cases():
    """Each entry: (name, refused). The run fails when any is not refused."""
    res = []
    # 1 corrupted rephasing on the path graph
    cfg, le = config_graph(4, ((0, 1), (1, 2), (2, 3)))
    kind, alpha = search(len(cfg), le)
    bad = list(alpha)
    bad[le[0][0]] = not bad[le[0][0]]
    res.append(("corrupted_rephasing", kind == "gauge" and verify_gauge(len(cfg), le, alpha)
                and not verify_gauge(len(cfg), le, tuple(bad))))
    # 2 odd walk with one step removed (square)
    cfg, le = config_graph(4, ((0, 1), (0, 2), (1, 3), (2, 3)))
    kind, (start, steps) = search(len(cfg), le)
    res.append(("odd_walk_one_step_removed", kind == "odd" and verify_odd_walk(le, start, steps)
                and all(not verify_odd_walk(le, start, steps[:i] + steps[i + 1:])
                        for i in range(len(steps)))))
    # 3 wrong criterion: bipartite alone, on the smallest obstructed bipartite graph
    star = ((0, 1), (0, 2), (0, 3))
    cfg, le = config_graph(4, star)
    res.append(("bipartite_alone_wrong_on_star", is_bipartite(4, star)
                and search(len(cfg), le)[0] == "odd"))
    # 4 a rephasing claimed for an obstructed graph is refused (all assignments)
    cfg, le = config_graph(4, ((0, 1), (0, 2), (1, 3), (2, 3)))
    res.append(("no_rephasing_fits_square", all(
        not verify_gauge(len(cfg), le, bits)
        for bits in itertools.product((False, True), repeat=len(cfg)))))
    # 6 the odd walk of the square is refused as an even certificate
    cfg, le = config_graph(4, ((0, 1), (0, 2), (1, 3), (2, 3)))
    kind, (start, steps) = search(len(cfg), le)
    res.append(("odd_walk_refused_as_even", kind == "odd" and verify_odd_walk(le, start, steps)
                and not verify_even_walk(le, start, steps)))
    # 5 an even closed walk is not accepted as an odd certificate (path graph walk
    #   out and back along one edge)
    cfg2, le2 = config_graph(4, ((0, 1), (1, 2), (2, 3)))
    res.append(("even_walk_refused_as_odd", not verify_odd_walk(
        le2, le2[0][0], [(0, True), (0, False)])))
    return res


# --------------------------------------------------------------------- driver

def run_checks(expected=EXPECTED):
    c = census()
    neg = negative_cases()
    counts = {
        "graphs": c["graphs"],
        "graphs_by_sites": c["graphs_by_sites"],
        "bipartite_rephasable": c["classes"]["bipartite_rephasable"],
        "bipartite_obstructed": c["classes"]["bipartite_obstructed"],
        "nonbipartite_obstructed": c["classes"]["nonbipartite_obstructed"],
        "nonbipartite_rephasable": c["classes"]["nonbipartite_rephasable"],
        "by_sites": c["by_sites"],
        "certificates_verified": c["certs"],
        "linear_forest_graphs": c["lf_graphs"],
        "search_vs_linear_forest_disagreements": c["lf_dis"],
        "brute_force_graphs": c["bf_graphs"],
        "search_vs_brute_force_disagreements": c["bf_dis"],
        "bipartite_criterion_disagreements": c["bip_dis"],
        "smallest_bipartite_obstructed": [c["smallest"][0], [list(e) for e in c["smallest"][2]]],
        "control_ok": controls(),
        "even_cycles_checked": c["even_cycles"],
        "negative_cases_refused": sum(1 for _n, r in neg if r),
        "cost": c["graphs"],
    }
    mismatches = [{"name": k, "got": v, "expected": expected.get(k)}
                  for k, v in counts.items() if expected.get(k) != v]
    mismatches += [{"name": "negative_case_not_refused:" + n, "got": False, "expected": True}
                   for n, r in neg if not r]
    if c["bad_even"]:
        mismatches.append({"name": "even_cycle_rejected", "got": c["bad_even"], "expected": 0})
    if c["bad_cert"]:
        mismatches.append({"name": "certificate_rejected", "got": c["bad_cert"], "expected": 0})
    result = dict(counts)
    result.update({"ok": not mismatches, "mismatches": mismatches, "label": LABEL,
                   "bound": BOUND})
    return result


def main(argv=None) -> int:
    result = run_checks()
    print(json.dumps(result, sort_keys=True))
    print("PASS" if result["ok"] else "FAIL")
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

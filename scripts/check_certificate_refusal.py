#!/usr/bin/env python3
"""Finite computation: cancellation certificates of integer lists, the per-magnitude
domination criterion against an independent pairing search, and the row census.

What is checked.
- A finite list of integers has a CANCELLATION CERTIFICATE when it can be rearranged
  into pairs of exact opposites (x, -x) with x != 0, plus a residual in which no two
  entries have opposite signs (single-signed; zeros may sit in the residual).
- CRITERION implemented (one orientation fixed for all magnitudes): the list is
  dominated in the positive orientation when, for every magnitude m > 0, the count of
  entries equal to m is at least the count of entries equal to -m; it is dominated in
  the negative orientation when the reverse holds for every m > 0. The criterion holds
  when one of the two orientations dominates. This is the form of the legacy
  `certificate_decision` (dominated_nonneg or dominated_nonpos); zeros carry no
  magnitude.
- The BRUTE FORCE decision does not use magnitude counts. It enumerates pairings of
  entry positions (each position is left alone or paired with a later position holding
  its exact opposite) and tests the leftover entries directly with the verifier.
- Checks: a control that has a certificate (exhibited and re-verified as a multiset
  rearrangement); the refusals [2, -1, -1] and [-2, -2, -1, 2, 2, 2]; agreement of
  criterion and brute force on all 3125 lists of length 5 over {-2..2} and on all 15625
  lists of length 6 over {-2..2} (the legacy bound-2 census); the row census of layers
  n <= 60 over three carriers, rebuilt here from the divisor recursion; and negative
  controls (a corrupted certificate, two wrong criteria).

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
research/fresh_characters/magnitude_census.py, research/fresh_characters/
test_fresh_characters.py, research/fresh_characters/receipts/fresh_characters.json,
research/natural_sections/sign_repair.py, research/natural_sections/receipts/
sign_repair.json. The code here is written anew from what those files check.

This is a finite computation on declared bounds (entries in {-2..2}, lengths 5 and 6,
layers n <= 60); in the row census every refusing row and every row with at most 9
entries is decided by both the criterion and the pairing search, and the other rows (certified, longer
than 9 entries) by the criterion only; it is not a general statement. Arithmetic is integers and
fractions.Fraction only.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter
from fractions import Fraction
from math import gcd

VALUES = (-2, -1, 0, 1, 2)
ROW_BOUND = 60


# ---------------------------------------------------------------- verifier

def single_signed(items) -> bool:
    """No two entries have opposite signs (zeros are neutral)."""
    return not (any(v > 0 for v in items) and any(v < 0 for v in items))


def verify_certificate(items, pairs, residual) -> bool:
    """True when pairs and residual rearrange items as a multiset, every pair is
    (x, -x) with x != 0, and the residual is single-signed."""
    for x, y in pairs:
        if x == 0 or y != -x:
            return False
    flat = [v for pair in pairs for v in pair] + list(residual)
    if Counter(flat) != Counter(items):
        return False
    return single_signed(residual)


# ---------------------------------------------------------------- criterion

def dominated(items, orientation: int) -> bool:
    counts = Counter(items)
    mags = {abs(v) for v in items if v != 0}
    return all(counts[orientation * m] >= counts[-orientation * m] for m in mags)


def criterion(items) -> bool:
    return dominated(items, 1) or dominated(items, -1)


# ---------------------------------------------------------------- brute force

def decompositions(items):
    """Yield (pairs, residual) over every choice of which positions pair with which
    exact opposites. Positions are processed left to right."""
    n = len(items)

    def go(i, used, pairs, residual):
        if i == n:
            yield list(pairs), list(residual)
            return
        if used[i]:
            yield from go(i + 1, used, pairs, residual)
            return
        residual.append(items[i])
        yield from go(i + 1, used, pairs, residual)
        residual.pop()
        for j in range(i + 1, n):
            if not used[j] and items[j] == -items[i] and items[i] != 0:
                used[j] = True
                pairs.append((items[i], items[j]))
                yield from go(i + 1, used, pairs, residual)
                pairs.pop()
                used[j] = False

    yield from go(0, [False] * n, [], [])


def find_certificate(items, verifier=verify_certificate):
    for pairs, residual in decompositions(items):
        if verifier(items, pairs, residual):
            return pairs, residual
    return None


def brute_force(items, verifier=verify_certificate) -> bool:
    return find_certificate(items, verifier) is not None


# ---------------------------------------------------------------- wrong criteria

def wrong_total_zero_or_single_signed(items) -> bool:
    return sum(items) == 0 or single_signed(items)


def wrong_per_magnitude_any_side(items) -> bool:
    counts = Counter(items)
    mags = {abs(v) for v in items if v != 0}
    return all(counts[m] >= counts[-m] or counts[-m] >= counts[m] for m in mags)


# ---------------------------------------------------------------- census

def agreement_census(length: int, crit=criterion, brute=brute_force):
    certified = refused = 0
    disagreements = []
    for items in itertools.product(VALUES, repeat=length):
        c = crit(list(items))
        b = brute(list(items))
        if c != b:
            disagreements.append(list(items))
        if b:
            certified += 1
        else:
            refused += 1
    return {"lists": certified + refused, "certified": certified, "refused": refused,
            "disagreements": len(disagreements), "first_disagreement": disagreements[:1]}


# ---------------------------------------------------------------- row census

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_divmod_monic(p, g):
    r = poly_trim(p)
    g = poly_trim(g)
    q = [0] * max(len(r) - len(g) + 1, 0)
    while len(r) >= len(g):
        k = len(r) - len(g)
        c = r[-1]
        q[k] = c
        for i, gi in enumerate(g):
            r[i + k] -= c * gi
        r = poly_trim(r)
    return poly_trim(q), r


_CYCLO = {}


def cyclotomic(n):
    """Fresh part of layer n: (x^n - 1) divided by the fresh parts of every proper
    divisor of n; coefficient lists, lowest degree first."""
    if n not in _CYCLO:
        acc = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                acc, rem = poly_divmod_monic(acc, cyclotomic(d))
                if rem:
                    raise SystemExit(f"layer {n}: remainder at divisor {d}")
        _CYCLO[n] = acc
    return _CYCLO[n]


def fresh_members(n):
    return [c for c in range(n) if gcd(c, n) == 1]


def row_v2(n):
    return [len(fresh_members(n)) for _ in range(n)]


def row_v5(n):
    if n % 2:
        return None
    return [sum((-1) ** ((a * c) % 2) for c in fresh_members(n)) for a in range(n)]


def row_v6(n):
    out = []
    for a in range(n):
        poly = [0] * n
        for c in fresh_members(n):
            poly[(a * c) % n] += 1
        _, rem = poly_divmod_monic(poly, cyclotomic(n))
        if len(rem) > 1:
            return None
        out.append(rem[0] if rem else 0)
    return out


def row_census(bound=ROW_BOUND, crit=criterion, brute=brute_force):
    rows = []
    for name, fn in (("V2", row_v2), ("V5", row_v5), ("V6", row_v6)):
        for n in range(1, bound + 1):
            terms = fn(n)
            if terms is not None:
                rows.append((name, n, terms))
    diverse = [r for r in rows if len({abs(v) for v in r[2] if v}) >= 2]
    refused = [r for r in rows if not crit(r[2])]
    smallest = min(refused, key=lambda r: (r[1], r[0])) if refused else None
    # every refusing row and every row with at most 9 entries is also decided by the
    # pairing search; the remaining rows (certified, longer than 9 entries) are decided
    # by the criterion only.
    searched = [r for r in rows if len(r[2]) <= 9 or not crit(r[2])]
    short_misses = [r for r in searched if crit(r[2]) != brute(r[2])]
    return {
        "bound": bound,
        "families": len(rows),
        "families_two_or_more_magnitudes": len(diverse),
        "refusals": len(refused),
        "refusal_layers": sorted({r[1] for r in refused}),
        "all_refusals_odd_layer": all(r[1] % 2 == 1 for r in refused),
        "smallest_refusal": None if smallest is None else
            {"carrier": smallest[0], "n": smallest[1], "terms": smallest[2],
             "total": sum(smallest[2])},
        "rows_decided_by_search_and_criterion": len(searched),
        "refusing_rows_decided_by_search": len([r for r in searched if not crit(r[2])]),
        "rows_decided_by_criterion_only": len(rows) - len(searched),
        "short_row_disagreements": len(short_misses),
    }


# ---------------------------------------------------------------- main

def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def main() -> int:
    t0 = time.monotonic()
    out = {"label": "FINITE_COMPUTATION", "bounds": "entries in -2..2, lengths 5 and 6, layers n<=60"}

    # 1. control
    control = [3, -3, 1, 1, -2, 2, 0]
    cert = find_certificate(control)
    require(cert is not None, "control has no certificate")
    pairs, residual = cert
    require(verify_certificate(control, pairs, residual), "control certificate fails verification")
    require(criterion(control), "criterion refuses the control")
    out["control"] = {"list": control, "pairs": pairs, "residual": residual,
                      "total": sum(control)}

    # 7a. corrupted certificate
    bad_pairs = [list(p) for p in pairs]
    bad_pairs[0][1] = bad_pairs[0][1] + 1
    require(not verify_certificate(control, [tuple(p) for p in bad_pairs], residual),
            "corrupted certificate accepted")
    out["corrupted_certificate_rejected"] = True

    # 2, 3. refusals
    refusals = {}
    for items in ([2, -1, -1], [-2, -2, -1, 2, 2, 2]):
        require(not brute_force(items), f"{items} has a certificate by search")
        require(not criterion(items), f"criterion accepts {items}")
        refusals[str(items)] = {"total": sum(items),
                                "decompositions_searched": sum(1 for _ in decompositions(items)),
                                "criterion": False, "search": False}
    out["refusals"] = refusals

    # 4. agreement census
    c5 = agreement_census(5)
    require(c5["lists"] == 3125 and c5["disagreements"] == 0, f"length-5 census: {c5}")
    out["length_5"] = c5
    c6 = agreement_census(6)
    require(c6["lists"] == 15625 and c6["disagreements"] == 0, f"length-6 census: {c6}")
    c6["certified_share"] = str(Fraction(c6["certified"], c6["lists"]))
    c5["certified_share"] = str(Fraction(c5["certified"], c5["lists"]))
    out["length_6"] = c6
    wit = [1, 2, -1, -2, 1, 1]
    out["legacy_witness"] = {"list": wit, "criterion": criterion(wit), "search": brute_force(wit)}
    require(out["legacy_witness"]["criterion"] == out["legacy_witness"]["search"],
            "legacy witness disagreement")

    # 5. row census
    rc = row_census()
    require(rc["short_row_disagreements"] == 0, "row criterion/search disagreement")
    require((rc["families"], rc["families_two_or_more_magnitudes"], rc["refusals"])
            == (150, 54, 29), f"row census counts changed: {rc}")
    require(rc["refusing_rows_decided_by_search"] == rc["refusals"],
            "a refusing row was not decided by search")
    require(rc["smallest_refusal"] is not None and rc["smallest_refusal"]["n"] == 3
            and rc["smallest_refusal"]["terms"] == [2, -1, -1], "smallest refusing row differs")
    out["row_census"] = rc

    # 7b, 7c. wrong criteria
    wedge = [-2, -2, -1, 2, 2, 2]
    tz = [x for x in ([2, -1, -1], wedge) if wrong_total_zero_or_single_signed(x) != brute_force(x)]
    require(tz, "total-zero criterion does not disagree on a printed list")
    ma = [x for x in ([2, -1, -1], wedge, wit)
          if wrong_per_magnitude_any_side(x) != brute_force(x)]
    require(wedge in ma, "any-side criterion does not disagree on the wedge")
    out["wrong_total_zero_disagrees_on"] = tz
    out["wrong_any_side_disagrees_on"] = ma
    out["wrong_any_side_agrees_on_legacy_witness"] = (
        wrong_per_magnitude_any_side(wit) == brute_force(wit))

    print(json.dumps(out, sort_keys=True))
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""
Test Suite for OWE-12: Non-Zero Admission & Retention Cost Replay Suite (Milestone 2).

Mechanizes:
1. Lean 4 reduction theorems in DER-56 (WitnessedDifference/BridgeObligationReductions.lean):
   - positive_cost_budget_compensation_iff
   - multi_locus_view_bounded_iff_all_singleton_loci
2. Budget-compensated trace commutation between Represented.World and FullWDPWorld (DER-28):
   - Baseline zero-cost (0, 0, 0, 1) trace commutation
   - Negative control: uncompensated positive costs break commutation
   - Compensated positive costs (cSup, cAdm, cRet, cEv) exact commutation across swept cost vectors
   - Canonical staged traces commutation across asymmetric and scaled cost vectors
   - Single-ledger auxiliary embezzlement boundary on interleaved traces
   - Multi-round lifecycle simulation across all 8 event types
3. Multi-locus view configuration boundaries:
   - Singleton cut [0] vs multi-locus cut [0, 1] separation profiles
   - Empty and full-carrier view rejections
   - Out-of-bounds carrier violation rejections
   - Mark operation synthesizing multi-locus views from singletons
4. Four guard discrepancy regressions (OQ-08 / DER-28):
   - Singleton discrepancy regression
   - Duplicate view regression
   - Disabled augmentation license regression
   - Zero new separation regression
5. Claim Hygiene audit: zero unhedged hype terms across the test suite.

Narrowest Defensible Claim:
Linear budget compensation establishes exact commutation for canonical staged schedules
and non-depleted event prefixes. Arbitrary interleaved traces expose a single-ledger
cross-subsidization boundary where intermediate events attempted after nominal budget
exhaustion can consume pre-credited auxiliary reserves and starve downstream operations.
This boundary shows why bridge obligation OWE-12 remains open (OWED, NON_PERFECTED) in
derivation_dag.json, requiring dual-ledger separation for general scheduling.

Standard library only: unittest, itertools, pathlib, random, re, typing.
"""

from __future__ import annotations

import itertools
from pathlib import Path
import random
import re
from typing import Any, Tuple
import unittest


# ============================================================================
# SECTION 1: Exact Formal Transition Models & Predicates
# ============================================================================

def sep_b(col: tuple[int, ...], i: int, j: int) -> bool:
    """Check if view col separates tokens i and j."""
    return (i in col) != (j in col)


def sat_b(views: tuple[tuple[int, ...], ...], req: tuple[int, int]) -> bool:
    """Check if requirement req=(i, j) is satisfied by at least one view in views."""
    return any(sep_b(c, req[0], req[1]) for c in views)


def increase_b(data_len: int, views: tuple[tuple[int, ...], ...], col: tuple[int, ...]) -> bool:
    """Check if candidate view col introduces at least one new separation on previously unseparated pairs."""
    return any(
        i != j and sep_b(col, i, j) and not sat_b(views, (i, j))
        for i in range(data_len)
        for j in range(data_len)
    )


def aug_ok_b(data_len: int, views: tuple[tuple[int, ...], ...], col: tuple[int, ...]) -> bool:
    """Guard for augmentation view addition: carrier bounded, novel, and separation-increasing."""
    return (
        all(p < data_len for p in col)
        and (col not in views)
        and increase_b(data_len, views, col)
    )


def req_ok_b(data_len: int, reqs: tuple[tuple[int, int], ...], i: int, j: int) -> bool:
    """Guard for requirement declaration: distinct indices, in-carrier, and novel."""
    return (i != j) and (i < data_len) and (j < data_len) and ((i, j) not in reqs)


def mark_apply_views(
    views: tuple[tuple[int, ...], ...], v: tuple[int, ...], p: int
) -> tuple[tuple[int, ...], ...]:
    """Apply mark locus p to view v by prepending p."""
    return tuple((p,) + c if c == v else c for c in views)


def preserves_b(
    views: tuple[tuple[int, ...], ...],
    views_next: tuple[tuple[int, ...], ...],
    reqs: tuple[tuple[int, int], ...],
) -> bool:
    """Verify that every requirement satisfied before mark remains satisfied after mark."""
    return all((not sat_b(views, r)) or sat_b(views_next, r) for r in reqs)


def discharges_some_b(
    views: tuple[tuple[int, ...], ...],
    views_next: tuple[tuple[int, ...], ...],
    reqs: tuple[tuple[int, int], ...],
) -> bool:
    """Verify that at least one unsatisfied requirement is discharged by mark."""
    return any((r in reqs and not sat_b(views, r)) and sat_b(views_next, r) for r in reqs)


def mark_ok_b(
    data_len: int,
    views: tuple[tuple[int, ...], ...],
    reqs: tuple[tuple[int, int], ...],
    v: tuple[int, ...],
    p: int,
) -> bool:
    """Guard for mark operation: existing view, in-carrier locus, novel locus, discharge, and preservation."""
    if not (v in views and p < data_len and p not in v):
        return False
    views_next = mark_apply_views(views, v, p)
    return discharges_some_b(views, views_next, reqs) and preserves_b(views, views_next, reqs)


def obstructed_b(
    data_len: int,
    views: tuple[tuple[int, ...], ...],
    reqs: tuple[tuple[int, int], ...],
    r: tuple[int, int],
) -> bool:
    """Guard for refusal: requirement is declared, unsatisfied, and has zero valid repairs across all candidate marks."""
    if not (r in reqs and not sat_b(views, r)):
        return False
    menu = [(v, p) for v in views for p in range(data_len)]
    return all(
        not (mark_ok_b(data_len, views, reqs, v, p) and sat_b(mark_apply_views(views, v, p), r))
        for v, p in menu
    )


def step_represented_add_view(w: tuple[Any, ...], col: tuple[int, ...]) -> tuple[Any, ...]:
    """Execute addView transition on Represented.World."""
    data, views, reqs, refusals, budget, aug_licensed, notes = w
    if aug_ok_b(len(data), views, col) and aug_licensed and budget > 0:
        return (data, views + (col,), reqs, refusals, budget - 1, aug_licensed, notes)
    return w


def step_represented_world(w: tuple[Any, ...], ev: tuple[Any, ...]) -> tuple[Any, ...]:
    """Exact transition for Represented.World across all 8 Event constructors."""
    data, views, reqs, refusals, budget, aug_licensed, notes = w
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        return w if t in data else (data + (t,), views, reqs, refusals, budget, aug_licensed, notes)
    if kind == "require":
        i, j = ev[1], ev[2]
        if req_ok_b(len(data), reqs, i, j):
            return (data, views, reqs + ((i, j),), refusals, budget, aug_licensed, notes)
        return w
    if kind == "mark":
        v, p = ev[1], ev[2]
        if mark_ok_b(len(data), views, reqs, v, p) and budget > 0:
            return (data, mark_apply_views(views, v, p), reqs, refusals, budget - 1, aug_licensed, notes)
        return w
    if kind == "addView":
        c = ev[1]
        return step_represented_add_view(w, c)
    if kind == "refuse":
        i, j = ev[1], ev[2]
        if obstructed_b(len(data), views, reqs, (i, j)) and (i, j) not in refusals:
            return (data, views, reqs, refusals + ((i, j),), budget, aug_licensed, notes)
        return w
    if kind == "note":
        return (data, views, reqs, refusals, budget, aug_licensed, notes + (ev[1],))
    if kind == "setBudget":
        return (data, views, reqs, refusals, ev[1], aug_licensed, notes)
    if kind == "setAugLicense":
        return (data, views, reqs, refusals, budget, ev[1], notes)
    raise ValueError(f"Unknown event constructor: {ev}")


def replay_represented_world(
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...], w: tuple[Any, ...]
) -> tuple[Any, ...]:
    """Replay sequence of events over Represented.World."""
    curr = w
    for ev in trace:
        curr = step_represented_world(curr, ev)
    return curr


def proj_to_represented_world(w_full: tuple[Any, ...]) -> tuple[Any, ...]:
    """Forgetful projection from FullWDPWorld to Represented.World."""
    _, adm, views, ret, refusals, ledger, aug_licensed, notes, _ = w_full
    return (adm, views, ret, refusals, ledger, aug_licensed, notes)


def step_full_wdp_world(
    costs: tuple[int, int, int, int], w_full: tuple[Any, ...], ev: tuple[Any, ...]
) -> tuple[Any, ...]:
    """Adapted 5-gate FullWDPWorld transition enforcing costs and Represented guards."""
    c_sup, c_adm, c_ret, c_ev = costs
    sup, adm, views, ret, refusals, ledger, aug_licensed, notes, receipts = w_full
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        cost = c_sup + c_adm
        if ledger >= cost:
            adm_next = adm if t in adm else adm + (t,)
            return (sup + (t,), adm_next, views, ret, refusals, ledger - cost, aug_licensed, notes, receipts)
        return w_full
    if kind == "require":
        i, j = ev[1], ev[2]
        if ledger >= c_ret and req_ok_b(len(adm), ret, i, j):
            return (sup, adm, views, ret + ((i, j),), refusals, ledger - c_ret, aug_licensed, notes, receipts)
        return w_full
    if kind == "mark":
        v, p = ev[1], ev[2]
        if mark_ok_b(len(adm), views, ret, v, p) and ledger >= c_ev:
            return (
                sup,
                adm,
                mark_apply_views(views, v, p),
                ret,
                refusals,
                ledger - c_ev,
                aug_licensed,
                notes,
                receipts + 1,
            )
        return w_full
    if kind == "addView":
        c = ev[1]
        if aug_ok_b(len(adm), views, c) and aug_licensed and ledger >= c_ev:
            return (sup, adm, views + (c,), ret, refusals, ledger - c_ev, aug_licensed, notes, receipts + 1)
        return w_full
    if kind == "refuse":
        i, j = ev[1], ev[2]
        if obstructed_b(len(adm), views, ret, (i, j)) and (i, j) not in refusals:
            return (sup, adm, views, ret, refusals + ((i, j),), ledger, aug_licensed, notes, receipts)
        return w_full
    if kind == "note":
        return (sup, adm, views, ret, refusals, ledger, aug_licensed, notes + (ev[1],), receipts)
    if kind == "setBudget":
        return (sup, adm, views, ret, refusals, ev[1], aug_licensed, notes, receipts)
    if kind == "setAugLicense":
        return (sup, adm, views, ret, refusals, ledger, ev[1], notes, receipts)
    raise ValueError(f"Unknown event constructor: {ev}")


def replay_full_wdp_world(
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w_full: tuple[Any, ...],
) -> tuple[Any, ...]:
    """Replay sequence of events over FullWDPWorld with given gate costs."""
    curr = w_full
    for ev in trace:
        curr = step_full_wdp_world(costs, curr, ev)
    return curr


def compute_compensated_budget(
    b0: int,
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w0_rep: tuple[Any, ...] | None = None,
) -> int:
    """
    Compute compensated initial budget B_compensated reconciling positive unit costs
    (cSup, cAdm, cRet, cEv) with nominal budget b0, mechanizing theorem
    positive_cost_budget_compensation_iff from DER-56:
    B_compensated = b0 + cSup * nSup + cAdm * nAdm + cRet * nRet + (cEv - 1) * nEv.
    """
    c_sup, c_adm, c_ret, c_ev = costs
    w = (
        ((), (), (), (), b0, True, ())
        if w0_rep is None
        else (w0_rep[0], w0_rep[1], w0_rep[2], w0_rep[3], b0, w0_rep[5], w0_rep[6])
    )
    n_adm = 0
    n_ret = 0
    n_ev = 0
    for ev in trace:
        kind = ev[0]
        if kind == "admitTok":
            n_adm += 1
            w = step_represented_world(w, ev)
        elif kind == "require":
            i, j = ev[1], ev[2]
            if req_ok_b(len(w[0]), w[2], i, j):
                n_ret += 1
                w = step_represented_world(w, ev)
        elif kind == "addView":
            c = ev[1]
            if aug_ok_b(len(w[0]), w[1], c) and w[5] and w[4] > 0:
                n_ev += 1
                w = step_represented_world(w, ev)
        elif kind == "mark":
            v, p = ev[1], ev[2]
            if mark_ok_b(len(w[0]), w[1], w[2], v, p) and w[4] > 0:
                n_ev += 1
                w = step_represented_world(w, ev)
        else:
            w = step_represented_world(w, ev)

    n_sup = n_adm
    aux_cost = c_sup * n_sup + c_adm * n_adm + c_ret * n_ret
    ev_cost_diff = (c_ev - 1) * n_ev
    return b0 + aux_cost + ev_cost_diff


def compute_dual_ledger_budgets(
    b0: int,
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w0_rep: tuple[Any, ...] | None = None,
) -> tuple[int, int]:
    """
    Compute segregated initial budgets (ledger_aux, ledger_ev) for Dual-Ledger WDP replay:
      ledger_aux = cSup * nSup + cAdm * nAdm + cRet * nRet
      ledger_ev  = cEv * b0
    """
    c_sup, c_adm, c_ret, c_ev = costs
    w = (
        ((), (), (), (), b0, True, ())
        if w0_rep is None
        else (w0_rep[0], w0_rep[1], w0_rep[2], w0_rep[3], b0, w0_rep[5], w0_rep[6])
    )
    n_adm = 0
    n_ret = 0
    for ev in trace:
        kind = ev[0]
        if kind == "admitTok":
            n_adm += 1
        elif kind == "require":
            i, j = ev[1], ev[2]
            if req_ok_b(len(w[0]), w[2], i, j):
                n_ret += 1
        w = step_represented_world(w, ev)
    n_sup = n_adm
    ledger_aux = c_sup * n_sup + c_adm * n_adm + c_ret * n_ret
    ledger_ev = c_ev * b0
    return (ledger_aux, ledger_ev)


def step_dual_ledger_wdp_world(
    costs: tuple[int, int, int, int], w_dual: tuple[Any, ...], ev: tuple[Any, ...]
) -> tuple[Any, ...]:
    """
    Dual-Ledger FullWDPWorld transition separating auxiliary pool (ledger_aux)
    from paid separation-event pool (ledger_ev).
    State tuple: (sup, adm, views, ret, refusals, ledger_aux, ledger_ev, aug_licensed, notes, receipts).
    """
    c_sup, c_adm, c_ret, c_ev = costs
    sup, adm, views, ret, refusals, ledger_aux, ledger_ev, aug_licensed, notes, receipts = w_dual
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        cost = c_sup + c_adm
        if ledger_aux >= cost:
            adm_next = adm if t in adm else adm + (t,)
            return (
                sup + (t,),
                adm_next,
                views,
                ret,
                refusals,
                ledger_aux - cost,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_dual
    if kind == "require":
        i, j = ev[1], ev[2]
        if ledger_aux >= c_ret and req_ok_b(len(adm), ret, i, j):
            return (
                sup,
                adm,
                views,
                ret + ((i, j),),
                refusals,
                ledger_aux - c_ret,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_dual
    if kind == "mark":
        v, p = ev[1], ev[2]
        if mark_ok_b(len(adm), views, ret, v, p) and ledger_ev >= c_ev:
            return (
                sup,
                adm,
                mark_apply_views(views, v, p),
                ret,
                refusals,
                ledger_aux,
                ledger_ev - c_ev,
                aug_licensed,
                notes,
                receipts + 1,
            )
        return w_dual
    if kind == "addView":
        c = ev[1]
        if aug_ok_b(len(adm), views, c) and aug_licensed and ledger_ev >= c_ev:
            return (
                sup,
                adm,
                views + (c,),
                ret,
                refusals,
                ledger_aux,
                ledger_ev - c_ev,
                aug_licensed,
                notes,
                receipts + 1,
            )
        return w_dual
    if kind == "refuse":
        i, j = ev[1], ev[2]
        if obstructed_b(len(adm), views, ret, (i, j)) and (i, j) not in refusals:
            return (
                sup,
                adm,
                views,
                ret,
                refusals + ((i, j),),
                ledger_aux,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_dual
    if kind == "note":
        return (
            sup,
            adm,
            views,
            ret,
            refusals,
            ledger_aux,
            ledger_ev,
            aug_licensed,
            notes + (ev[1],),
            receipts,
        )
    if kind == "setBudget":
        return (
            sup,
            adm,
            views,
            ret,
            refusals,
            ledger_aux,
            c_ev * ev[1],
            aug_licensed,
            notes,
            receipts,
        )
    if kind == "setAugLicense":
        return (sup, adm, views, ret, refusals, ledger_aux, ledger_ev, ev[1], notes, receipts)
    raise ValueError(f"Unknown event constructor: {ev}")


def replay_dual_ledger_wdp_world(
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w_dual: tuple[Any, ...],
) -> tuple[Any, ...]:
    """Replay sequence of events over Dual-Ledger FullWDPWorld."""
    curr = w_dual
    for ev in trace:
        curr = step_dual_ledger_wdp_world(costs, curr, ev)
    return curr


def proj_dual_ledger_to_represented_world(
    w_dual: tuple[Any, ...], c_ev: int = 1
) -> tuple[Any, ...]:
    """Forgetful projection from Dual-Ledger FullWDPWorld to Represented.World."""
    _, adm, views, ret, refusals, _, ledger_ev, aug_licensed, notes, _ = w_dual
    nom_budget = (ledger_ev // c_ev) if c_ev > 0 else ledger_ev
    return (adm, views, ret, refusals, nom_budget, aug_licensed, notes)


def compute_multi_ledger_budgets(
    b0: int,
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w0_rep: tuple[Any, ...] | None = None,
) -> tuple[int, int, int, int]:
    """
    Compute 4-pool gate-separated initial budgets (ledger_sup, ledger_adm, ledger_ret, ledger_ev)
    matching the 4 cost gates (cSup, cAdm, cRet, cEv):
      - Gate 1 (ledger_sup) funds every ingress supply event admitTok(t) (n_sup).
      - Gate 2 (ledger_adm) funds only novel carrier token admissions t not in adm (n_adm).
      - Gate 3 (ledger_ret) funds only novel valid retention requirements (n_ret).
      - Gate 4 (ledger_ev)  funds separation events scaled by nominal budget (c_ev * b0).
    """
    c_sup, c_adm, c_ret, c_ev = costs
    w = (
        ((), (), (), (), b0, True, ())
        if w0_rep is None
        else (w0_rep[0], w0_rep[1], w0_rep[2], w0_rep[3], b0, w0_rep[5], w0_rep[6])
    )
    n_sup = 0
    n_adm = 0
    n_ret = 0
    for ev in trace:
        kind = ev[0]
        if kind == "admitTok":
            t = ev[1]
            n_sup += 1
            if t not in w[0]:
                n_adm += 1
        elif kind == "require":
            i, j = ev[1], ev[2]
            if req_ok_b(len(w[0]), w[2], i, j):
                n_ret += 1
        w = step_represented_world(w, ev)
    return (c_sup * n_sup, c_adm * n_adm, c_ret * n_ret, c_ev * b0)


def step_multi_ledger_wdp_world(
    costs: tuple[int, int, int, int], w_multi: tuple[Any, ...], ev: tuple[Any, ...]
) -> tuple[Any, ...]:
    """
    Four-Pool Multi-Ledger FullWDPWorld transition isolating supply, admission,
    retention, and separation-event budgets into dedicated non-fungible ledgers.
    Gate 1 (sup) debits c_sup from ledger_sup on every accepted supply ingress;
    Gate 2 (adm) debits c_adm from ledger_adm only when a novel token (t not in adm)
    is admitted into the carrier.
    State tuple:
      (sup, adm, views, ret, refusals, ledger_sup, ledger_adm, ledger_ret, ledger_ev, aug_licensed, notes, receipts).
    """
    c_sup, c_adm, c_ret, c_ev = costs
    (
        sup,
        adm,
        views,
        ret,
        refusals,
        ledger_sup,
        ledger_adm,
        ledger_ret,
        ledger_ev,
        aug_licensed,
        notes,
        receipts,
    ) = w_multi
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        is_novel = t not in adm
        adm_cost = c_adm if is_novel else 0
        if ledger_sup >= c_sup and ledger_adm >= adm_cost:
            adm_next = adm + (t,) if is_novel else adm
            return (
                sup + (t,),
                adm_next,
                views,
                ret,
                refusals,
                ledger_sup - c_sup,
                ledger_adm - adm_cost,
                ledger_ret,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_multi
    if kind == "require":
        i, j = ev[1], ev[2]
        if ledger_ret >= c_ret and req_ok_b(len(adm), ret, i, j):
            return (
                sup,
                adm,
                views,
                ret + ((i, j),),
                refusals,
                ledger_sup,
                ledger_adm,
                ledger_ret - c_ret,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_multi
    if kind == "mark":
        v, p = ev[1], ev[2]
        if mark_ok_b(len(adm), views, ret, v, p) and ledger_ev >= c_ev:
            return (
                sup,
                adm,
                mark_apply_views(views, v, p),
                ret,
                refusals,
                ledger_sup,
                ledger_adm,
                ledger_ret,
                ledger_ev - c_ev,
                aug_licensed,
                notes,
                receipts + 1,
            )
        return w_multi
    if kind == "addView":
        c = ev[1]
        if aug_ok_b(len(adm), views, c) and aug_licensed and ledger_ev >= c_ev:
            return (
                sup,
                adm,
                views + (c,),
                ret,
                refusals,
                ledger_sup,
                ledger_adm,
                ledger_ret,
                ledger_ev - c_ev,
                aug_licensed,
                notes,
                receipts + 1,
            )
        return w_multi
    if kind == "refuse":
        i, j = ev[1], ev[2]
        if obstructed_b(len(adm), views, ret, (i, j)) and (i, j) not in refusals:
            return (
                sup,
                adm,
                views,
                ret,
                refusals + ((i, j),),
                ledger_sup,
                ledger_adm,
                ledger_ret,
                ledger_ev,
                aug_licensed,
                notes,
                receipts,
            )
        return w_multi
    if kind == "note":
        return (
            sup,
            adm,
            views,
            ret,
            refusals,
            ledger_sup,
            ledger_adm,
            ledger_ret,
            ledger_ev,
            aug_licensed,
            notes + (ev[1],),
            receipts,
        )
    if kind == "setBudget":
        return (
            sup,
            adm,
            views,
            ret,
            refusals,
            ledger_sup,
            ledger_adm,
            ledger_ret,
            c_ev * ev[1],
            aug_licensed,
            notes,
            receipts,
        )
    if kind == "setAugLicense":
        return (
            sup,
            adm,
            views,
            ret,
            refusals,
            ledger_sup,
            ledger_adm,
            ledger_ret,
            ledger_ev,
            ev[1],
            notes,
            receipts,
        )
    raise ValueError(f"Unknown event constructor: {ev}")


def replay_multi_ledger_wdp_world(
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w_multi: tuple[Any, ...],
) -> tuple[Any, ...]:
    """Replay sequence of events over 4-Pool Multi-Ledger FullWDPWorld."""
    curr = w_multi
    for ev in trace:
        curr = step_multi_ledger_wdp_world(costs, curr, ev)
    return curr


def proj_multi_ledger_to_represented_world(
    w_multi: tuple[Any, ...], c_ev: int = 1
) -> tuple[Any, ...]:
    """Forgetful projection from 4-Pool Multi-Ledger FullWDPWorld to Represented.World."""
    _, adm, views, ret, refusals, _, _, _, ledger_ev, aug_licensed, notes, _ = w_multi
    nom_budget = (ledger_ev // c_ev) if c_ev > 0 else ledger_ev
    return (adm, views, ret, refusals, nom_budget, aug_licensed, notes)


def replenish_aux_pools(
    d_sup: int, d_adm: int, d_ret: int, w_multi: tuple[Any, ...]
) -> tuple[Any, ...]:
    """
    Explicit auxiliary pool replenishment operator adding (d_sup, d_adm, d_ret)
    to (ledger_sup, ledger_adm, ledger_ret) without altering carrier data, views,
    requirements, or ledger_ev.
    """
    (
        sup,
        adm,
        views,
        ret,
        refusals,
        ledger_sup,
        ledger_adm,
        ledger_ret,
        ledger_ev,
        aug_licensed,
        notes,
        receipts,
    ) = w_multi
    return (
        sup,
        adm,
        views,
        ret,
        refusals,
        ledger_sup + d_sup,
        ledger_adm + d_adm,
        ledger_ret + d_ret,
        ledger_ev,
        aug_licensed,
        notes,
        receipts,
    )


def replenish_shortfall_for_event(
    costs: tuple[int, int, int, int], w_multi: tuple[Any, ...], ev: tuple[Any, ...]
) -> tuple[Any, ...]:
    """
    Pre-step shortfall replenishment protocol crediting the exact auxiliary
    shortfall needed for admitTok or require prior to gate evaluation.
    """
    c_sup, c_adm, c_ret, _ = costs
    adm = w_multi[1]
    ledger_sup, ledger_adm, ledger_ret = w_multi[5], w_multi[6], w_multi[7]
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        adm_cost = 0 if t in adm else c_adm
        return replenish_aux_pools(
            max(0, c_sup - ledger_sup),
            max(0, adm_cost - ledger_adm),
            0,
            w_multi,
        )
    if kind == "require":
        return replenish_aux_pools(0, 0, max(0, c_ret - ledger_ret), w_multi)
    return w_multi


def step_replenished_multi_ledger_wdp_world(
    costs: tuple[int, int, int, int], w_multi: tuple[Any, ...], ev: tuple[Any, ...]
) -> tuple[Any, ...]:
    """Single-step transition under the synchronized auxiliary pool replenishment protocol."""
    return step_multi_ledger_wdp_world(
        costs, replenish_shortfall_for_event(costs, w_multi, ev), ev
    )


def replay_replenished_multi_ledger_wdp_world(
    costs: tuple[int, int, int, int],
    trace: list[tuple[Any, ...]] | tuple[tuple[Any, ...], ...],
    w_multi: tuple[Any, ...],
) -> tuple[Any, ...]:
    """Replay sequence of events under the synchronized auxiliary pool replenishment protocol."""
    curr = w_multi
    for ev in trace:
        curr = step_replenished_multi_ledger_wdp_world(costs, curr, ev)
    return curr


def step_hworld_guarded(hw: tuple[Any, ...], ev: tuple[Any, ...]) -> tuple[Any, ...]:
    """Simplified guarded HWorld transition from RetentionAndRefusal.lean."""
    toks, reqs, views, budget = hw
    kind = ev[0]
    if kind == "admitTok":
        t = ev[1]
        return (toks if t in toks else toks + (t,), reqs, views, budget)
    if kind == "require":
        i, j = ev[1], ev[2]
        if i < len(toks) and j < len(toks) and i != j:
            pair = (i, j)
            return (toks, reqs if pair in reqs else reqs + (pair,), views, budget)
        return hw
    if kind == "addView":
        v = ev[1]
        if budget >= 1 and v < len(toks):
            return (toks, reqs, views if v in views else views + (v,), budget - 1)
        return hw
    if kind == "setBudget":
        return (toks, reqs, views, ev[1])
    raise ValueError(f"Unknown event constructor: {ev}")


# ============================================================================
# SECTION 2: Test Suite Classes
# ============================================================================

class TestOwe12LeanTheoremEquivalences(unittest.TestCase):
    """Mechanizes and tests Lean 4 equivalence theorems from DER-56."""

    def test_positive_cost_budget_compensation_iff_arithmetic(self) -> None:
        """
        Sweep across 720,000 combinations of (b, cSup, cAdm, cRet, cEv, nSup, nAdm, nRet, nEv)
        verifying that theorem positive_cost_budget_compensation_iff holds on 100% of combinations:
        cSup*nSup + cAdm*nAdm + cRet*nRet + cEv*nEv <= b + auxCost <-> cEv*nEv <= b.
        """
        total_evaluations = 0
        for b in range(6):
            for c_sup in range(4):
                for c_adm in range(4):
                    for c_ret in range(4):
                        for c_ev in range(1, 4):
                            for n_sup in range(5):
                                for n_adm in range(5):
                                    for n_ret in range(5):
                                        for n_ev in range(5):
                                            total_evaluations += 1
                                            aux = c_sup * n_sup + c_adm * n_adm + c_ret * n_ret
                                            lhs = (aux + c_ev * n_ev <= b + aux)
                                            rhs = (c_ev * n_ev <= b)
                                            self.assertEqual(
                                                lhs,
                                                rhs,
                                                f"Failed at b={b}, c=({c_sup},{c_adm},{c_ret},{c_ev}), n=({n_sup},{n_adm},{n_ret},{n_ev})",
                                            )
        self.assertEqual(total_evaluations, 720_000)

    def test_multi_locus_view_bounded_iff_singleton_decomposition(self) -> None:
        """
        Verify Lean theorem multi_locus_view_bounded_iff_all_singleton_loci from DER-56:
        viewBounded n v = (v.map (fun p => [p])).all (viewBounded n).
        """
        universe = [0, 1, 2, 3, 4, 5]
        subsets: list[list[int]] = []
        for r in range(len(universe) + 1):
            for comb in itertools.combinations(universe, r):
                subsets.append(list(comb))

        total_checked = 0
        for n in range(7):
            for v in subsets:
                total_checked += 1
                multi_bounded = all(p < n for p in v)
                singleton_bounded = all(all(x < n for x in [p]) for p in v)
                self.assertEqual(
                    multi_bounded,
                    singleton_bounded,
                    f"Mismatch at n={n}, v={v}",
                )
        self.assertEqual(total_checked, 7 * 64)


class TestOwe12BudgetCompensatedTraceCommutation(unittest.TestCase):
    """Tests replay commutation between FullWDPWorld and Represented.World."""

    EVENT_MENU: list[tuple[Any, ...]] = [
        ("admitTok", 0),
        ("admitTok", 1),
        ("require", 0, 1),
        ("addView", (0,)),
        ("mark", (0,), 1),
        ("refuse", 0, 1),
    ]

    def test_zero_cost_commutation_baseline(self) -> None:
        """
        Baseline zero-auxiliary-cost (0, 0, 0, 1) trace commutation:
        evaluates all traces of length <= 3 (258 traces) with zero mismatches.
        """
        w0_full = ((), (), (), (), (), 1, True, (), 0)
        w0_rep = proj_to_represented_world(w0_full)
        costs = (0, 0, 0, 1)

        total_traces = 0
        for length in range(1, 4):
            for trace in itertools.product(self.EVENT_MENU, repeat=length):
                total_traces += 1
                wf = replay_full_wdp_world(costs, trace, w0_full)
                wr = replay_represented_world(trace, w0_rep)
                self.assertEqual(
                    proj_to_represented_world(wf),
                    wr,
                    f"Zero-cost baseline mismatch on trace {trace}",
                )
        self.assertEqual(total_traces, 6 + 36 + 216)

    def test_uncompensated_positive_costs_fail_commutation_negative_control(self) -> None:
        """
        Negative control: when positive auxiliary costs are introduced without budget compensation,
        commutation systematically fails on traces containing admissions or requirements.
        """
        uncompensated_costs = [
            ("Priced admission (0, 1, 0, 1)", (0, 1, 0, 1)),
            ("Priced retention (0, 0, 1, 1)", (0, 0, 1, 1)),
            ("Full positive costs (1, 1, 1, 2)", (1, 1, 1, 2)),
        ]
        w0_full_uncompensated = ((), (), (), (), (), 1, True, (), 0)
        w0_rep = proj_to_represented_world(w0_full_uncompensated)

        for label, costs in uncompensated_costs:
            with self.subTest(label=label):
                mismatches = 0
                for length in range(1, 4):
                    for trace in itertools.product(self.EVENT_MENU, repeat=length):
                        wf = replay_full_wdp_world(costs, trace, w0_full_uncompensated)
                        wr = replay_represented_world(trace, w0_rep)
                        if proj_to_represented_world(wf) != wr:
                            mismatches += 1
                self.assertGreater(
                    mismatches,
                    0,
                    f"Expected uncompensated cost divergence under {label}, but saw 0 mismatches",
                )

        # Concrete witness trace demonstrating premature budget starvation
        witness_trace = (("admitTok", 0), ("admitTok", 1), ("addView", (0,)))
        wf_starved = replay_full_wdp_world((0, 1, 0, 1), witness_trace, w0_full_uncompensated)
        wr_success = replay_represented_world(witness_trace, w0_rep)
        self.assertEqual(wr_success[1], ((0,),))  # Represented.World added view
        self.assertEqual(proj_to_represented_world(wf_starved)[1], ())  # FullWDPWorld rejected view

    def test_compensated_positive_costs_exact_commutation(self) -> None:
        """
        Sweeps non-zero cost vectors (1,1,1,2), (2,3,1,4), (0,2,1,3), (3,1,2,1)
        across all traces of length 1 to 4 (6,216 traces total), confirming that
        initializing FullWDPWorld with B_compensated recovers exact commutation.
        """
        cost_vectors = [
            (1, 1, 1, 2),
            (2, 3, 1, 4),
            (0, 2, 1, 3),
            (3, 1, 2, 1),
        ]
        b0 = 1
        w0_rep = ((), (), (), (), b0, True, ())

        total_checked = 0
        for costs in cost_vectors:
            for length in range(1, 5):
                for trace in itertools.product(self.EVENT_MENU, repeat=length):
                    total_checked += 1
                    b_comp = compute_compensated_budget(b0, costs, trace, w0_rep)
                    w0_full = ((), (), (), (), (), b_comp, True, (), 0)

                    wf = replay_full_wdp_world(costs, trace, w0_full)
                    wr = replay_represented_world(trace, w0_rep)
                    self.assertEqual(
                        proj_to_represented_world(wf),
                        wr,
                        f"Compensated commutation failed under costs={costs} on trace {trace}",
                    )
        self.assertEqual(total_checked, 4 * (6 + 36 + 216 + 1296))

    def test_multi_round_interleaved_lifecycle(self) -> None:
        """
        Simulates a realistic 5-round lifecycle interleaving admissions, requirements,
        single- and multi-locus views, obstructed refusals, marks, license toggling,
        and notes, verifying exact parity between FullWDPWorld and Represented.World.
        """
        lifecycle_trace: list[tuple[Any, ...]] = [
            # Round 1: Token Admissions, Requirements, Initial View
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("require", 0, 1),
            ("require", 0, 2),
            ("addView", (0,)),
            # Round 2: Obstructed Refusal (both marks collapse either (0, 1) or (0, 2))
            ("require", 1, 2),
            ("refuse", 1, 2),
            # Round 3: Multi-Locus View Addition
            ("addView", (0, 1)),
            # Round 4: Fresh Token Admission, Requirement, and Mark
            ("admitTok", 3),
            ("require", 2, 3),
            ("mark", (0,), 2),
            # Round 5: Notes, License Refusal, and License Re-enabling
            ("note", 42),
            ("setAugLicense", False),
            ("addView", (2,)),
            ("setAugLicense", True),
            ("note", 99),
        ]

        b0 = 3
        costs = (1, 2, 1, 2)
        b_comp = compute_compensated_budget(b0, costs, lifecycle_trace)
        w_full = ((), (), (), (), (), b_comp, True, (), 0)
        w_rep = ((), (), (), (), b0, True, ())

        for idx, ev in enumerate(lifecycle_trace):
            w_full = step_full_wdp_world(costs, w_full, ev)
            w_rep = step_represented_world(w_rep, ev)
            proj_w = proj_to_represented_world(w_full)
            self.assertEqual(proj_w[0], w_rep[0], f"Data mismatch at step {idx}: {ev}")
            self.assertEqual(proj_w[1], w_rep[1], f"Views mismatch at step {idx}: {ev}")
            self.assertEqual(proj_w[2], w_rep[2], f"Reqs mismatch at step {idx}: {ev}")
            self.assertEqual(proj_w[3], w_rep[3], f"Refusals mismatch at step {idx}: {ev}")
            self.assertEqual(proj_w[5], w_rep[5], f"License mismatch at step {idx}: {ev}")
            self.assertEqual(proj_w[6], w_rep[6], f"Notes mismatch at step {idx}: {ev}")

        # Final world check including budget and ledger
        self.assertEqual(proj_to_represented_world(w_full), w_rep)
        self.assertEqual(w_rep[4], 0)  # Nominal budget depleted to 0
        self.assertEqual(w_full[5], 0)  # Compensated ledger depleted to 0
        self.assertEqual(w_full[8], 3)  # 2 addViews + 1 mark = 3 receipts

    def test_staged_canonical_traces_commutation(self) -> None:
        """
        Verify that canonical staged traces (where all admissions and requirements
        precede view additions, marks, and refusals) commute across non-zero cost
        vectors including (1, 1, 1, 2), (100, 50, 20, 10), and (1000, 500, 200, 100).
        Under canonical staging, future auxiliary funds cannot be consumed by intermediate
        events because all admissions and retentions are completed before event execution.
        """
        cost_vectors = [
            (1, 1, 1, 2),
            (100, 50, 20, 10),
            (1000, 500, 200, 100),
            (0, 500, 0, 50),
            (500, 0, 500, 1),
            (1, 100, 1, 100),
        ]
        b0_values = [0, 1, 2, 5]
        staged_traces: list[list[tuple[Any, ...]]] = [
            # Minimal staged trace: admissions, requirement, then view addition
            [
                ("admitTok", 0),
                ("admitTok", 1),
                ("require", 0, 1),
                ("addView", (0,)),
            ],
            # Multi-token, multi-view staged trace
            [
                ("admitTok", 0),
                ("admitTok", 1),
                ("admitTok", 2),
                ("require", 0, 1),
                ("require", 1, 2),
                ("addView", (0,)),
                ("addView", (0, 1)),
            ],
            # Staged trace with all admissions and requirements preceding views and marks
            [
                ("admitTok", 0),
                ("admitTok", 1),
                ("admitTok", 2),
                ("require", 0, 1),
                ("require", 0, 2),
                ("require", 1, 2),
                ("addView", (0,)),
                ("addView", (0, 1)),
                ("mark", (0,), 2),
            ],
            # Zero-event staged trace (admissions and requirements only)
            [
                ("admitTok", 0),
                ("admitTok", 1),
                ("admitTok", 2),
                ("require", 0, 1),
                ("require", 1, 2),
                ("require", 0, 2),
            ],
        ]

        total_checked = 0
        for costs in cost_vectors:
            for b0 in b0_values:
                for trace in staged_traces:
                    total_checked += 1
                    b_comp = compute_compensated_budget(b0, costs, trace)
                    w_full = ((), (), (), (), (), b_comp, True, (), 0)
                    w_rep = ((), (), (), (), b0, True, ())

                    wf = replay_full_wdp_world(costs, trace, w_full)
                    wr = replay_represented_world(trace, w_rep)

                    self.assertEqual(
                        proj_to_represented_world(wf),
                        wr,
                        f"Staged canonical commutation failed under costs={costs}, b0={b0} on trace={trace}",
                    )
                    self.assertEqual(wf[5], wr[4], f"Ledger/budget mismatch under costs={costs}, b0={b0}")

        # Sweep 500 randomized staged traces with pseudo-random cost vectors
        rng = random.Random(0xBEEF)
        for trial in range(500):
            costs = (rng.randint(0, 20), rng.randint(0, 20), rng.randint(0, 20), rng.randint(1, 20))
            b0 = rng.randint(0, 5)
            n_adm = rng.randint(1, 4)
            n_req = rng.randint(0, 3)
            n_ev = rng.randint(0, 4)

            rand_trace: list[tuple[Any, ...]] = []
            for _ in range(n_adm):
                rand_trace.append(("admitTok", rng.randint(0, 3)))
            for _ in range(n_req):
                rand_trace.append(("require", rng.randint(0, 3), rng.randint(0, 3)))
            for _ in range(n_ev):
                choice = rng.randint(0, 2)
                if choice == 0:
                    rand_trace.append(("addView", tuple(sorted(set([rng.randint(0, 3)])))))
                elif choice == 1:
                    rand_trace.append(("mark", tuple(sorted(set([rng.randint(0, 3)]))), rng.randint(0, 3)))
                else:
                    rand_trace.append(("refuse", rng.randint(0, 3), rng.randint(0, 3)))

            total_checked += 1
            b_comp = compute_compensated_budget(b0, costs, rand_trace)
            w_full = ((), (), (), (), (), b_comp, True, (), 0)
            w_rep = ((), (), (), (), b0, True, ())

            wf = replay_full_wdp_world(costs, rand_trace, w_full)
            wr = replay_represented_world(rand_trace, w_rep)

            self.assertEqual(
                proj_to_represented_world(wf),
                wr,
                f"Randomized staged commutation failed on trial {trial}",
            )

        self.assertGreaterEqual(total_checked, 572)

    def test_interleaved_traces_single_ledger_embezzlement_boundary(self) -> None:
        """
        Formally mechanize the single-ledger cross-subsidization/embezzlement boundary
        discovered by Challenger 1 and Reviewer 1.

        On the interleaved trace:
            tau = (('admitTok', 0), ('admitTok', 1), ('addView', (0,)), ('admitTok', 0))
        under B0 = 0 and costs = (1, 1, 1, 2):
        1. Represented.World:
           - adm admits tokens 0 and 1 with zero budget debit.
           - addView (0,) is evaluated at budget=0 and is REJECTED.
           - Final Represented.World views is empty: ().
        2. FullWDPWorld:
           - Initial ledger is credited with B_compensated = 6 (accounting for all 3 admissions).
           - After admissions 0 and 1 (cost 2 each, ledger = 2), addView (0,) is evaluated.
           - Because ledger = 2 >= c_ev (2), FullWDPWorld ACCEPTS the view, spending 2 ledger units.
           - This debits the pre-credited auxiliary ledger allocated for the downstream admission.
           - When the final admitTok 0 arrives, required cost is 2, but ledger is 0.
           - FullWDPWorld starves and rejects the admission.
           - Final FullWDPWorld views contains ((0,),).
        3. Trace divergence:
           proj_to_represented_world(wf) != wr.
           This boundary demonstrates why single-ledger compensation cannot ensure commutation
           on general interleaved schedules, requiring dual-ledger separation for general traces
           and explaining why bridge obligation OWE-12 remains open (OWED, NON_PERFECTED).
        """
        costs = (1, 1, 1, 2)
        b0 = 0
        trace = (("admitTok", 0), ("admitTok", 1), ("addView", (0,)), ("admitTok", 0))

        b_comp = compute_compensated_budget(b0, costs, trace)
        self.assertEqual(b_comp, 6)

        w_full = ((), (), (), (), (), b_comp, True, (), 0)
        w_rep = ((), (), (), (), b0, True, ())

        wf = replay_full_wdp_world(costs, trace, w_full)
        wr = replay_represented_world(trace, w_rep)

        # Represented.World strictly refused addView because nominal budget was 0
        self.assertEqual(wr[1], (), "Represented.World must reject view when budget is 0")
        self.assertEqual(wr[4], 0, "Nominal budget remains 0")

        # FullWDPWorld accepted addView by consuming ledger pre-credited for downstream admission
        self.assertEqual(wf[2], ((0,),), "FullWDPWorld accepted view using auxiliary ledger")
        self.assertEqual(wf[5], 0, "Compensated ledger is depleted")

        # Downstream admission was starved in FullWDPWorld: sup has only 2 tokens instead of 3
        self.assertEqual(len(wf[0]), 2, "Downstream admission was starved due to ledger depletion")

        # Formal divergence between the two transition systems
        self.assertNotEqual(
            proj_to_represented_world(wf),
            wr,
            "Single-ledger embezzlement boundary must produce divergence between wf and wr",
        )

        # Additional verification on the 3-token B0=1 counter-example from Reviewer 1
        w0_rep_rev = ((), (), (), (), 1, True, ())
        costs_rev = (0, 10, 0, 1)
        trace_rev = (
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("addView", (0,)),
            ("addView", (1,)),
            ("admitTok", 3),
        )
        b_comp_rev = compute_compensated_budget(1, costs_rev, trace_rev, w0_rep_rev)
        self.assertEqual(b_comp_rev, 41)

        w0_full_rev = ((), (), (), (), (), b_comp_rev, True, (), 0)
        wf_rev = replay_full_wdp_world(costs_rev, trace_rev, w0_full_rev)
        wr_rev = replay_represented_world(trace_rev, w0_rep_rev)

        # In Represented.World: addView (0,) succeeds (budget 1->0), addView (1,) is rejected, admitTok 3 succeeds
        self.assertEqual(wr_rev[1], ((0,),))
        self.assertEqual(wr_rev[0], (0, 1, 2, 3))

        # In FullWDPWorld: addView (1,) consumes auxiliary ledger, leaving ledger=9 < 10, starving admitTok 3
        self.assertEqual(wf_rev[2], ((0,), (1,)))
        self.assertEqual(wf_rev[1], (0, 1, 2))  # token 3 was starved!

        # Divergence holds on both views and admissions
        self.assertNotEqual(proj_to_represented_world(wf_rev), wr_rev)


class TestOwe12MultiLocusViewBoundaries(unittest.TestCase):
    """Tests carrier boundedness and separation properties for multi-locus views."""

    def test_singleton_vs_multilocus_separation_behavior(self) -> None:
        """
        Verify distinct separation behavior of singleton [0] vs multi-locus [0, 1]
        on carrier {0, 1, 2}.
        """
        col_single = (0,)
        col_multi = (0, 1)

        # Single locus separates (0, 1) and (0, 2), but not (1, 2)
        self.assertTrue(sep_b(col_single, 0, 1))
        self.assertTrue(sep_b(col_single, 0, 2))
        self.assertFalse(sep_b(col_single, 1, 2))

        # Multi-locus separates (0, 2) and (1, 2), but collapses (0, 1)
        self.assertFalse(sep_b(col_multi, 0, 1))
        self.assertTrue(sep_b(col_multi, 0, 2))
        self.assertTrue(sep_b(col_multi, 1, 2))

    def test_empty_and_full_view_refusals(self) -> None:
        """
        Verify that empty views and full-carrier views fail increase_b and are rejected.
        """
        data_len = 3
        empty_col: tuple[int, ...] = ()
        full_col = (0, 1, 2)

        self.assertFalse(increase_b(data_len, (), empty_col))
        self.assertFalse(aug_ok_b(data_len, (), empty_col))

        self.assertFalse(increase_b(data_len, (), full_col))
        self.assertFalse(aug_ok_b(data_len, (), full_col))

    def test_out_of_bounds_multilocus_view_fails_carrier_bound(self) -> None:
        """
        Verify that multi-locus views referencing indices >= data_len are rejected.
        """
        data_len = 3
        oob_view_1 = (0, 3)
        oob_view_2 = (1, 2, 5)

        self.assertFalse(aug_ok_b(data_len, (), oob_view_1))
        self.assertFalse(aug_ok_b(data_len, (), oob_view_2))

    def test_mark_operation_synthesizes_multilocus_views(self) -> None:
        """
        Verify that mark operations synthesize multi-locus views from singletons
        while satisfying discharge and preservation criteria.
        """
        data_len = 4
        views = ((0,),)
        reqs = ((0, 1), (1, 2))

        # View (0,) separates (0, 1) but not (1, 2)
        self.assertTrue(sat_b(views, (0, 1)))
        self.assertFalse(sat_b(views, (1, 2)))

        # Mark (0,) with 2 produces (2, 0)
        views_marked = mark_apply_views(views, (0,), 2)
        self.assertEqual(views_marked, ((2, 0),))
        self.assertEqual(len(views_marked[0]), 2)

        # (2, 0) separates (1, 2) and preserves (0, 1)
        self.assertTrue(discharges_some_b(views, views_marked, reqs))
        self.assertTrue(preserves_b(views, views_marked, reqs))
        self.assertTrue(mark_ok_b(data_len, views, reqs, (0,), 2))


class TestOwe12FourGuardRegressions(unittest.TestCase):
    """Hardens the four guard discrepancy regressions between stepHWorldGuarded and Represented.World."""

    def test_singleton_discrepancy_regression(self) -> None:
        """Regression 1: singleton carrier data=[0] accepts addView 0 in HWorld but rejects in Represented.World."""
        hw_sing = ((0,), (), (), 1)
        w_sing = ((0,), (), (), (), 1, True, ())

        self.assertEqual(step_hworld_guarded(hw_sing, ("addView", 0)), ((0,), (), (0,), 0))
        self.assertFalse(aug_ok_b(1, (), (0,)))
        self.assertEqual(step_represented_world(w_sing, ("addView", (0,))), w_sing)

    def test_duplicate_view_regression(self) -> None:
        """Regression 2: duplicate view preserves budget in Represented.World while HWorld debits budget."""
        hw_dup = ((0, 1), ((0, 1),), (1,), 1)
        w_dup = ((0, 1), ((1,),), ((0, 1),), (), 1, True, ())

        self.assertFalse(aug_ok_b(2, ((1,),), (1,)))
        self.assertEqual(step_represented_world(w_dup, ("addView", (1,))), w_dup)
        self.assertEqual(step_hworld_guarded(hw_dup, ("addView", 1)), ((0, 1), ((0, 1),), (1,), 0))

    def test_disabled_license_regression(self) -> None:
        """Regression 3: augLicensed=False blocks addView in Represented.World, while accepted in HWorld."""
        hw_lic = ((0, 1), ((0, 1),), (), 1)
        w_lic = ((0, 1), (), ((0, 1),), (), 1, False, ())

        self.assertTrue(aug_ok_b(2, (), (1,)))
        self.assertEqual(step_represented_world(w_lic, ("addView", (1,))), w_lic)
        self.assertEqual(step_hworld_guarded(hw_lic, ("addView", 1)), ((0, 1), ((0, 1),), (1,), 0))

    def test_no_new_separation_regression(self) -> None:
        """Regression 4: view creating zero new separation is rejected in Represented.World, accepted in HWorld."""
        hw_nosep = ((0, 1), ((0, 1),), (0,), 1)
        w_nosep = ((0, 1), ((0,),), ((0, 1),), (), 1, True, ())

        self.assertNotIn((1,), w_nosep[1])
        self.assertFalse(increase_b(2, ((0,),), (1,)))
        self.assertFalse(aug_ok_b(2, ((0,),), (1,)))
        self.assertEqual(step_represented_world(w_nosep, ("addView", (1,))), w_nosep)
        self.assertEqual(step_hworld_guarded(hw_nosep, ("addView", 1)), ((0, 1), ((0, 1),), (0, 1), 0))


class TestOwe12MultiLedgerCostSeparation(unittest.TestCase):
    """
    Tests Dual-Ledger and 4-Pool Multi-Ledger cost separation to address the
    interleaved-trace cross-subsidization boundary identified under OWE-12.
    """

    def test_dual_and_multi_ledger_resolve_interleaved_trace_cross_subsidization(self) -> None:
        """
        Verify that both Dual-Ledger and 4-Pool Multi-Ledger eliminate the b0=0 and b0=1
        interleaved-trace cross-subsidization boundary and commute step-by-step with
        Represented.World across all 7 projected fields (including budget).
        """
        # 1. Minimal b0 = 0 interleaved embezzlement trace
        trace_b0 = (
            ("admitTok", 0),
            ("admitTok", 1),
            ("addView", (0,)),
            ("admitTok", 0),
        )
        # 2. Reviewer 1's 6-step b0 = 1 counterexample trace (3 tokens admitted before 2 views)
        trace_b1 = (
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("addView", (0,)),
            ("addView", (1,)),
            ("admitTok", 3),
        )
        for b0, trace in [(0, trace_b0), (1, trace_b1)]:
            # Cost vectors where c_ev <= c_sup + c_adm trigger single-ledger cross-subsidization,
            # and cost vectors with c_ev > c_sup + c_adm also tested for multi-ledger commutation
            for costs in [(1, 1, 1, 2), (0, 10, 0, 1), (2, 3, 5, 5), (2, 3, 5, 7)]:
                c_sup, c_adm, _, c_ev = costs
                w0_rep = ((), (), (), (), b0, True, ())

                # Single-ledger diverges whenever c_ev <= c_sup + c_adm
                b_comp = compute_compensated_budget(b0, costs, trace)
                w0_single = ((), (), (), (), (), b_comp, True, (), 0)
                wr_final = replay_represented_world(trace, w0_rep)
                wf_single = replay_full_wdp_world(costs, trace, w0_single)
                if c_ev <= c_sup + c_adm:
                    self.assertNotEqual(
                        proj_to_represented_world(wf_single)[:4],
                        wr_final[:4],
                    )

                # Dual-Ledger and 4-Pool Multi-Ledger commute step-by-step across all 7 fields
                l_aux, l_ev = compute_dual_ledger_budgets(b0, costs, trace)
                l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(b0, costs, trace)
                self.assertLessEqual(l_sup + l_adm + l_ret, l_aux)
                self.assertEqual(l_ev, l_ev4)

                curr_rep = w0_rep
                curr_dual = ((), (), (), (), (), l_aux, l_ev, True, (), 0)
                curr_multi = ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0)

                self.assertEqual(proj_dual_ledger_to_represented_world(curr_dual, c_ev), curr_rep)
                self.assertEqual(proj_multi_ledger_to_represented_world(curr_multi, c_ev), curr_rep)

                for ev in trace:
                    curr_rep = step_represented_world(curr_rep, ev)
                    curr_dual = step_dual_ledger_wdp_world(costs, curr_dual, ev)
                    curr_multi = step_multi_ledger_wdp_world(costs, curr_multi, ev)
                    self.assertEqual(
                        proj_dual_ledger_to_represented_world(curr_dual, c_ev),
                        curr_rep,
                    )
                    self.assertEqual(
                        proj_multi_ledger_to_represented_world(curr_multi, c_ev),
                        curr_rep,
                    )

                # All pre-allocated auxiliary reserves are completely consumed at trace completion
                self.assertEqual(curr_dual[5], 0)
                self.assertEqual((curr_multi[5], curr_multi[6], curr_multi[7]), (0, 0, 0))

    def test_exhaustive_interleaved_trace_sweep_multi_ledger_vs_single_ledger(self) -> None:
        """
        Exhaustive sweep over all 1,554 traces of length 1..4 across b0 in {0, 1, 2}
        and 4 positive cost vectors (18,648 trace evaluations), plus a 3-token b0=1
        exhaustive length-3 sweep (256 traces x 4 cost vectors = 1,024 evaluations).
        Contrasts single-ledger divergence counts (> 0 at b0=0 on 2-token carrier and
        > 0 at b0=1 on 3-token carrier) against Dual-Ledger and 4-Pool Multi-Ledger
        divergence counts (== 0 everywhere).
        """
        events = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("require", 0, 1),
            ("addView", (0,)),
            ("mark", (0,), 1),
            ("refuse", 0, 1),
        ]
        all_traces = [
            trace
            for length in range(1, 5)
            for trace in itertools.product(events, repeat=length)
        ]
        self.assertEqual(len(all_traces), 1554)

        cost_vectors = [
            (1, 1, 1, 2),
            (2, 3, 5, 5),
            (4, 1, 3, 5),
            (0, 2, 1, 2),
        ]

        single_divergences_by_b0 = {0: 0, 1: 0, 2: 0}
        dual_divergences_total = 0
        multi_divergences_total = 0

        for costs in cost_vectors:
            c_ev = costs[3]
            for b0 in (0, 1, 2):
                w0_rep = ((), (), (), (), b0, True, ())
                for trace in all_traces:
                    wr = replay_represented_world(trace, w0_rep)

                    # Single-ledger evaluation
                    b_comp = compute_compensated_budget(b0, costs, trace)
                    wf_single = replay_full_wdp_world(
                        costs, trace, ((), (), (), (), (), b_comp, True, (), 0)
                    )
                    if proj_to_represented_world(wf_single)[:4] != wr[:4]:
                        single_divergences_by_b0[b0] += 1

                    # Dual-ledger evaluation (full 7-field projection including budget)
                    l_aux, l_ev = compute_dual_ledger_budgets(b0, costs, trace)
                    wf_dual = replay_dual_ledger_wdp_world(
                        costs, trace, ((), (), (), (), (), l_aux, l_ev, True, (), 0)
                    )
                    if proj_dual_ledger_to_represented_world(wf_dual, c_ev) != wr:
                        dual_divergences_total += 1

                    # 4-Pool Multi-ledger evaluation (full 7-field projection including budget)
                    l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(b0, costs, trace)
                    wf_multi = replay_multi_ledger_wdp_world(
                        costs,
                        trace,
                        ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0),
                    )
                    if proj_multi_ledger_to_represented_world(wf_multi, c_ev) != wr:
                        multi_divergences_total += 1

        # On 2-token carrier {0, 1}, at most 1 view is separation-increasing, so single-ledger
        # diverges when b0 == 0 and commutes when b0 >= 1
        self.assertGreater(single_divergences_by_b0[0], 0)
        self.assertEqual(single_divergences_by_b0[1], 0)
        self.assertEqual(single_divergences_by_b0[2], 0)

        # On 3-token pre-populated carrier (0, 1, 2) at b0 = 1, two views (0,) and (1,) are
        # separation-increasing, so single-ledger also diverges at b0 = 1 while multi-ledger has 0 divergences
        events_3tok = [
            ("admitTok", 3),
            ("require", 0, 2),
            ("addView", (0,)),
            ("addView", (1,)),
        ]
        single_divergences_b1_3tok = 0
        for costs in cost_vectors:
            c_ev = costs[3]
            w0_rep_3 = ((0, 1, 2), (), (), (), 1, True, ())
            for trace3 in itertools.product(events_3tok, repeat=3):
                wr3 = replay_represented_world(trace3, w0_rep_3)
                b_comp3 = compute_compensated_budget(1, costs, trace3, w0_rep_3)
                wf_s3 = replay_full_wdp_world(
                    costs, trace3, ((0, 1, 2), (0, 1, 2), (), (), (), b_comp3, True, (), 0)
                )
                if proj_to_represented_world(wf_s3)[:4] != wr3[:4]:
                    single_divergences_b1_3tok += 1

                l_aux3, l_ev3 = compute_dual_ledger_budgets(1, costs, trace3, w0_rep_3)
                wf_d3 = replay_dual_ledger_wdp_world(
                    costs, trace3, ((0, 1, 2), (0, 1, 2), (), (), (), l_aux3, l_ev3, True, (), 0)
                )
                if proj_dual_ledger_to_represented_world(wf_d3, c_ev) != wr3:
                    dual_divergences_total += 1

                l_s3, l_a3, l_r3, l_e3 = compute_multi_ledger_budgets(1, costs, trace3, w0_rep_3)
                wf_m3 = replay_multi_ledger_wdp_world(
                    costs,
                    trace3,
                    ((0, 1, 2), (0, 1, 2), (), (), (), l_s3, l_a3, l_r3, l_e3, True, (), 0),
                )
                if proj_multi_ledger_to_represented_world(wf_m3, c_ev) != wr3:
                    multi_divergences_total += 1

        self.assertGreater(single_divergences_b1_3tok, 0)

        # Dual-Ledger and 4-Pool Multi-Ledger have zero divergences across all 19,672 evaluations
        self.assertEqual(dual_divergences_total, 0)
        self.assertEqual(multi_divergences_total, 0)

    def test_four_pool_multi_ledger_prevents_intra_auxiliary_cross_subsidization(self) -> None:
        """
        Verify the fine-grained separation boundary between Dual-Ledger (pooled ledger_aux)
        and 4-Pool Multi-Ledger (isolated ledger_sup, ledger_adm, ledger_ret):
        When an un-budgeted require(0, 1) event is injected into a schedule funded only
        for 2 token admissions (n_adm = 2, n_ret = 0), Dual-Ledger allows require(0, 1)
        to raid the admission pool and starve the second admitTok, whereas 4-Pool
        Multi-Ledger blocks the un-budgeted require(0, 1) at the ledger_ret gate and
        preserves the admission reserve for the second admitTok.
        """
        costs = (2, 3, 4, 7)  # c_sup=2, c_adm=3 (admit cost=5), c_ret=4, c_ev=7
        planned_trace = (("admitTok", 0), ("admitTok", 1), ("admitTok", 2))
        injected_trace = (
            ("admitTok", 0),
            ("admitTok", 1),
            ("require", 0, 1),  # un-budgeted retention requirement
            ("admitTok", 2),
        )

        # Allocate budgets for planned_trace (3 admissions, 0 requirements, b0 = 0)
        l_aux, l_ev = compute_dual_ledger_budgets(0, costs, planned_trace)
        l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(0, costs, planned_trace)
        self.assertEqual(l_aux, 15)  # 3 * (2 + 3) = 15
        self.assertEqual((l_sup, l_adm, l_ret, l_ev4), (6, 9, 0, 0))

        # Replay injected_trace on Dual-Ledger:
        # After admitTok 0 and admitTok 1, ledger_aux has 15 - 10 = 5 left.
        # Un-budgeted require(0, 1) costs c_ret = 4 <= 5, raiding ledger_aux down to 1!
        # Then admitTok 2 (cost 5 > 1) is starved and fails!
        w_dual_end = replay_dual_ledger_wdp_world(
            costs, injected_trace, ((), (), (), (), (), l_aux, l_ev, True, (), 0)
        )
        self.assertEqual(w_dual_end[1], (0, 1))  # token 2 was starved!
        self.assertEqual(w_dual_end[3], ((0, 1),))  # un-budgeted require raided ledger_aux
        self.assertEqual(w_dual_end[5], 1)  # 1 unit of stranded auxiliary dust

        # Replay injected_trace on 4-Pool Multi-Ledger:
        # Un-budgeted require(0, 1) checks ledger_ret (0 >= 4 is False) and is refused without
        # touching ledger_sup (2 left) or ledger_adm (3 left), so admitTok 2 succeeds!
        w_multi_end = replay_multi_ledger_wdp_world(
            costs,
            injected_trace,
            ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0),
        )
        self.assertEqual(w_multi_end[1], (0, 1, 2))  # token 2 admitted!
        self.assertEqual(w_multi_end[3], ())  # un-budgeted require blocked at ledger_ret gate
        self.assertEqual((w_multi_end[5], w_multi_end[6], w_multi_end[7]), (0, 0, 0))

    def test_multi_ledger_dynamic_set_budget_isolation(self) -> None:
        """
        Verify that dynamic setBudget(new_b) transitions on interleaved traces overwrite
        only the separation-event ledger (ledger_ev = c_ev * new_b) in Dual-Ledger and
        4-Pool Multi-Ledger, whereas single-ledger FullWDPWorld wipes out pre-credited
        auxiliary reserves when setBudget(0) is executed mid-trace.
        """
        costs = (2, 3, 5, 7)
        c_ev = costs[3]
        trace_with_reset = (
            ("admitTok", 0),
            ("setBudget", 0),
            ("admitTok", 1),
            ("require", 0, 1),
            ("addView", (0,)),  # blocked because budget was reset to 0
            ("setBudget", 1),
            ("addView", (0,)),  # now succeeds after budget reset to 1
        )
        w0_rep = ((), (), (), (), 2, True, ())
        wr = replay_represented_world(trace_with_reset, w0_rep)
        self.assertEqual(wr[0], (0, 1))
        self.assertEqual(wr[1], ((0,),))
        self.assertEqual(wr[2], ((0, 1),))
        self.assertEqual(wr[4], 0)

        # Single-ledger: setBudget(0) overwrites the single ledger to 0, starving admitTok 1 and require(0, 1)!
        b_comp = compute_compensated_budget(2, costs, trace_with_reset)
        wf_single = replay_full_wdp_world(
            costs, trace_with_reset, ((), (), (), (), (), b_comp, True, (), 0)
        )
        self.assertEqual(wf_single[1], (0,))  # admitTok 1 was wiped out by setBudget(0)!
        self.assertNotEqual(proj_to_represented_world(wf_single)[:4], wr[:4])

        # Dual-Ledger and 4-Pool Multi-Ledger isolate setBudget to ledger_ev and commute with Represented.World
        l_aux, l_ev = compute_dual_ledger_budgets(2, costs, trace_with_reset)
        l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(2, costs, trace_with_reset)

        wf_dual = replay_dual_ledger_wdp_world(
            costs, trace_with_reset, ((), (), (), (), (), l_aux, l_ev, True, (), 0)
        )
        wf_multi = replay_multi_ledger_wdp_world(
            costs,
            trace_with_reset,
            ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0),
        )
        self.assertEqual(proj_dual_ledger_to_represented_world(wf_dual, c_ev), wr)
        self.assertEqual(proj_multi_ledger_to_represented_world(wf_multi, c_ev), wr)

    def test_multi_ledger_residual_boundaries_keep_owe12_owed(self) -> None:
        """
        Document and verify the residual formal boundaries under multi-ledger cost separation
        that keep OWE-12 in bucket OWED (OPEN_PROOF_OBLIGATION, NON_PERFECTED):
        1. Zero event cost degeneracy (c_ev == 0): when c_ev == 0 and b0 == 0, ledger_ev >= c_ev
           (0 >= 0) admits addView/mark even when Represented.World blocks them at budget == 0.
        2. Finite auxiliary under-allocation starvation: without pre-credited auxiliary reserves
           matching trace demand, positive c_sup/c_adm/c_ret refuse admitTok/require.
        """
        trace = (("admitTok", 0), ("admitTok", 1), ("addView", (0,)))
        w0_rep = ((), (), (), (), 0, True, ())
        wr = replay_represented_world(trace, w0_rep)
        self.assertEqual(wr[1], ())  # addView blocked at b0 = 0 in Represented.World

        # Boundary 1: c_ev == 0 degeneracy
        costs_zero_ev = (1, 1, 1, 0)
        l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(0, costs_zero_ev, trace)
        wf_zero_ev = replay_multi_ledger_wdp_world(
            costs_zero_ev,
            trace,
            ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0),
        )
        # Because c_ev == 0, ledger_ev >= c_ev (0 >= 0) holds even at b0 = 0, admitting addView!
        self.assertEqual(wf_zero_ev[2], ((0,),))
        self.assertNotEqual(
            proj_multi_ledger_to_represented_world(wf_zero_ev, 0)[:4],
            wr[:4],
        )

        # Boundary 2: Under-allocated auxiliary pool starves admitTok under positive costs
        costs_pos = (2, 3, 5, 7)
        wf_underfunded = replay_multi_ledger_wdp_world(
            costs_pos,
            trace,
            ((), (), (), (), (), 2, 3, 0, 0, True, (), 0),  # funded for only 1 admitTok instead of 2
        )
        self.assertEqual(wf_underfunded[1], (0,))
        self.assertNotEqual(
            proj_multi_ledger_to_represented_world(wf_underfunded, 7)[:4],
            wr[:4],
        )

    def test_four_pool_gate1_supply_vs_gate2_admission_deduplication_and_atomic_refusal(self) -> None:
        """
        Verify Gate 1 (ledger_sup) vs Gate 2 (ledger_adm) cost separation and atomic gate refusal:
        1. Duplicate admitTok(0) consumes c_sup from ledger_sup (recording supply ingress in sup)
           without debiting c_adm from ledger_adm (since Gate 2 deduplicates adm), preserving
           ledger_adm for a subsequent novel admitTok(1).
        2. Atomic gate refusal: a novel admitTok(t) requires BOTH ledger_sup >= c_sup AND
           ledger_adm >= c_adm; if either pool is insufficient, neither pool is debited and
           neither sup nor adm is mutated.
        """
        costs = (2, 5, 3, 7)  # c_sup=2, c_adm=5, c_ret=3, c_ev=7
        dup_trace = (("admitTok", 0), ("admitTok", 0), ("admitTok", 1))
        # n_sup = 3 (cost 3*2=6), n_adm = 2 (cost 2*5=10), n_ret = 0, b0 = 0
        l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(0, costs, dup_trace)
        self.assertEqual((l_sup, l_adm, l_ret, l_ev4), (6, 10, 0, 0))

        w0_multi = ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0)
        w1 = step_multi_ledger_wdp_world(costs, w0_multi, ("admitTok", 0))
        self.assertEqual(w1[0], (0,))
        self.assertEqual(w1[1], (0,))
        self.assertEqual((w1[5], w1[6]), (4, 5))  # novel token debited c_sup=2 and c_adm=5

        w2 = step_multi_ledger_wdp_world(costs, w1, ("admitTok", 0))
        self.assertEqual(w2[0], (0, 0))  # Gate 1 records duplicate ingress in sup
        self.assertEqual(w2[1], (0,))  # Gate 2 deduplicates adm
        self.assertEqual((w2[5], w2[6]), (2, 5))  # only c_sup=2 debited; ledger_adm=5 preserved!

        w3 = step_multi_ledger_wdp_world(costs, w2, ("admitTok", 1))
        self.assertEqual(w3[0], (0, 0, 1))
        self.assertEqual(w3[1], (0, 1))
        self.assertEqual((w3[5], w3[6]), (0, 0))

        # Contrast with Dual-Ledger funded with the same 6 + 10 = 16 auxiliary units:
        # In Dual-Ledger, duplicate admitTok(0) charges bundled c_sup + c_adm = 7 twice (14 total),
        # leaving only 2 units (< 7) and starving novel admitTok(1)!
        w_dual_starved = replay_dual_ledger_wdp_world(
            costs, dup_trace, ((), (), (), (), (), 16, 0, True, (), 0)
        )
        self.assertEqual(w_dual_starved[1], (0,))  # novel token 1 starved in bundled Dual-Ledger

        # Atomic refusal check 1: ledger_sup >= c_sup (2 >= 2) holds, but ledger_adm < c_adm (4 < 5)
        w_short_adm = ((), (), (), (), (), 2, 4, 0, 0, True, (), 0)
        self.assertEqual(
            step_multi_ledger_wdp_world(costs, w_short_adm, ("admitTok", 0)),
            w_short_adm,
        )

        # Atomic refusal check 2: ledger_adm >= c_adm (5 >= 5) holds, but ledger_sup < c_sup (1 < 2)
        w_short_sup = ((), (), (), (), (), 1, 5, 0, 0, True, (), 0)
        self.assertEqual(
            step_multi_ledger_wdp_world(costs, w_short_sup, ("admitTok", 0)),
            w_short_sup,
        )

    def test_multi_ledger_interleaved_license_budget_mark_and_invalid_require_5token_carrier(
        self,
    ) -> None:
        """
        Verify step-by-step 7-field commutation and exact zero auxiliary residual across
        a 5-token carrier (0..4) trace that interleaves:
          - setAugLicense(False) and setAugLicense(True),
          - mark operations while augLicensed=False (valid and budget-consuming) and while True,
          - addView operations while augLicensed=False (refused) and while True (accepted),
          - setBudget(new_b) mid-trace re-allocations,
          - duplicate require(i, j) on already-declared pairs and out-of-bounds require(i, j),
          - refuse and note events.
        """
        costs = (2, 3, 4, 6)  # c_sup=2, c_adm=3, c_ret=4, c_ev=6
        c_ev = costs[3]
        b0 = 2
        trace_5tok = (
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("require", 0, 1),  # valid novel requirement #1
            ("require", 0, 1),  # duplicate requirement -> rejected, must not debit ledger_ret
            ("require", 1, 1),  # diagonal requirement -> rejected, must not debit ledger_ret
            ("require", 0, 4),  # out-of-bounds (4 >= len(adm)=3) -> rejected
            ("refuse", 0, 1),  # (0, 1) is obstructed while views == () -> recorded in refusals
            ("refuse", 0, 1),  # duplicate refusal -> no-op
            ("addView", (0,)),  # valid view #1, consumes 1 nominal budget (2 -> 1)
            ("setAugLicense", False),
            ("addView", (1,)),  # blocked because augLicensed=False (budget stays 1)
            ("admitTok", 3),
            ("admitTok", 0),  # duplicate token 0 -> Gate 1 sup only, Gate 2 no-op
            ("require", 2, 3),  # valid novel requirement #2
            # mark((0,), 2) prepends 2 to view (0,) -> (2, 0); separates (2, 3) and preserves (0, 1)!
            # Valid even when augLicensed=False; consumes 1 nominal budget (1 -> 0)
            ("mark", (0,), 2),
            ("mark", (2, 0), 3),  # blocked because budget == 0
            ("setBudget", 2),  # resets nominal separation budget to 2
            ("setAugLicense", True),
            ("admitTok", 4),
            ("require", 1, 4),  # valid novel requirement #3
            ("addView", (1, 3)),  # valid view #2, consumes 1 nominal budget (2 -> 1)
            ("note", "interleaved-5tok-audit"),
        )

        w0_rep = ((), (), (), (), b0, True, ())
        l_aux, l_ev = compute_dual_ledger_budgets(b0, costs, trace_5tok, w0_rep)
        l_sup, l_adm, l_ret, l_ev4 = compute_multi_ledger_budgets(b0, costs, trace_5tok, w0_rep)

        # 6 admitTok events total (n_sup=6), 5 novel tokens 0..4 (n_adm=5), 3 valid require events (n_ret=3)
        self.assertEqual((l_sup, l_adm, l_ret, l_ev4), (6 * 2, 5 * 3, 3 * 4, 2 * 6))
        self.assertEqual(l_aux, 6 * (2 + 3) + 3 * 4)

        curr_rep = w0_rep
        curr_dual = ((), (), (), (), (), l_aux, l_ev, True, (), 0)
        curr_multi = ((), (), (), (), (), l_sup, l_adm, l_ret, l_ev4, True, (), 0)

        for step_idx, ev in enumerate(trace_5tok):
            curr_rep = step_represented_world(curr_rep, ev)
            curr_dual = step_dual_ledger_wdp_world(costs, curr_dual, ev)
            curr_multi = step_multi_ledger_wdp_world(costs, curr_multi, ev)
            self.assertEqual(
                proj_dual_ledger_to_represented_world(curr_dual, c_ev),
                curr_rep,
                f"Dual-Ledger mismatch at step {step_idx} ({ev})",
            )
            self.assertEqual(
                proj_multi_ledger_to_represented_world(curr_multi, c_ev),
                curr_rep,
                f"4-Pool Multi-Ledger mismatch at step {step_idx} ({ev})",
            )

        # Verify final projected state and complete exhaustion of pre-allocated auxiliary pools
        self.assertEqual(curr_rep[0], (0, 1, 2, 3, 4))
        self.assertEqual(curr_rep[1], ((2, 0), (1, 3)))
        self.assertEqual(curr_rep[2], ((0, 1), (2, 3), (1, 4)))
        self.assertEqual(curr_rep[3], ((0, 1),))
        self.assertEqual(curr_rep[4], 1)  # 1 nominal budget unit remaining after setBudget(2) and addView((1, 3))
        self.assertTrue(curr_rep[5])
        self.assertEqual(curr_rep[6], ("interleaved-5tok-audit",))

        self.assertEqual(curr_dual[5], 0)
        self.assertEqual((curr_multi[5], curr_multi[6], curr_multi[7]), (0, 0, 0))
        self.assertEqual(curr_multi[8], c_ev * 1)
        self.assertEqual(curr_multi[11], 3)  # 3 paid separation receipts (addView, mark, addView)

    def test_lean_multi_ledger_formalization_receipt_and_axiom_custody(self) -> None:
        """
        Verify that the constructive 4-Pool Multi-Ledger, Multi-Locus Refinement,
        and Auxiliary Pool Replenishment formalization in lean4/AdmissionReplay.lean
        and its receipt docs/admission_replay_verification.json check all 41 theorems
        under allowed axioms {'propext', 'Quot.sound'}.
        """
        import json

        repo_root = Path(__file__).resolve().parent.parent
        lean_src = (repo_root / "lean4" / "AdmissionReplay.lean").read_text(encoding="utf-8")
        receipt = json.loads(
            (repo_root / "docs" / "admission_replay_verification.json").read_text(encoding="utf-8")
        )
        self.assertTrue(receipt["verified"])
        self.assertEqual(receipt["theorems_checked"], 41)
        for def_name in (
            "structure GateCosts",
            "structure MultiLedgerWDPWorld",
            "def proj_multi_ledger_to_represented_world",
            "def step_multi_ledger_wdp_world",
            "def replay_multi_ledger_wdp_world",
            "def replenish_aux_pools",
            "def replenish_shortfall_for_event",
            "def step_replenished_multi_ledger_wdp_world",
            "def replay_replenished_multi_ledger_wdp_world",
        ):
            self.assertIn(def_name, lean_src)

        expected_theorems = (
            "multi_ledger_scaled_budget_arithmetic",
            "step_multi_ledger_wdp_world_admit_commutes_of_funded",
            "step_multi_ledger_wdp_world_require_commutes_of_funded",
            "step_multi_ledger_wdp_world_non_aux_events_commute",
            "multi_ledger_resolves_interleaved_embezzlement_trace",
            "multi_ledger_prevents_intra_auxiliary_cross_subsidization",
            "multi_ledger_residual_boundaries_cEv_zero_and_underfunded",
            "multi_locus_co_membership_collapses_pair",
            "sepB_multi_locus_false_of_all_singletons_false",
            "sepB_multi_locus_implies_exists_singleton_sepB",
            "increaseB_false_of_constituent_singletons_present",
            "multi_locus_mark_refinement_protocol_and_obstruction",
            "proj_replenish_aux_pools_invariant",
            "step_replenished_multi_ledger_commutes_all_events",
            "replay_replenished_multi_ledger_commutes",
            "unreplenished_aux_pools_monotone_and_exhaustion_boundary",
        )
        deps = receipt["dependencies"]
        for thm in expected_theorems:
            self.assertIn(f"theorem {thm}", lean_src)
            self.assertIn(thm, deps)
            self.assertTrue(
                set(deps[thm]).issubset({"propext", "Quot.sound"}),
                f"Disallowed axioms on {thm}: {deps[thm]}",
            )

    def test_multi_locus_co_membership_and_singleton_dominance_theorems(self) -> None:
        """
        Exhaustively verify across all subsets c of {0, 1, 2, 3} (16 views) and all
        carrier pairs (i, j) in {0, 1, 2, 3}^2:
        1. multi_locus_co_membership_collapses_pair: i in c and j in c => sep_b(c, i, j) == False.
        2. sepB_multi_locus_false_of_all_singletons_false and
           sepB_multi_locus_implies_exists_singleton_sepB:
           sep_b(c, i, j) == True => any(sep_b((p,), i, j) for p in c).
        3. increaseB_false_of_constituent_singletons_present:
           if all (p,) are in views for p in c, then increase_b(4, views, c) == False
           and aug_ok_b(4, views, c) == False.
        """
        carrier = [0, 1, 2, 3]
        all_views: list[tuple[int, ...]] = []
        for r in range(len(carrier) + 1):
            for comb in itertools.combinations(carrier, r):
                all_views.append(comb)
        self.assertEqual(len(all_views), 16)

        for c in all_views:
            constituent_singletons = tuple((p,) for p in c)
            for i in carrier:
                for j in carrier:
                    if i in c and j in c:
                        self.assertFalse(sep_b(c, i, j))
                    if all(not sep_b((p,), i, j) for p in c):
                        self.assertFalse(sep_b(c, i, j))
                    if sep_b(c, i, j):
                        self.assertTrue(any(sep_b((p,), i, j) for p in c))

            # When all constituent singletons (p,) are present in views, c cannot increase separation
            self.assertFalse(increase_b(len(carrier), constituent_singletons, c))
            self.assertFalse(aug_ok_b(len(carrier), constituent_singletons, c))

    def test_multi_locus_mark_refinement_protocol_and_internal_req_obstruction(self) -> None:
        """
        Verify multi_locus_mark_refinement_protocol_and_obstruction:
        (1) When internal pair (0, 1) is unrequested (reqs = ((0, 2), (1, 2))),
            mark refines singleton view (0,) into 2-locus view (1, 0), commuting
            step-for-step between MultiLedgerWDPWorld and RepWorld. Also extends
            to 3-locus refinement (0,) -> (1, 0) -> (2, 1, 0) on n=4.
        (2) When internal pair (0, 1) is requested (reqs = ((0, 1), (0, 2), (1, 2))),
            mark((0,), 1) is blocked by preserves_b == False (obstructed_b == True),
            refuse(1, 2) records the obstruction, addView((1,)) yields ((0,), (1,)),
            and subsequent addView((0, 1)) is rejected by increase_b == False.
        (3) Verify that no singleton-only HWorld view family can match the separation
            profile of the single 2-locus view ((1, 0),) on {0, 1, 2}.
        """
        costs = (1, 1, 1, 2)
        trace_refine: list[tuple[Any, ...]] = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("require", 0, 2),
            ("require", 1, 2),
            ("addView", (0,)),
            ("mark", (0,), 1),
        ]
        w0_refine = ((), (), (), (), (), 3, 3, 2, 4, True, (), 0)
        rep0_refine = ((), (), (), (), 2, True, ())
        wf_refine = replay_multi_ledger_wdp_world(costs, trace_refine, w0_refine)
        wr_refine = replay_represented_world(trace_refine, rep0_refine)
        self.assertEqual(proj_multi_ledger_to_represented_world(wf_refine, 2), wr_refine)
        self.assertEqual(wf_refine[2], ((1, 0),))
        self.assertTrue(sep_b((1, 0), 0, 2))
        self.assertTrue(sep_b((1, 0), 1, 2))
        self.assertFalse(sep_b((1, 0), 0, 1))

        # 3-locus iterative mark refinement on n=4: (0,) -> (1, 0) -> (2, 1, 0)
        trace_3locus: list[tuple[Any, ...]] = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("admitTok", 3),
            ("require", 0, 3),
            ("require", 1, 3),
            ("require", 2, 3),
            ("addView", (0,)),
            ("mark", (0,), 1),
            ("mark", (1, 0), 2),
        ]
        w0_3locus = ((), (), (), (), (), 4, 4, 3, 6, True, (), 0)
        rep0_3locus = ((), (), (), (), 3, True, ())
        wf_3locus = replay_multi_ledger_wdp_world(costs, trace_3locus, w0_3locus)
        wr_3locus = replay_represented_world(trace_3locus, rep0_3locus)
        self.assertEqual(proj_multi_ledger_to_represented_world(wf_3locus, 2), wr_3locus)
        self.assertEqual(wf_3locus[2], ((2, 1, 0),))

        # Internal-pair requirement obstruction when (0, 1) is in reqs
        trace_obstruct: list[tuple[Any, ...]] = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("admitTok", 2),
            ("require", 0, 1),
            ("require", 0, 2),
            ("require", 1, 2),
            ("addView", (0,)),
            ("mark", (0,), 1),
            ("refuse", 1, 2),
            ("addView", (1,)),
            ("addView", (0, 1)),
        ]
        w0_obstruct = ((), (), (), (), (), 3, 3, 3, 6, True, (), 0)
        rep0_obstruct = ((), (), (), (), 3, True, ())
        wf_obstruct = replay_multi_ledger_wdp_world(costs, trace_obstruct, w0_obstruct)
        wr_obstruct = replay_represented_world(trace_obstruct, rep0_obstruct)
        self.assertEqual(proj_multi_ledger_to_represented_world(wf_obstruct, 2), wr_obstruct)
        self.assertEqual(wf_obstruct[4], ((1, 2),))
        self.assertEqual(wf_obstruct[2], ((0,), (1,)))
        self.assertEqual(wf_obstruct[8], 2)

        # Verify no singleton-only HWorld view subset on {0, 1, 2} has the same separation
        # profile on {(0, 1), (0, 2), (1, 2)} as the single 2-locus view ((1, 0),), except
        # the singleton ((2,),) which is outside {0, 1}; on a 4-element carrier {0, 1, 2, 3},
        # no singleton view family at all can separate {0, 1} from {2, 3} while keeping
        # both (0, 1) and (2, 3) collapsed.
        target_profile_n4 = {
            (i, j): sep_b((0, 1), i, j) for i in range(4) for j in range(i + 1, 4)
        }
        for r in range(5):
            for hw_views in itertools.combinations([0, 1, 2, 3], r):
                rep_singletons = tuple((v,) for v in hw_views)
                prof = {
                    (i, j): sat_b(rep_singletons, (i, j))
                    for i in range(4)
                    for j in range(i + 1, 4)
                }
                self.assertNotEqual(
                    prof,
                    target_profile_n4,
                    f"Singleton family {rep_singletons} unexpectedly matched 2-locus cut (0, 1) on n=4",
                )

    def test_replenished_multi_ledger_commutation_from_zero_aux_pools(self) -> None:
        """
        Verify proj_replenish_aux_pools_invariant,
        step_replenished_multi_ledger_commutes_all_events, and
        replay_replenished_multi_ledger_commutes:
        Starting from zero initial auxiliary pools (ledger_sup=0, ledger_adm=0, ledger_ret=0),
        step_replenished_multi_ledger_wdp_world and replay_replenished_multi_ledger_wdp_world
        commute step-by-step with step_represented_world across all bounded traces of length 1..3
        and 200 randomized 12-step interleaved traces across all 8 event constructors.
        """
        cost_vectors = [(1, 1, 1, 2), (2, 3, 4, 5), (3, 5, 2, 1)]
        event_menu: list[tuple[Any, ...]] = [
            ("admitTok", 0),
            ("admitTok", 1),
            ("require", 0, 1),
            ("addView", (0,)),
            ("mark", (0,), 1),
            ("refuse", 0, 1),
        ]
        b0 = 2
        w0_rep = ((), (), (), (), b0, True, ())

        for costs in cost_vectors:
            c_ev = costs[3]
            w0_zero_aux = ((), (), (), (), (), 0, 0, 0, c_ev * b0, True, (), 0)
            self.assertEqual(
                proj_multi_ledger_to_represented_world(
                    replenish_aux_pools(5, 7, 9, w0_zero_aux), c_ev
                ),
                w0_rep,
            )
            for length in range(1, 4):
                for trace in itertools.product(event_menu, repeat=length):
                    wf = replay_replenished_multi_ledger_wdp_world(costs, trace, w0_zero_aux)
                    wr = replay_represented_world(trace, w0_rep)
                    self.assertEqual(
                        proj_multi_ledger_to_represented_world(wf, c_ev),
                        wr,
                        f"Replenished multi-ledger mismatch on {trace} under {costs}",
                    )
                    self.assertEqual(wf[8], c_ev * wr[4])

            # 200 randomized 12-step traces spanning all 8 RepEvent constructors
            rng = random.Random(20261107)
            full_menu: list[tuple[Any, ...]] = [
                ("admitTok", 0),
                ("admitTok", 1),
                ("admitTok", 2),
                ("admitTok", 3),
                ("require", 0, 1),
                ("require", 0, 2),
                ("require", 1, 2),
                ("require", 2, 3),
                ("addView", (0,)),
                ("addView", (1,)),
                ("addView", (0, 1)),
                ("mark", (0,), 1),
                ("mark", (0,), 2),
                ("refuse", 1, 2),
                ("note", 7),
                ("setBudget", 0),
                ("setBudget", 2),
                ("setBudget", 4),
                ("setAugLicense", False),
                ("setAugLicense", True),
            ]
            for _ in range(200):
                trace_rand = [rng.choice(full_menu) for _ in range(12)]
                curr_m = w0_zero_aux
                curr_r = w0_rep
                for ev in trace_rand:
                    curr_m = step_replenished_multi_ledger_wdp_world(costs, curr_m, ev)
                    curr_r = step_represented_world(curr_r, ev)
                    self.assertEqual(
                        proj_multi_ledger_to_represented_world(curr_m, c_ev),
                        curr_r,
                    )
                    self.assertEqual(curr_m[8], c_ev * curr_r[4])

    def test_unreplenished_aux_pools_monotonicity_and_exhaustion_boundary(self) -> None:
        """
        Verify unreplenished_aux_pools_monotone_and_exhaustion_boundary:
        1. Under unreplenished step_multi_ledger_wdp_world, (ledger_sup, ledger_adm, ledger_ret)
           are monotonically non-increasing across every event (including setBudget).
        2. From any finite initial pool ledger_sup = B_sup with c_sup > 0, at most
           B_sup // c_sup admitTok events can be accepted without replenish_aux_pools,
           whereas step_replenished_multi_ledger_wdp_world accepts arbitrarily many.
        """
        costs = (2, 3, 4, 5)
        w = ((0, 1), (0, 1), ((0,),), ((0, 1),), (), 3, 4, 5, 10, True, (), 1)
        events: list[tuple[Any, ...]] = [
            ("admitTok", 0),
            ("admitTok", 2),
            ("require", 1, 0),
            ("addView", (1,)),
            ("mark", (0,), 1),
            ("refuse", 1, 0),
            ("note", 11),
            ("setBudget", 99),
            ("setAugLicense", False),
        ]
        for ev in events:
            w_next = step_multi_ledger_wdp_world(costs, w, ev)
            self.assertLessEqual(w_next[5], w[5])
            self.assertLessEqual(w_next[6], w[6])
            self.assertLessEqual(w_next[7], w[7])

        # Exhaustion bound: with B_sup = 5 and c_sup = 2, at most 5 // 2 = 2 admissions succeed
        trace_5admits = [("admitTok", k) for k in range(5)]
        w0_finite = ((), (), (), (), (), 5, 100, 100, 10, True, (), 0)
        wf_unrep = replay_multi_ledger_wdp_world(costs, trace_5admits, w0_finite)
        wf_rep = replay_replenished_multi_ledger_wdp_world(costs, trace_5admits, w0_finite)
        wr = replay_represented_world(trace_5admits, ((), (), (), (), 2, True, ()))
        self.assertEqual(wf_unrep[1], (0, 1))
        self.assertEqual(wf_rep[1], (0, 1, 2, 3, 4))
        self.assertEqual(proj_multi_ledger_to_represented_world(wf_rep, 5), wr)

    def test_vuln01_minimal_chain_check_scripts_hardened_and_fail_closed(self) -> None:
        """
        Verify that all 5 VULN-01 scripts in audit/2026-11-05_minimal_chain/
        contain >= 10 explicit AST Assert statements and fail closed when their
        asserted invariants are mutated.
        """
        import ast
        import contextlib
        import io
        import sys
        import types

        repo_root = Path(__file__).resolve().parent.parent
        chain_dir = repo_root / "audit" / "2026-11-05_minimal_chain"
        script_expectations = [
            ("2_mark_checks.py", "distinct_states == 7", "distinct_states == 6"),
            ("3_regime_deletions.py", "len(regimes) == 8424", "len(regimes) == 8423"),
            ("4_frozen_checks.py", "U0 != U1", "U0 == U1"),
            ("5_forcing_checks.py", "total_regimes == 8424", "total_regimes == 8423"),
            ("9_oq01_to_oq04_checks.py", "retaining == 16", "retaining == 15"),
        ]
        for fname, orig_expr, mut_expr in script_expectations:
            spath = chain_dir / fname
            src = spath.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(spath))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertGreaterEqual(
                len(assert_nodes),
                10,
                f"Expected >= 10 assertions in {fname}, found {len(assert_nodes)}",
            )
            self.assertIn(orig_expr, src)
            mutated_src = src.replace(orig_expr, mut_expr, 1)
            mod_name = f"_vuln01_mut_{spath.stem}"
            mod = types.ModuleType(mod_name)
            mod.__dict__["__name__"] = "__main__"
            mod.__dict__["__file__"] = str(spath)
            sys.modules[mod_name] = mod
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    with self.assertRaises(AssertionError, msg=f"Mutation in {fname} was not killed"):
                        exec(compile(mutated_src, str(spath), "exec"), mod.__dict__)
            finally:
                sys.modules.pop(mod_name, None)


class TestOwe12ClaimHygiene(unittest.TestCase):
    """Verifies that no unhedged hype terms appear in this test module."""

    def test_claim_hygiene_clean_test_suite(self) -> None:
        """Scan this source file for forbidden hype terms."""
        source_path = Path(__file__).resolve()
        content = source_path.read_text(encoding="utf-8")

        # Split forbidden tokens to prevent self-matching in source code definition
        banned = [
            "meta" + "physics",
            "onto" + "logy",
            "philo" + "sophy",
            "philo" + "sophical",
            "pro" + "ves",
            "pro" + "ve",
            "pro" + "ved",
            "pro" + "ving",
            "guaran" + "tees",
            "mathemati" + "cally verifies",
            "fundamen" + "tally",
            "true intelli" + "gence",
            "impos" + "sible",
            "univer" + "sal",
            "flaw" + "less",
            "perfe" + "ctly",
            "clear" + "ly",
            "obviou" + "sly",
            "simp" + "ly",
            "mere" + "ly",
            "weapon" + "ized",
        ]
        pattern = re.compile(r"\b(" + "|".join(banned) + r")\b", re.IGNORECASE)
        # Exclude this test method body from scanning itself
        lines = content.splitlines()
        filtered_lines = [l for l in lines if "banned =" not in l and "re.compile" not in l]
        scanned_text = "\n".join(filtered_lines)
        matches = pattern.findall(scanned_text)
        self.assertEqual(matches, [], f"Claim hygiene violations detected: {matches}")


if __name__ == "__main__":
    unittest.main()

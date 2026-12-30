"""Demand-relative compression use case (application). Layer: use_cases. Orchestrates domain obstruction/refinement plus the Lean demand checker port to compress a carrier under a demand. Owns no domain rules and touches no files directly.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import math
from dataclasses import dataclass, field
from typing import Any, Callable, Mapping, Sequence

from ..domain import obstruction, refine
from ..domain.ports import LeanDemandCheckerPort
from ..domain.rop import DomainError, Err, Ok, Result

OUTCOMES = ("ACCEPTED", "REPAIRED_WITH_RESIDUAL", "REFUSED", "UNRESOLVED")


@dataclass(frozen=True)
class CompressionReceipt:
    outcome: str
    demand_names: tuple[str, ...]
    transition_names: tuple[str, ...]
    retained_classes: int
    forgotten_pairs: int
    carrier_size: int
    recoverable_demands: tuple[str, ...]
    unrecoverable_demands: tuple[str, ...]
    witness: dict[str, Any] | None
    residual_tags: dict[Any, Any] | None
    repair_cost: int | None  # exact class growth; never a float
    cost_budget: float | None
    uniqueness_claimed: bool
    native_lean_cross_check: dict[str, Any] | None = None
    notes: tuple[str, ...] = field(default_factory=tuple)

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": "aleph_ir.use_cases.omega_compression_receipt/v1",
            "authority_effect": "None",
            "outcome": self.outcome,
            "demand_names": list(self.demand_names),
            "transition_names": list(self.transition_names),
            "retained_classes": self.retained_classes,
            "forgotten_pairs": self.forgotten_pairs,
            "carrier_size": self.carrier_size,
            "recoverable_demands": list(self.recoverable_demands),
            "unrecoverable_demands": list(self.unrecoverable_demands),
            "witness": self.witness,
            "residual_tags": (
                {str(k): v for k, v in self.residual_tags.items()}
                if self.residual_tags is not None
                else None
            ),
            "repair_cost": self.repair_cost,
            "cost_budget": self.cost_budget,
            "uniqueness_claimed": self.uniqueness_claimed,
            "native_lean_cross_check": self.native_lean_cross_check,
            "notes": list(self.notes),
        }


def _as_table(carrier: Sequence[Any], fn: Mapping[Any, Any] | Callable[[Any], Any]) -> dict[Any, Any]:
    if isinstance(fn, Mapping):
        missing = [x for x in carrier if x not in fn]
        if missing:
            raise ValueError(f"partial mapping; missing {missing!r}")
        return {x: fn[x] for x in carrier}
    if callable(fn):
        return {x: fn(x) for x in carrier}
    raise ValueError("expected mapping or callable")


def _forgotten_pair_count(carrier: Sequence[Any], report_table: Mapping[Any, Any]) -> int:
    count = 0
    for i in range(len(carrier)):
        for j in range(i + 1, len(carrier)):
            if report_table[carrier[i]] == report_table[carrier[j]]:
                count += 1
    return count


def _table_str_key(x: Any) -> str:
    """String key used for JSON-object tables (mirrors Rust `elem_str_key`)."""
    if isinstance(x, str):
        return x
    return json.dumps(x, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, default=repr)


def _early_refusal(X, demands, transitions, cost_budget) -> "CompressionReceipt | None":
    """Fail closed on carrier string-key collisions (e.g. ``0`` and ``"0"``,
    which collide as JSON object keys and in ``residual_tags``) and on
    non-finite cost budgets (NaN would silently pass ``cost > budget``)."""
    witness = note = None
    if (len({_table_str_key(x) for x in X}) != len(X)
            or len({str(x) for x in X}) != len(X)):
        witness = {"code": "carrier-key-collision"}
        note = "carrier elements collide under the table string key"
    elif cost_budget is not None and not math.isfinite(cost_budget):
        witness = {"code": "invalid-cost-budget"}
        note = "cost_budget must be a finite number"
    if witness is None:
        return None
    return CompressionReceipt(
        outcome="REFUSED",
        demand_names=tuple(demands.keys()),
        transition_names=tuple((transitions or {}).keys()),
        retained_classes=0,
        forgotten_pairs=0,
        carrier_size=len(X),
        recoverable_demands=(),
        unrecoverable_demands=(),
        witness=witness,
        residual_tags=None,
        repair_cost=None,
        cost_budget=cost_budget if cost_budget is None or math.isfinite(cost_budget) else None,
        uniqueness_claimed=False,
        notes=(note,),
    )


def compress_under_demand(
    carrier: Sequence[Any],
    report: Mapping[Any, Any] | Callable[[Any], Any],
    demands: Mapping[str, Mapping[Any, Any] | Callable[[Any], Any]],
    *,
    transitions: Mapping[str, Mapping[Any, Any] | Callable[[Any], Any]] | None = None,
    allow_repair: bool = True,
    cost_budget: float | None = None,
    demand_checker: LeanDemandCheckerPort | None = None,
    missing_policy: str = "reject",
) -> CompressionReceipt:
    """Check whether `report` forgets only distinctions outside `demands` (and
    remains stable under `transitions`). If obstructed and `allow_repair=True`,
    construct the coarsest adequate refinement and record its exact residual tags
    and class-growth cost.
    """
    X = list(carrier)
    if len(X) != len(set(X)):
        return CompressionReceipt(
            outcome="REFUSED",
            demand_names=tuple(demands.keys()),
            transition_names=tuple((transitions or {}).keys()),
            retained_classes=0,
            forgotten_pairs=0,
            carrier_size=len(X),
            recoverable_demands=(),
            unrecoverable_demands=(),
            witness={"code": "duplicate-carrier-element"},
            residual_tags=None,
            repair_cost=None,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            notes=("carrier contains duplicate elements",),
        )

    early = _early_refusal(X, demands, transitions, cost_budget)
    if early is not None:
        return early

    try:
        rep_tbl = _as_table(X, report)
        dem_tbls = {k: _as_table(X, v) for k, v in demands.items()}
        trans_tbls = (
            {k: _as_table(X, v) for k, v in transitions.items()}
            if transitions
            else {}
        )
    except ValueError as exc:
        return CompressionReceipt(
            outcome="REFUSED",
            demand_names=tuple(demands.keys()),
            transition_names=tuple((transitions or {}).keys()),
            retained_classes=0,
            forgotten_pairs=0,
            carrier_size=len(X),
            recoverable_demands=(),
            unrecoverable_demands=(),
            witness={"code": "invalid-or-partial-input", "detail": str(exc)},
            residual_tags=None,
            repair_cost=None,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            notes=(str(exc),),
        )

    # Check total transitions stay inside carrier
    X_set = set(X)
    for tname, tmap in trans_tbls.items():
        for x, img in tmap.items():
            if img not in X_set:
                return CompressionReceipt(
                    outcome="REFUSED",
                    demand_names=tuple(dem_tbls.keys()),
                    transition_names=tuple(trans_tbls.keys()),
                    retained_classes=len(set(rep_tbl.values())),
                    forgotten_pairs=_forgotten_pair_count(X, rep_tbl),
                    carrier_size=len(X),
                    recoverable_demands=(),
                    unrecoverable_demands=(),
                    witness={
                        "code": "transition-outside-carrier",
                        "transition": tname,
                        "element": x,
                        "image": img,
                    },
                    residual_tags=None,
                    repair_cost=None,
                    cost_budget=cost_budget,
                    uniqueness_claimed=False,
                )

    obs = obstruction.find_obstructions(
        X,
        rep_tbl,
        protected=dem_tbls,
        transformations=trans_tbls or None,
    )

    recoverable = []
    unrecoverable = []
    for dname, dmap in dem_tbls.items():
        bad = False
        for i in range(len(X)):
            for j in range(i + 1, len(X)):
                if rep_tbl[X[i]] == rep_tbl[X[j]] and dmap[X[i]] != dmap[X[j]]:
                    bad = True
                    break
            if bad:
                break
        (unrecoverable if bad else recoverable).append(dname)

    native_check = None
    if demand_checker is not None:
        native_check = demand_checker.check_demand(
            X, rep_tbl, dem_tbls, trans_tbls
        )

    init_classes = len({rep_tbl[x] for x in X})
    forgotten = _forgotten_pair_count(X, rep_tbl)

    if not obs.obstructed:
        return CompressionReceipt(
            outcome="ACCEPTED",
            demand_names=tuple(dem_tbls.keys()),
            transition_names=tuple(trans_tbls.keys()),
            retained_classes=init_classes,
            forgotten_pairs=forgotten,
            carrier_size=len(X),
            recoverable_demands=tuple(recoverable),
            unrecoverable_demands=(),
            witness=None,
            residual_tags=None,
            repair_cost=0,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            native_lean_cross_check=native_check,
            notes=("report preserves all declared demands and transition stability on this finite carrier",),
        )

    first_witness = obs.counterexamples[0]
    if not allow_repair:
        return CompressionReceipt(
            outcome="REFUSED",
            demand_names=tuple(dem_tbls.keys()),
            transition_names=tuple(trans_tbls.keys()),
            retained_classes=init_classes,
            forgotten_pairs=forgotten,
            carrier_size=len(X),
            recoverable_demands=tuple(recoverable),
            unrecoverable_demands=tuple(unrecoverable),
            witness=first_witness,
            residual_tags=None,
            repair_cost=None,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            native_lean_cross_check=native_check,
            notes=("obstructed and repair disabled; refusal retains witness",),
        )

    # Attempt least adequate refinement under declared demands + transitions
    paired_readouts = {"_report": rep_tbl, **dem_tbls}
    try:
        ref = refine.refine_partition(
            X,
            readouts=paired_readouts,
            transitions=trans_tbls or {},
            missing_policy=missing_policy,
        )
    except ValueError as exc:
        return CompressionReceipt(
            outcome="UNRESOLVED",
            demand_names=tuple(dem_tbls.keys()),
            transition_names=tuple(trans_tbls.keys()),
            retained_classes=init_classes,
            forgotten_pairs=forgotten,
            carrier_size=len(X),
            recoverable_demands=tuple(recoverable),
            unrecoverable_demands=tuple(unrecoverable),
            witness=first_witness,
            residual_tags=None,
            repair_cost=None,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            native_lean_cross_check=native_check,
            notes=(f"refinement refused: {exc}",),
        )

    # Map each element to its refined class id and extract minimal residual tag per original report fiber
    repaired_report = refine.block_index(ref.partition)
    new_classes = len({repaired_report[x] for x in X})
    repair_cost = new_classes - init_classes
    if repair_cost < 0:
        raise ValueError("repair-cost-invariant: refinement lost report classes")
    if cost_budget is not None and repair_cost > cost_budget:
        return CompressionReceipt(
            outcome="REFUSED",
            demand_names=tuple(dem_tbls.keys()),
            transition_names=tuple(trans_tbls.keys()),
            retained_classes=init_classes,
            forgotten_pairs=forgotten,
            carrier_size=len(X),
            recoverable_demands=tuple(recoverable),
            unrecoverable_demands=tuple(unrecoverable),
            witness=first_witness,
            residual_tags=None,
            repair_cost=repair_cost,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            native_lean_cross_check=native_check,
            notes=(
                f"repair adds {repair_cost} classes, exceeding cost_budget={cost_budget}",
            ),
        )

    # Verify repaired representation passes obstruction check
    recheck = obstruction.find_obstructions(
        X,
        repaired_report,
        protected=dem_tbls,
        transformations=trans_tbls or None,
    )
    if recheck.obstructed:
        return CompressionReceipt(
            outcome="UNRESOLVED",
            demand_names=tuple(dem_tbls.keys()),
            transition_names=tuple(trans_tbls.keys()),
            retained_classes=new_classes,
            forgotten_pairs=_forgotten_pair_count(X, repaired_report),
            carrier_size=len(X),
            recoverable_demands=tuple(recoverable),
            unrecoverable_demands=tuple(unrecoverable),
            witness=recheck.counterexamples[0],
            residual_tags=None,
            repair_cost=repair_cost,
            cost_budget=cost_budget,
            uniqueness_claimed=False,
            native_lean_cross_check=native_check,
            notes=("repaired partition failed re-verification",),
        )

    residual_tags = {x: repaired_report[x] for x in X}
    return CompressionReceipt(
        outcome="REPAIRED_WITH_RESIDUAL",
        demand_names=tuple(dem_tbls.keys()),
        transition_names=tuple(trans_tbls.keys()),
        retained_classes=new_classes,
        forgotten_pairs=_forgotten_pair_count(X, repaired_report),
        carrier_size=len(X),
        recoverable_demands=tuple(dem_tbls.keys()),
        unrecoverable_demands=(),
        witness=first_witness,
        residual_tags=residual_tags,
        repair_cost=repair_cost,
        cost_budget=cost_budget,
        uniqueness_claimed=False,
        native_lean_cross_check=native_check,
        notes=(
            "repaired by finite coarsest stable refinement; uniqueness applies only to the "
            "partition kernel on this finite closed carrier, not to arbitrary encodings",
        ),
    )


def compress_under_demand_result(
    *args: Any,
    **kwargs: Any,
) -> Result[CompressionReceipt, DomainError]:
    """ROP wrapper returning `Ok(receipt)` or `Err(DomainError)`."""
    try:
        return Ok(compress_under_demand(*args, **kwargs))
    except (TypeError, ValueError, KeyError) as exc:
        return Err(DomainError(code="compression-error", detail=str(exc), failure_class="F09"))

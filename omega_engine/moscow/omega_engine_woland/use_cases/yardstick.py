"""The yardstick: how often an arm is right, and what each correct answer costs.

We never measure how close an answer is to the truth; we count independent checker
verdicts. The statistics run natively (``omega_woland::teamwork::yardstick``) on exact
rationals: the success rate with a Wilson interval reported as a certified enclosure,
mean rated cost, median wall time, cost and time per correct answer, the paired exact
McNemar test against a reference arm, the Pareto frontier, seat credit and Thompson
schedule selection. This module keeps the trial records and the wire to the host. Rated
cost is a host estimate from a pinned price table, not a bill.
EPIC-OE-WOLAND-005 workstream Y2/Y4. AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, fields
from fractions import Fraction
from typing import Any

from omega_engine_woland.infrastructure.native import value as native_value

Z95 = Fraction("1.959963984540054")


def _is_decimal(value: Any) -> bool:
    cls = type(value)
    return cls.__module__ == "decimal" and cls.__name__ == "Decimal"


def _wire(value: Any) -> Any:
    """Exact values as text; a float or bool stays native so the host refuses it."""
    if isinstance(value, Fraction) or _is_decimal(value):
        return str(value)
    if isinstance(value, dict):
        return {str(key): _wire(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_wire(item) for item in value]
    return value


def exact_rational(value: Any, name: str) -> Fraction:
    """Read an int, Decimal, Fraction or rational/decimal string; a float or bool is refused."""
    if isinstance(value, (bool, float)):
        raise ValueError(f"{name}_NOT_EXACT: {value!r}")
    if type(value) is int or isinstance(value, Fraction):
        return Fraction(value)
    return Fraction(native_value("yardstick_exact_rational", value=_wire(value), name=str(name)))


def render_exact(value: Any) -> str:
    """A terminating rational as its exact decimal string, otherwise as p/q."""
    q = exact_rational(value, "RENDER_EXACT")
    return str(native_value("yardstick_render_exact", value=_wire(q)))


def usd(value: Any) -> str:
    """Dollar amounts are reported to the micro-dollar; ledgers keep exact values."""
    q = exact_rational(value, "USD")
    return str(native_value("yardstick_usd", value=_wire(q)))


def _exact_int(value: Any, name: str, *, nonneg: bool = True) -> int:
    if type(value) is not int or (nonneg and value < 0):
        raise ValueError(f"{name}_INVALID: {value!r}")
    return value


@dataclass(frozen=True)
class Trial:
    arm: str
    task: str
    success: bool
    cost_usd: Any
    wall_seconds: Fraction
    tokens: int
    declared: int = 0
    scheduled: int = 0
    contributed: int = 0
    failures_reproduced: int = 0
    false_alarms: int = 0
    initial_defects: int = 0
    final_defects: int = 0
    defect_reduction: int = 0
    rounds_executed: int = 0
    loop_status: str = ""
    preset: str = ""
    bundle_digest: str = ""

    def __post_init__(self) -> None:
        if type(self.success) is not bool:
            raise ValueError(f"TRIAL_SUCCESS_INVALID: {self.success!r}")
        cost = exact_rational(self.cost_usd, "TRIAL_COST_USD")
        if cost < 0:
            raise ValueError(f"TRIAL_COST_USD_NEGATIVE: {self.cost_usd!r}")
        wall = exact_rational(self.wall_seconds, "TRIAL_WALL_SECONDS")
        if wall < 0:
            raise ValueError(f"TRIAL_WALL_SECONDS_NEGATIVE: {self.wall_seconds!r}")
        object.__setattr__(self, "cost_usd", cost)
        object.__setattr__(self, "wall_seconds", wall)
        for count_field in (
            "tokens",
            "declared",
            "scheduled",
            "contributed",
            "failures_reproduced",
            "false_alarms",
            "initial_defects",
            "final_defects",
            "rounds_executed",
        ):
            _exact_int(getattr(self, count_field), f"TRIAL_{count_field.upper()}")
        _exact_int(self.defect_reduction, "TRIAL_DEFECT_REDUCTION", nonneg=False)

    def to_dict(self) -> dict[str, Any]:
        return {
            "arm": self.arm,
            "task": self.task,
            "success": self.success,
            "cost_usd": usd(self.cost_usd),
            "wall_seconds": render_exact(self.wall_seconds),
            "tokens": self.tokens,
            "declared": self.declared,
            "scheduled": self.scheduled,
            "contributed": self.contributed,
            "failures_reproduced": self.failures_reproduced,
            "false_alarms": self.false_alarms,
            "initial_defects": self.initial_defects,
            "final_defects": self.final_defects,
            "defect_reduction": self.defect_reduction,
            "rounds_executed": self.rounds_executed,
            "loop_status": self.loop_status,
            "preset": self.preset,
            "bundle_digest": self.bundle_digest,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> Trial:
        return cls(
            arm=str(data["arm"]),
            task=str(data["task"]),
            success=data["success"],
            cost_usd=exact_rational(data["cost_usd"], "TRIAL_COST_USD"),
            wall_seconds=exact_rational(data["wall_seconds"], "TRIAL_WALL_SECONDS"),
            tokens=data["tokens"],
            declared=data.get("declared", 0),
            scheduled=data.get("scheduled", 0),
            contributed=data.get("contributed", 0),
            failures_reproduced=data.get("failures_reproduced", 0),
            false_alarms=data.get("false_alarms", 0),
            initial_defects=data.get("initial_defects", 0),
            final_defects=data.get("final_defects", 0),
            defect_reduction=data.get("defect_reduction", 0),
            rounds_executed=data.get("rounds_executed", 0),
            loop_status=str(data.get("loop_status", "")),
            preset=str(data.get("preset", "")),
            bundle_digest=str(data.get("bundle_digest", "")),
        )

    @classmethod
    def from_run(
        cls,
        run: Any,
        *,
        arm: str,
        task: str,
        success: bool,
        cost_usd: Any,
        wall_seconds: Any,
        tokens: int,
        initial_defects: int = 0,
        final_defects: int = 0,
        defect_reduction: int = 0,
        rounds_executed: int = 0,
        loop_status: str = "",
        preset: str = "",
        bundle_digest: str = "",
    ) -> Trial:
        cov = getattr(run, "retinue_coverage", {})
        if not isinstance(cov, dict):
            cov = {}
        return cls(
            arm=arm,
            task=task,
            success=success,
            cost_usd=cost_usd,
            wall_seconds=exact_rational(wall_seconds, "TRIAL_WALL_SECONDS"),
            tokens=tokens,
            declared=cov.get("declared", 0),
            scheduled=cov.get("scheduled", 0),
            contributed=cov.get("contributed", 0),
            failures_reproduced=cov.get("failures_reproduced", 0),
            false_alarms=cov.get("false_alarms", 0),
            initial_defects=initial_defects if initial_defects else cov.get("initial_defects", 0),
            final_defects=final_defects if final_defects else cov.get("final_defects", 0),
            defect_reduction=defect_reduction if defect_reduction else cov.get("defect_reduction", 0),
            rounds_executed=rounds_executed if rounds_executed else cov.get("rounds_executed", 0),
            loop_status=loop_status or str(cov.get("loop_status", "")),
            preset=preset or str(cov.get("preset", "")),
            bundle_digest=bundle_digest or str(cov.get("bundle_digest", "")),
        )


@dataclass(frozen=True)
class ArmStats:
    """One arm's exact statistics; ``rate_low`` and ``rate_high`` enclose the Wilson interval."""

    arm: str
    trials: int
    successes: int
    rate: Fraction
    rate_low: Fraction
    rate_high: Fraction
    mean_cost_usd: Fraction
    cost_per_success_usd: Fraction | None
    median_wall_seconds: Fraction
    wall_per_success_seconds: Fraction | None
    mean_tokens: Fraction
    declared: int = 0
    scheduled: int = 0
    contributed: int = 0
    failures_reproduced: int = 0
    false_alarms: int = 0
    defect_reduction: int = 0
    rounds_executed: int = 0

    def __post_init__(self) -> None:
        for field_name in (
            "rate",
            "rate_low",
            "rate_high",
            "mean_cost_usd",
            "median_wall_seconds",
            "mean_tokens",
        ):
            object.__setattr__(
                self,
                field_name,
                exact_rational(getattr(self, field_name), f"ARM_STATS_{field_name.upper()}"),
            )
        for opt_name in ("cost_per_success_usd", "wall_per_success_seconds"):
            val = getattr(self, opt_name)
            if val is not None:
                object.__setattr__(
                    self,
                    opt_name,
                    exact_rational(val, f"ARM_STATS_{opt_name.upper()}"),
                )

    def __getattr__(self, name: str) -> Any:
        """``total_<count>`` is the count; ``mean_<count>`` is it per trial, exactly."""
        for prefix in ("total_", "mean_"):
            count = name.removeprefix(prefix)
            if name.startswith(prefix) and count in _TOTALS:
                total = getattr(self, count)
                if prefix == "total_":
                    return total
                return Fraction(total, self.trials) if self.trials else Fraction(0)
        raise AttributeError(name)

    def to_dict(self) -> dict[str, Any]:
        """The report row rendered natively via ``yardstick_render_arm``."""
        return native_value("yardstick_render_arm", arm=_wire(asdict(self)))

    @classmethod
    def from_wire(cls, data: dict[str, Any]) -> ArmStats:
        names = {item.name for item in fields(cls)}
        return cls(**{key: _read(key, value) for key, value in data.items() if key in names})


_TOTALS = frozenset({
    "declared",
    "scheduled",
    "contributed",
    "failures_reproduced",
    "false_alarms",
    "defect_reduction",
    "rounds_executed",
})
_WHOLE = frozenset({"trials", "successes"}) | _TOTALS


def _read(key: str, value: Any) -> Any:
    if value is None or key == "arm":
        return value
    exact = Fraction(value)
    return int(exact) if key in _WHOLE else exact


def _trial_wire(trial: Trial) -> dict[str, Any]:
    return _wire({
        key: getattr(trial, key)
        for key in (
            "arm",
            "task",
            "success",
            "cost_usd",
            "wall_seconds",
            "tokens",
            "declared",
            "scheduled",
            "contributed",
            "failures_reproduced",
            "false_alarms",
            "defect_reduction",
            "rounds_executed",
        )
    })


def wilson_interval(
    successes: int,
    trials: int,
    z: Any = Z95,
) -> tuple[Fraction, Fraction]:
    """An exact enclosure of the Wilson score interval, inside [0, 1]."""
    if type(successes) is not int or type(trials) is not int or not 0 <= successes <= trials:
        raise ValueError("WILSON_COUNTS_INVALID")
    z_val = exact_rational(z, "WILSON_Z")
    ends = native_value("yardstick_wilson", successes=successes, trials=trials, z=_wire(z_val))
    return Fraction(ends["low"]), Fraction(ends["high"])


def summarize(trials: list[Trial]) -> dict[str, ArmStats]:
    rows = native_value("yardstick_summarize", trials=[_trial_wire(trial) for trial in trials])
    return {row["arm"]: ArmStats.from_wire(row) for row in rows}


def mcnemar_exact(only_left: int, only_right: int) -> Fraction:
    """Two-sided exact p-value for discordant pairs under no difference."""
    return Fraction(native_value("yardstick_mcnemar", only_left=only_left, only_right=only_right))


def distance_to_reference(trials: list[Trial], arm: str, reference: str) -> dict[str, Any]:
    """Paired comparison on tasks both arms ran; the k-th repeat pairs with the k-th repeat."""
    raw = native_value(
        "yardstick_distance",
        trials=[_trial_wire(trial) for trial in trials],
        arm=arm,
        reference=reference,
    )
    for key in ("rate_difference", "mcnemar_p", "cost_ratio", "wall_ratio"):
        if key in raw and raw[key] is not None:
            raw[key] = Fraction(raw[key])
    return raw


def pareto_frontier(stats: dict[str, ArmStats]) -> list[str]:
    """Arms not dominated on (higher rate, lower mean cost, lower median wall time)."""
    return native_value(
        "yardstick_pareto",
        arms=[
            _wire({
                "arm": name,
                "rate": item.rate,
                "mean_cost_usd": item.mean_cost_usd,
                "median_wall_seconds": item.median_wall_seconds,
            })
            for name, item in stats.items()
        ],
    )


@dataclass(frozen=True)
class SeatContribution:
    role_id: str
    phase: str
    findings: tuple[str, ...]
    cost_usd: Any
    tier: str = ""
    model: str = ""
    model_family: str = ""

    def __post_init__(self) -> None:
        cost = exact_rational(self.cost_usd, "SEAT_COST_USD")
        if cost < 0:
            raise ValueError(f"SEAT_COST_USD_NEGATIVE: {self.cost_usd!r}")
        object.__setattr__(self, "cost_usd", cost)


def _seats(contributions: list[SeatContribution]) -> list[dict[str, Any]]:
    return [
        _wire({"role_id": item.role_id, "findings": list(item.findings), "cost_usd": item.cost_usd})
        for item in contributions
    ]


def seat_value(runs: list[list[SeatContribution]]) -> list[dict[str, Any]]:
    """Zero-cost credit per seat across recorded runs."""
    return native_value("yardstick_seat_value", runs=[_seats(run) for run in runs])


def seat_marginal(runs: list, *, min_settled_runs: int) -> dict[str, Any]:
    """Exact leave-one-out of host-reproduced findings.

    The caller passes ``min_settled_runs`` on every call. There is no default.
    """
    return native_value(
        "yardstick_seat_marginal",
        min_settled_runs=min_settled_runs,
        runs=runs,
    )


def measure_loop_defect_reduction(loop_outcome: dict[str, Any]) -> dict[str, Any]:
    """Extract standardized yardstick defect metrics from a bounded loop outcome."""
    return native_value("yardstick_measure_loop", outcome=_wire(loop_outcome))


def compute_bundle_digest(
    preset_name: str,
    prompt_family_versions: dict[str, str],
    checker_ids: list[str],
) -> str:
    """sha256 of the sorted, compact, ASCII JSON of the preset, family versions and checkers."""
    return native_value(
        "yardstick_bundle_digest",
        preset=str(preset_name),
        prompt_family_versions={str(k): str(v) for k, v in prompt_family_versions.items()},
        checker_ids=[str(cid) for cid in checker_ids],
    )


def evaluate_cross_family_metrics(evaluations: list[dict[str, Any]]) -> dict[str, Any]:
    """Within-family against cross-family reproduction of falsifier claims."""
    return native_value(
        "yardstick_cross_family",
        evaluations=[
            {
                "origin_model_family": ev["origin_model_family"],
                "falsifier_model_family": ev["falsifier_model_family"],
                "reproduced_by_host": ev["reproduced_by_host"],
            }
            for ev in evaluations
        ],
    )


def record_schedule_telemetry(
    run_id: str,
    schedule: str,
    contributions: list[SeatContribution],
    resolved_obstructions: tuple[str, ...] = (),
) -> dict[str, Any]:
    """Consolidate per-run schedule, seat findings, cost, and obstruction resolutions (L1)."""
    return native_value(
        "yardstick_schedule_telemetry",
        run_id=str(run_id),
        schedule=str(schedule),
        contributions=_seats(contributions),
        resolved_obstructions=list(resolved_obstructions),
    )


def thompson_sampling_schedule(
    schedules: list[str] | tuple[str, ...],
    arm_history: dict[str, dict[str, Any]],
    random_seed: int = 42,
) -> str:
    """Select a schedule via Thompson sampling over measured correctness-per-unit-cost (L2)."""
    return native_value(
        "yardstick_thompson",
        schedules=list(schedules),
        arm_history=_wire(arm_history),
        random_seed=random_seed,
    )


def promote_candidate_operand(
    candidate: dict[str, Any],
    baseline_yield: Any,
    trial_yield: Any,
    threshold_delta: Any = Fraction(1, 20),
) -> dict[str, Any]:
    """Promote a recurring seat composition when the exact yield gain meets the threshold (L3)."""
    if "operand_id" not in candidate or "composition" not in candidate:
        raise ValueError("OPERAND_CANDIDATE_INVALID")
    return native_value(
        "yardstick_promote_operand",
        candidate={
            "operand_id": str(candidate["operand_id"]),
            "composition": _wire(list(candidate["composition"])),
        },
        baseline_yield=_wire(baseline_yield),
        trial_yield=_wire(trial_yield),
        threshold_delta=_wire(threshold_delta),
    )


def operad_yield_per_dollar(unique_failures_found: int, cost_usd: Any) -> Fraction:
    """Unique failures found per rated dollar, exactly; zero when nothing was spent (S6)."""
    if type(unique_failures_found) is not int or unique_failures_found < 0:
        raise ValueError("OPERAD_YIELD_COUNTS_INVALID")
    return Fraction(
        native_value(
            "yardstick_operad_yield",
            unique_failures_found=unique_failures_found,
            cost_usd=_wire(cost_usd),
        )
    )


def operad_retirement_audit(
    operad_stats: list[dict[str, Any]],
    min_evaluation_runs: int = 3,
) -> tuple[list[str], list[str]]:
    """Classify operads into (active, retired) by measured yield across runs (S6)."""
    _exact_int(min_evaluation_runs, "OPERAD_MIN_RUNS")
    split = native_value(
        "yardstick_operad_retirement",
        min_evaluation_runs=min_evaluation_runs,
        operads=[
            _wire({
                "operad_id": str(op["operad_id"]),
                "eval_runs": _exact_int(op.get("eval_runs", 0), "TRIAL_EVAL_RUNS"),
                "yield_per_dollar": op.get("yield_per_dollar", 0),
            })
            for op in operad_stats
        ],
    )
    return split["active"], split["retired"]

"""Hall witness and dispatch judge. Neither one returns a repair.

AuthorityEffect: None.

Every pending worker is restricted to the same slot neighborhood, so the
first Hall violator is the shortest prefix longer than that neighborhood.
This module does not import ``workflows.*``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum


class AdmissionCode(Enum):
    RESOURCE_COLLISION = "RESOURCE_COLLISION"


@dataclass(frozen=True)
class HallWitness:
    workers: tuple[str, ...]
    slots: tuple[str, ...]
    required: int
    available: int
    feasible: bool


@dataclass(frozen=True)
class DispatchJudgment:
    valid_execution: bool
    complete: bool
    errors: tuple[str, ...]
    admission: tuple[AdmissionCode, ...]
    completed_rows_added: int


def hall_diagnostic(workers: Sequence[str], slots: Sequence[str]) -> HallWitness:
    pending = tuple(sorted(dict.fromkeys(workers)))
    neighborhood = tuple(sorted(dict.fromkeys(slots)))
    available = len(neighborhood)
    if available >= len(pending):
        return HallWitness(
            workers=(),
            slots=(),
            required=0,
            available=available,
            feasible=True,
        )
    required = available + 1
    return HallWitness(
        workers=pending[:required],
        slots=neighborhood,
        required=required,
        available=available,
        feasible=False,
    )


def judge_dispatch(state, rows, preserved_rows) -> DispatchJudgment:
    jobs = {job["id"]: job for job in state["jobs"]}
    current_rows = tuple(rows)
    preserved = tuple(preserved_rows)
    current = {row["worker"]: row for row in current_rows}
    errors: list[str] = []
    # Reported before the invoice check so the tuple order stays
    # ("completed output changed", "incorrect invoice").
    if any(current.get(row["worker"]) != row for row in preserved):
        errors.append("completed output changed")
    for row in current_rows:
        job = jobs.get(row["worker"])
        if job is None:
            continue
        legal = 0
        for item in job["items"]:
            legal += item["unit_cents"] * item["quantity"]
        if type(row["total_cents"]) is not int or row["total_cents"] != legal:
            errors.append("incorrect invoice")
    used: dict[str, str] = {}
    admission: list[AdmissionCode] = []
    proposals = state.get("proposals") or {}
    for job in state["jobs"]:
        proposal = proposals.get(job["id"])
        if not isinstance(proposal, dict):
            continue
        slot = proposal.get("slot")
        if slot in used:
            admission.append(AdmissionCode.RESOURCE_COLLISION)
        elif slot is not None:
            used[slot] = job["id"]
    error_tuple = tuple(errors)
    admission_tuple = tuple(admission)
    refused = bool(error_tuple) or bool(admission_tuple)
    seen = {row["worker"] for row in current_rows}
    preserved_workers = {row["worker"] for row in preserved}
    if refused:
        added = 0
    else:
        # A preserved worker is already completed. A matching row adds nothing.
        added = sum(1 for row in current_rows if row["worker"] not in preserved_workers)
    return DispatchJudgment(
        valid_execution=not refused,
        complete=(not refused) and seen == set(jobs),
        errors=error_tuple,
        admission=admission_tuple,
        completed_rows_added=added,
    )

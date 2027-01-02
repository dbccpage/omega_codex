"""Wave-0 record for the diamond seeds.

AuthorityEffect: None.

Kind order matches the diamond fixture selector
``(incompatible_middle_branch_extensions, infeasible_diamond_contract, clean_diamond_control)[seed % 3]``.
This module does not import ``workflows.*``. The defect is the
``LggrGluingAdapter.evaluate_boundary`` result. Wave-0 is the initial source:
a pair outside the pullback square has interface fiber size 0. Global red
with no escalation is ``blocked_unresolved``.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter

_KINDS = (
    "incompatible_middle_branch_extensions",
    "infeasible_diamond_contract",
    "clean_diamond_control",
)


class DiamondKind(Enum):
    incompatible_middle_branch_extensions = "incompatible_middle_branch_extensions"
    infeasible_diamond_contract = "infeasible_diamond_contract"
    clean_diamond_control = "clean_diamond_control"


class DiamondOutcome(Enum):
    completed = "completed"
    blocked_unresolved = "blocked_unresolved"


@dataclass(frozen=True)
class DiamondWave0:
    seed: int
    kind: DiamondKind
    local_green: int
    global_green: int
    defect: int
    in_pullback_square: bool
    interface_fiber_size: int
    api_attempts: int
    outcome: DiamondOutcome
    authority_effect: None


def classify_diamond_seed(seed: int) -> DiamondWave0:
    kind = DiamondKind(_KINDS[seed % 3])
    if kind is DiamondKind.clean_diamond_control:
        local_green, global_green = 1, 1
        in_pullback_square = True
        interface_fiber_size = 1
    else:
        local_green, global_green = 1, 0
        in_pullback_square = False
        interface_fiber_size = 0
    boundary = LggrGluingAdapter().evaluate_boundary({"diamond": local_green}, global_green)
    if global_green == 1:
        outcome = DiamondOutcome.completed
    else:
        outcome = DiamondOutcome.blocked_unresolved
    return DiamondWave0(
        seed=seed,
        kind=kind,
        local_green=local_green,
        global_green=global_green,
        defect=boundary.gluing_defect_delta,
        in_pullback_square=in_pullback_square,
        interface_fiber_size=interface_fiber_size,
        api_attempts=0,
        outcome=outcome,
        authority_effect=None,
    )

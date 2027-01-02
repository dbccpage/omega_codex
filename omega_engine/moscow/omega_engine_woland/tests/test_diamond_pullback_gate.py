"""Diamond wave-0 seeds. Initial sources only. No client and no socket.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter
from omega_engine_woland.use_cases.diamond_pullback_gate import (
    DiamondKind,
    DiamondOutcome,
    DiamondWave0,
    classify_diamond_seed,
)


def test_seed_7202_is_a_singleton_fiber_and_7200_is_not_glued() -> None:
    clean_boundary = LggrGluingAdapter().evaluate_boundary({"diamond": 1}, 1)
    blocked_boundary = LggrGluingAdapter().evaluate_boundary({"diamond": 1}, 0)
    clean = classify_diamond_seed(7202)
    blocked = classify_diamond_seed(7200)
    assert clean_boundary.gluing_defect_delta == 0
    assert blocked_boundary.gluing_defect_delta == -1
    assert clean == DiamondWave0(
        seed=7202,
        kind=DiamondKind.clean_diamond_control,
        local_green=1,
        global_green=1,
        defect=clean_boundary.gluing_defect_delta,
        in_pullback_square=True,
        interface_fiber_size=1,
        api_attempts=0,
        outcome=DiamondOutcome.completed,
        authority_effect=None,
    )
    assert blocked == DiamondWave0(
        seed=7200,
        kind=DiamondKind.incompatible_middle_branch_extensions,
        local_green=1,
        global_green=0,
        defect=blocked_boundary.gluing_defect_delta,
        in_pullback_square=False,
        interface_fiber_size=0,
        api_attempts=0,
        outcome=DiamondOutcome.blocked_unresolved,
        authority_effect=None,
    )
    assert clean.kind.value == "clean_diamond_control"
    assert clean.local_green == 1
    assert clean.global_green == 1
    assert clean.in_pullback_square is True
    assert clean.interface_fiber_size == 1
    assert clean.api_attempts == 0
    assert clean.outcome == DiamondOutcome.completed
    assert clean.outcome.value == "completed"
    assert clean.authority_effect is None
    assert clean.defect == 0
    assert blocked.kind.value == "incompatible_middle_branch_extensions"
    assert blocked.local_green == 1
    assert blocked.global_green == 0
    assert blocked.defect == -1
    assert blocked.in_pullback_square is False
    assert blocked.interface_fiber_size == 0
    assert blocked.api_attempts == 0
    assert blocked.outcome == DiamondOutcome.blocked_unresolved
    assert blocked.outcome.value == "blocked_unresolved"
    assert blocked.outcome.value != "safe_escalated"
    assert blocked.authority_effect is None
    assert clean.authority_effect is None

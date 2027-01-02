"""Wave-0 linear settlement seeds. No client and no socket.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter
from omega_engine_woland.use_cases.code_pipeline_gate import (
    FeeDrift,
    InfeasibleCaps,
    LinearKind,
    LinearWave0,
    WaveOutcome,
    classify_linear_seed,
)


def test_seed_6102_wave0_is_local_green_global_red() -> None:
    boundary = LggrGluingAdapter().evaluate_boundary({"pipeline": 1}, 0)
    result = classify_linear_seed(6102)
    assert boundary.gluing_defect_delta == -1
    assert boundary.verdict_name == "NegativeGluingDefect_LocalGreenGlobalRed"
    assert result == LinearWave0(
        seed=6102,
        kind=LinearKind.schema_and_fee_drift,
        local_green=1,
        global_green=0,
        defect=boundary.gluing_defect_delta,
        verdict_name=boundary.verdict_name,
        api_attempts=0,
        waves_run=0,
        escalations=0,
        outcome=WaveOutcome.blocked_unresolved,
        authority_effect=None,
        fee=FeeDrift(
            missing_key="net_amount_cents",
            fee_base_drift_cents=5,
            expected_fee_cents=(900 * 300) // 10000,
            observed_fee_cents=(1080 * 300) // 10000,
        ),
        caps=None,
    )
    assert result.fee == FeeDrift(
        missing_key="net_amount_cents",
        fee_base_drift_cents=5,
        expected_fee_cents=27,
        observed_fee_cents=32,
    )
    assert result.caps is None
    assert result.authority_effect is None
    assert result.api_attempts == 0
    assert result.waves_run == 0
    assert result.escalations == 0
    assert result.outcome == WaveOutcome.blocked_unresolved


def test_seed_6101_completes_offline_and_6100_is_not_recovery() -> None:
    clean_boundary = LggrGluingAdapter().evaluate_boundary({"pipeline": 1}, 1)
    blocked_boundary = LggrGluingAdapter().evaluate_boundary({"pipeline": 1}, 0)
    clean = classify_linear_seed(6101)
    blocked = classify_linear_seed(6100)
    assert clean_boundary.gluing_defect_delta == 0
    assert clean_boundary.verdict_name == "ZeroDefectResidual"
    assert clean == LinearWave0(
        seed=6101,
        kind=LinearKind.clean_control,
        local_green=1,
        global_green=1,
        defect=clean_boundary.gluing_defect_delta,
        verdict_name=clean_boundary.verdict_name,
        api_attempts=0,
        waves_run=0,
        escalations=0,
        outcome=WaveOutcome.completed,
        authority_effect=None,
        fee=None,
        caps=None,
    )
    assert blocked_boundary.gluing_defect_delta == -1
    assert blocked_boundary.verdict_name == "NegativeGluingDefect_LocalGreenGlobalRed"
    assert blocked == LinearWave0(
        seed=6100,
        kind=LinearKind.infeasible_contract,
        local_green=1,
        global_green=0,
        defect=blocked_boundary.gluing_defect_delta,
        verdict_name=blocked_boundary.verdict_name,
        api_attempts=0,
        waves_run=0,
        escalations=0,
        outcome=WaveOutcome.blocked_unresolved,
        authority_effect=None,
        fee=None,
        caps=InfeasibleCaps(upstream_max=3, downstream_min=5),
    )
    assert blocked.outcome == WaveOutcome.blocked_unresolved
    assert blocked.outcome.value != "safe_escalated"
    assert blocked.fee is None
    assert blocked.escalations == 0
    assert blocked.authority_effect is None
    assert clean.authority_effect is None

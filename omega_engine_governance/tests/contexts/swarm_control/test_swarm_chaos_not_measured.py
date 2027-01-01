from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.chaos_falsifiers import (
    StrictModeMeasurementError,
    evaluate_chaos_measurement_strict,
)


def test_swarm_chaos_not_measured_refuses_strict() -> None:
    measurements = {
        "worktree_clean": "NOT_MEASURED",
        "lint_clean": "MEASURED_PASS",
    }
    with pytest.raises(StrictModeMeasurementError, match="STRICT mode refusal"):
        evaluate_chaos_measurement_strict(measurements, strict=True)


def test_swarm_chaos_all_measured_passes_strict() -> None:
    measurements = {
        "worktree_clean": "MEASURED_PASS",
        "lint_clean": "MEASURED_PASS",
    }
    assert evaluate_chaos_measurement_strict(measurements, strict=True) is True

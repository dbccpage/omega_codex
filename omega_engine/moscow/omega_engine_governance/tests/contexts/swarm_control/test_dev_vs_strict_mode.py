from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.dev_vs_strict import (
    evaluate_measurement,
    parse_mode,
)
from omega_engine_governance.domain.swarm_control.mode import (
    Mode,
)

def test_strict_missing_fails():
    r = evaluate_measurement(Mode.STRICT, required={"worktree_clean": "NOT_MEASURED"})
    assert r.ok is False
    assert "STRICT_MISSING" in r.residual

def test_dev_optional_skip_ok():
    r = evaluate_measurement(Mode.DEV, required={"noise": "OPTIONAL_SKIP"})
    assert r.ok is True

def test_no_silent_flip():
    with pytest.raises(ValueError):
        parse_mode("production")
    assert parse_mode("STRICT") is Mode.STRICT

def test_string_strict_with_injected_fails_closed():
    """P1: string \"STRICT\" + INJECTED evidence must not fail open."""
    r = evaluate_measurement("STRICT", required={"ci": "INJECTED"})
    assert r.ok is False
    assert "STRICT_MISSING_MEASUREMENT" in (r.residual or "")

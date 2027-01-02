from __future__ import annotations

from omega_engine_governance.domain.swarm_control.review_worktree_pin import (
    check_pin,
    pin_review_head,
)


def test_drift_detected():
    pin = pin_review_head(1, "a" * 40)
    c = check_pin(pin, "b" * 40)
    assert c.ok is False
    assert c.residual == "STALE_AFTER_HEAD_CHANGE"
    assert c.pin_sha == "a" * 40


def test_pin_stable():
    pin = pin_review_head(1, "a" * 40)
    c = check_pin(pin, "a" * 40)
    assert c.ok is True

"""Tests for WF54 offline controls.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.workflows.wf54_offline import controls


def test_wf54_offline_controls_all_match():
    rows = controls.run_cases()
    assert len(rows) == 10
    for case, expected, verdict, ok in rows:
        assert ok is True, (case, expected, verdict)
        assert verdict == expected

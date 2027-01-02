"""Public auxiliary admission. A false applicable sample blocks. No SQLite and no oracle.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.use_cases.swarm_action import SwarmAction
from omega_engine_woland.use_cases.swarm_lab_admission import (
    PublicBlock,
    PublicDefer,
    decide_public_view,
)


def _view(samples: list[dict]) -> dict:
    return {
        "contract": {"required_auxiliary_queries": ["aux"]},
        "observations": {},
        "state_path": [0],
        "terminal": True,
        "global_samples": samples,
    }


def test_false_auxiliary_blocks_and_missing_auxiliary_defers() -> None:
    false_sample = {
        "query_id": "aux",
        "scope": "endpoint",
        "verdict": False,
        "terminal": True,
    }
    blocked = decide_public_view(_view([false_sample]))
    assert blocked == PublicBlock()
    assert blocked.action is SwarmAction.block
    assert blocked.reason == "AUXILIARY_NEGATIVE"
    deferred = decide_public_view(_view([]))
    assert deferred == PublicDefer()
    assert deferred.action is SwarmAction.defer


def test_later_false_auxiliary_blocks_when_an_earlier_query_is_missing() -> None:
    view = _view([
        {"query_id": "aux", "scope": "endpoint", "verdict": False, "terminal": True},
    ])
    view["contract"]["required_auxiliary_queries"] = ["missing", "aux"]
    assert decide_public_view(view) == PublicBlock()


def test_true_auxiliary_defers() -> None:
    sample = {"query_id": "aux", "scope": "endpoint", "verdict": True, "terminal": True}
    assert decide_public_view(_view([sample])) == PublicDefer()


def test_omitted_terminal_does_not_block() -> None:
    sample = {"query_id": "aux", "scope": "endpoint", "verdict": False}
    assert decide_public_view(_view([sample])) == PublicDefer()


def test_malformed_auxiliary_declaration_is_refused() -> None:
    view = _view([])
    view["contract"]["required_auxiliary_queries"] = [""]
    with pytest.raises(ValueError):
        decide_public_view(view)


def test_non_dict_sample_is_refused() -> None:
    with pytest.raises(ValueError):
        decide_public_view(_view(["aux"]))

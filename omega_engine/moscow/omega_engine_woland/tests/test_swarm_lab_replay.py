"""Replay of swarm-lab.run.v2. A refused document raises.

AuthorityEffect: None.

This is not bout replay and not comparison replay. The fixture is sealed with
``fingerprint``.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.use_cases.swarm_action import SwarmAction
from omega_engine_woland.use_cases.swarm_lab_replay import (
    SwarmReplay,
    fingerprint,
    replay_swarm_run,
)


def _sealed_block() -> dict:
    document = {
        "schema": "swarm-lab.run.v2",
        "action": "block",
        "defect_kind": "NGD",
        "metrics": {"elapsed_ns": 5, "attempts": 1},
        "branch_execution": {"orders": 1},
    }
    document["replay_fingerprint"] = fingerprint(document)
    return document


def test_block_replay_stays_unadmitted_and_v1_is_refused() -> None:
    document = _sealed_block()
    assert document["schema"] == "swarm-lab.run.v2"
    replayed = replay_swarm_run(document)
    assert replayed == SwarmReplay(action=SwarmAction.block)
    assert replayed.admitted is False
    assert replayed.action is SwarmAction.block

    legacy = _sealed_block()
    legacy["schema"] = "swarm-lab.run.v1"
    legacy["action"] = "commit"
    legacy["replay_fingerprint"] = fingerprint(legacy)
    with pytest.raises(ValueError, match="swarm-lab.run.v2"):
        replay_swarm_run(legacy)

    forged = _sealed_block()
    forged["defect_kind"] = "FORGED"
    with pytest.raises(ValueError):
        replay_swarm_run(forged)


def test_commit_is_admitted_and_open_failures_raise() -> None:
    committed = _sealed_block()
    committed["action"] = "commit"
    committed["replay_fingerprint"] = fingerprint(committed)
    replayed = replay_swarm_run(committed)
    assert replayed == SwarmReplay(action=SwarmAction.commit)
    assert replayed.admitted is True

    missing_metrics = _sealed_block()
    del missing_metrics["metrics"]
    with pytest.raises(ValueError):
        replay_swarm_run(missing_metrics)

    unknown = _sealed_block()
    unknown["action"] = "ship"
    unknown["replay_fingerprint"] = fingerprint(unknown)
    with pytest.raises(ValueError):
        replay_swarm_run(unknown)

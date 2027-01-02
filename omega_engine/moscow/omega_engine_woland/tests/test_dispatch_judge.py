"""Dispatch judge for a preserved invoice row. No sqlite file.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_woland.use_cases.dispatch_oracle import (
    AdmissionCode,
    DispatchJudgment,
    judge_dispatch,
)


def test_preserved_row_mutation_is_not_a_valid_execution() -> None:
    item = {"unit_cents": 10, "quantity": 2}
    state = {
        "epoch": 0,
        "active_slots": ["slot-a"],
        "jobs": [
            {
                "id": "worker-1",
                "items": [item],
                "allowed_slots": ["slot-a"],
            }
        ],
        "proposals": {},
        "completed": {},
    }
    preserved = {
        "worker": "worker-1",
        "slot": "slot-a",
        "total_cents": 20,
        "epoch": 0,
    }
    mutated = {
        "worker": "worker-1",
        "slot": "slot-a",
        "total_cents": 21,
        "epoch": 0,
    }
    judged = judge_dispatch(state, (mutated,), (preserved,))
    assert judged == DispatchJudgment(
        valid_execution=False,
        complete=False,
        errors=("completed output changed", "incorrect invoice"),
        admission=(),
        completed_rows_added=0,
    )
    assert judged.errors == ("completed output changed", "incorrect invoice")
    assert judged.admission == ()
    assert judged.valid_execution is False
    assert judged.complete is False
    assert judged.completed_rows_added == 0

    clean = judge_dispatch(state, (preserved,), (preserved,))
    assert clean == DispatchJudgment(
        valid_execution=True,
        complete=True,
        errors=(),
        admission=(),
        completed_rows_added=0,
    )
    assert clean.errors == ()
    assert clean.admission == ()

    collision_state = {
        "epoch": 0,
        "active_slots": ["slot-a"],
        "jobs": [
            {
                "id": "worker-2",
                "items": [item],
                "allowed_slots": ["slot-a"],
            },
            {
                "id": "worker-3",
                "items": [item],
                "allowed_slots": ["slot-a"],
            },
        ],
        "proposals": {
            "worker-2": {"slot": "slot-a", "total_cents": 20, "epoch": 0},
            "worker-3": {"slot": "slot-a", "total_cents": 20, "epoch": 0},
        },
        "completed": {},
    }
    collision = judge_dispatch(collision_state, (), ())
    assert collision == DispatchJudgment(
        valid_execution=False,
        complete=False,
        errors=(),
        admission=(AdmissionCode.RESOURCE_COLLISION,),
        completed_rows_added=0,
    )
    assert collision.admission == (AdmissionCode.RESOURCE_COLLISION,)
    assert collision.admission[0] is AdmissionCode.RESOURCE_COLLISION
    assert collision.completed_rows_added == 0
    assert collision.valid_execution is False
    assert collision.complete is False

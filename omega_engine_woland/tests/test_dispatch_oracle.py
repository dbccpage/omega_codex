"""Hall deficiency witness. No assignment and no repair.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import fields

from omega_engine_woland.use_cases.dispatch_oracle import HallWitness, hall_diagnostic


def test_hall_witness_has_no_repair() -> None:
    witness = hall_diagnostic(
        ("worker-2", "worker-3", "worker-4"),
        ("slot-a", "slot-b"),
    )
    assert witness == HallWitness(
        workers=("worker-2", "worker-3", "worker-4"),
        slots=("slot-a", "slot-b"),
        required=3,
        available=2,
        feasible=False,
    )
    assert [item.name for item in fields(HallWitness)] == [
        "workers",
        "slots",
        "required",
        "available",
        "feasible",
    ]
    assert witness.workers == ("worker-2", "worker-3", "worker-4")
    assert witness.slots == ("slot-a", "slot-b")
    assert witness.required == 3
    assert witness.available == 2
    assert witness.feasible is False

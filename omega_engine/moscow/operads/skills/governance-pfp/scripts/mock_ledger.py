from __future__ import annotations
from typing import Any, Optional


class MockLedger:
    def __init__(self, reservation: float):
        self.reservation = reservation
        self.committed = 0.0
        self.halted = False
        self.halt_reason: Optional[str] = None

    def reconcile(self, reported_cost: Optional[float]) -> None:
        if reported_cost is None:
            self.halted = True
            self.halt_reason = "UNRECONCILED_COST"
            return
        self.committed += reported_cost
        self.reservation -= reported_cost

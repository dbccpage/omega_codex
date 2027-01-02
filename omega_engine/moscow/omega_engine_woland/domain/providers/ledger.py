"""Atomic budget and attempt storage contract. AuthorityEffect: None."""

from collections.abc import Callable
from contextlib import contextmanager
from copy import deepcopy
from threading import RLock
from typing import ContextManager, Protocol, runtime_checkable


class BudgetLedger(Protocol):
    def transaction(self, limit: int) -> ContextManager[dict]: ...


BalanceAdjustment = Callable[[int, int], dict[str, int]]


@runtime_checkable
class AtomicBalanceLedger(BudgetLedger, Protocol):
    def balance_transaction(self, limit: int) -> ContextManager[tuple[dict, BalanceAdjustment]]: ...


def initial_state(limit: int) -> dict:
    return {"limit": limit, "spent": 0, "attempts": {}, "settlements": {}}


class MemoryBudgetLedger:
    def __init__(self) -> None:
        self._state = None
        self._lock = RLock()

    @contextmanager
    def transaction(self, limit: int):
        with self._lock:
            state = deepcopy(self._state or initial_state(limit))
            if state["limit"] != limit:
                raise ValueError("ledger budget limit differs from configured limit")
            yield state
            self._state = state

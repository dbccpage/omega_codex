"""Runtime invariant checks that survive `python -O` (domain).

AuthorityEffect: None.

`assert` statements vanish under `-O`; a broken internal invariant must
still stop the computation. `InvariantViolation` subclasses AssertionError
so callers that caught the old asserts keep working.
"""
from __future__ import annotations


class InvariantViolation(AssertionError):
    """An internal invariant of a domain algorithm does not hold."""


def require(condition: bool, message: str = "invariant violated") -> None:
    if not condition:
        raise InvariantViolation(message)

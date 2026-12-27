"""Railway-Oriented Programming (ROP) result and outcome primitives.

AuthorityEffect: None.

Pure domain module with zero framework, I/O, or logging imports. Mirrors the
five-way outcome distinction in `src/alephir/src/outcome.rs`
(`accepted`, `obstructed`, `refused`, `unresolved`, `budget_exhausted`) vs
infrastructure errors.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, Sequence, TypeVar

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")
R = TypeVar("R")


@dataclass(frozen=True, eq=False)
class DomainError:
    """Typed domain invariant or validation error (not a bare exception)."""

    code: str
    detail: str = ""
    failure_class: str | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.detail, self.failure_class) == (
            other.code,
            other.detail,
            other.failure_class,
        )

    def __hash__(self) -> int:
        return hash((type(self), self.code, self.detail, self.failure_class))


@dataclass(frozen=True, eq=False)
class RefusalRecord:
    """Explicit refusal outcome for unsafe or ineligible transformations."""

    code: str
    detail: str = ""

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.detail) == (other.code, other.detail)

    def __hash__(self) -> int:
        return hash((type(self), self.code, self.detail))


@dataclass(frozen=True, eq=False)
class Ok(Generic[T]):
    """Success track carrying a typed domain value."""

    value: T

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def is_err(self) -> bool:
        return False

    @property
    def is_refusal(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Ok[U]:
        return Ok(fn(self.value))

    def bind(self, fn: Callable[[T], Outcome[U, E, R]]) -> Outcome[U, E, R]:
        return fn(self.value)

    def and_then(self, fn: Callable[[T], Outcome[U, E, R]]) -> Outcome[U, E, R]:
        return fn(self.value)

    def map_err(self, fn: Callable[[E], F]) -> Ok[T]:
        return self

    def or_else(self, fn: Callable[[E], Outcome[T, F, R]]) -> Ok[T]:
        return self

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return type(self.value) is type(other.value) and self.value == other.value

    def __hash__(self) -> int:
        return hash((type(self), type(self.value), self.value))


@dataclass(frozen=True, eq=False)
class Err(Generic[E]):
    """Error track carrying a typed error value."""

    error: E

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_err(self) -> bool:
        return True

    @property
    def is_refusal(self) -> bool:
        return False

    def map(self, fn: Callable[[T], U]) -> Err[E]:
        return self

    def bind(self, fn: Callable[[T], Outcome[U, E, R]]) -> Err[E]:
        return self

    def and_then(self, fn: Callable[[T], Outcome[U, E, R]]) -> Err[E]:
        return self

    def map_err(self, fn: Callable[[E], F]) -> Err[F]:
        return Err(fn(self.error))

    def or_else(self, fn: Callable[[E], Outcome[T, F, R]]) -> Outcome[T, F, R]:
        return fn(self.error)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return type(self.error) is type(other.error) and self.error == other.error

    def __hash__(self) -> int:
        return hash((type(self), type(self.error), self.error))


@dataclass(frozen=True, eq=False)
class Refusal(Generic[R]):
    """Explicit refusal track distinct from success and unexpected errors."""

    refusal: R

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_err(self) -> bool:
        return False

    @property
    def is_refusal(self) -> bool:
        return True

    def map(self, fn: Callable[[T], U]) -> Refusal[R]:
        return self

    def bind(self, fn: Callable[[T], Outcome[U, E, R]]) -> Refusal[R]:
        return self

    def and_then(self, fn: Callable[[T], Outcome[U, E, R]]) -> Refusal[R]:
        return self

    def map_err(self, fn: Callable[[E], F]) -> Refusal[R]:
        return self

    def or_else(self, fn: Callable[[E], Outcome[T, F, R]]) -> Refusal[R]:
        return self

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return type(self.refusal) is type(other.refusal) and self.refusal == other.refusal

    def __hash__(self) -> int:
        return hash((type(self), type(self.refusal), self.refusal))


Result = Ok[T] | Err[E]
Outcome = Ok[T] | Err[E] | Refusal[R]


def sequence(results: Sequence[Result[T, E]]) -> Result[list[T], E]:
    """Collect a sequence of `Result` values, short-circuiting on first `Err`."""
    values: list[T] = []
    for item in results:
        if isinstance(item, Err):
            return item
        values.append(item.value)
    return Ok(values)

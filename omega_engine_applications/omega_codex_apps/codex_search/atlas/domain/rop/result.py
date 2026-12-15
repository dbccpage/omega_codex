"""Canonical Railway-Oriented Programming Result container for Atlas."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Generic, Iterable, List, NoReturn, Tuple, TypeVar, Union, cast

T = TypeVar("T")
U = TypeVar("U")
E = TypeVar("E")
F = TypeVar("F")


class _ResultMeta(type):
    def __instancecheck__(cls, instance: Any) -> bool:
        return isinstance(instance, (Ok, Err))

    def __subclasscheck__(cls, subclass: type) -> bool:
        return issubclass(subclass, (Ok, Err))

    def __getitem__(cls, item: Any) -> Any:
        if isinstance(item, tuple):
            if len(item) == 2:
                return Union[Ok[item[0]], Err[item[1]]]
            if len(item) == 1:
                return Union[Ok[item[0]], Err]
        return Union[Ok[item], Err]


class Result(metaclass=_ResultMeta):
    """Canonical Railway-Oriented Programming Result type supporting isinstance checks."""


@dataclass(frozen=True)
class Ok(Generic[T]):
    """Success track of a Result."""

    value: T

    @property
    def is_ok(self) -> bool:
        return True

    @property
    def is_err(self) -> bool:
        return False

    def unwrap(self) -> T:
        return self.value

    def unwrap_err(self) -> NoReturn:
        raise ValueError("cannot unwrap_err from Ok")

    def unwrap_or(self, default: T) -> T:
        del default
        return self.value

    def map(self, function: Callable[[T], U]) -> "Ok[U]":
        return Ok(function(self.value))

    def map_error(self, function: Callable[[E], F]) -> "Ok[T]":
        del function
        return self

    def bind(self, function: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        return function(self.value)

    def and_then(self, function: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        return function(self.value)

    def recover(self, function: Callable[[E], "Result[T, F]"]) -> "Ok[T]":
        del function
        return self


@dataclass(frozen=True)
class Err(Generic[E]):
    """Failure track of a Result."""

    error: E

    @property
    def value(self) -> E:
        return self.error

    @property
    def is_ok(self) -> bool:
        return False

    @property
    def is_err(self) -> bool:
        return True

    def unwrap(self) -> NoReturn:
        raise ValueError(f"cannot unwrap Err: {self.error}")

    def unwrap_err(self) -> E:
        return self.error

    def unwrap_or(self, default: T) -> T:
        return default

    def map(self, function: Callable[[T], U]) -> "Err[E]":
        del function
        return self

    def map_error(self, function: Callable[[E], F]) -> "Err[F]":
        return Err(function(self.error))

    def bind(self, function: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        del function
        return cast("Result[U, E]", self)

    def and_then(self, function: Callable[[T], "Result[U, E]"]) -> "Result[U, E]":
        del function
        return cast("Result[U, E]", self)

    def recover(self, function: Callable[[E], "Result[T, F]"]) -> "Result[T, F]":
        return function(self.error)


def sequence(results: Iterable[Result[T, E]]) -> Result[Tuple[T, ...], E]:
    """Combine an iterable of Results into a Result containing a tuple of values."""
    values: List[T] = []
    for item in results:
        if item.is_err:
            return cast(Err[E], item)
        values.append(item.unwrap())
    return Ok(tuple(values))


def traverse(items: Iterable[T], function: Callable[[T], Result[U, E]]) -> Result[Tuple[U, ...], E]:
    """Map each item to a Result and accumulate into a tuple."""
    values: List[U] = []
    for item in items:
        outcome = function(item)
        if outcome.is_err:
            return cast(Err[E], outcome)
        values.append(outcome.unwrap())
    return Ok(tuple(values))


__all__ = ["Err", "Ok", "Result", "sequence", "traverse"]

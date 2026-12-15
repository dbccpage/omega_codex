"""Deterministic fallback for property tests when hypothesis is absent."""

from __future__ import annotations

import functools
import inspect
import random
from dataclasses import dataclass
from typing import Any, Callable


class HealthCheck:
    function_scoped_fixture = "function_scoped_fixture"


@dataclass(frozen=True)
class _Strategy:
    draw: Callable[[random.Random], Any]

    def map(self, fn: Callable[[Any], Any]) -> _Strategy:
        return _Strategy(lambda rng: fn(self.draw(rng)))

    def filter(self, pred: Callable[[Any], bool]) -> _Strategy:
        def _draw(rng: random.Random) -> Any:
            for _ in range(100):
                val = self.draw(rng)
                if pred(val):
                    return val
            raise RuntimeError("Strategy filter exhausted")

        return _Strategy(_draw)


class strategies:
    @staticmethod
    def integers(min_value: int = -100, max_value: int = 100) -> _Strategy:
        return _Strategy(lambda rng: rng.randint(min_value, max_value))

    @staticmethod
    def booleans() -> _Strategy:
        return _Strategy(lambda rng: rng.choice([False, True]))

    @staticmethod
    def just(value: Any) -> _Strategy:
        return _Strategy(lambda _rng: value)

    @staticmethod
    def sampled_from(elements: list[Any] | tuple[Any, ...]) -> _Strategy:
        seq = tuple(elements)
        return _Strategy(lambda rng: rng.choice(seq))

    @staticmethod
    def lists(elements: _Strategy, min_size: int = 0, max_size: int = 10) -> _Strategy:
        return _Strategy(lambda rng: [elements.draw(rng) for _ in range(rng.randint(min_size, max_size))])

    @staticmethod
    def one_of(*args: _Strategy) -> _Strategy:
        return _Strategy(lambda rng: rng.choice(args).draw(rng))

    @staticmethod
    def binary(min_size: int = 0, max_size: int = 64) -> _Strategy:
        return _Strategy(lambda rng: bytes(rng.getrandbits(8) for _ in range(rng.randint(min_size, max_size))))

    @staticmethod
    def characters(blacklist_characters: str = "", blacklist_categories: tuple[str, ...] = ()) -> str:
        base = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 _-None"
        return "".join(ch for ch in base if ch not in blacklist_characters)

    @staticmethod
    def text(alphabet: str | None = None, min_size: int = 0, max_size: int = 32) -> _Strategy:
        chars = alphabet or "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 \n`="

        def _draw(rng: random.Random) -> str:
            if min_size <= 4 <= max_size and rng.randint(1, 20) <= 3 and "N" in chars:
                return "None"
            return "".join(rng.choice(chars) for _ in range(rng.randint(min_size, max_size)))

        return _Strategy(_draw)


def settings(
    max_examples: int = 15, deadline: Any = None, suppress_health_check: Any = None
) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    def _decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        setattr(fn, "_max_examples", min(max_examples, 15))
        return fn

    return _decorator


def given(**kw_strategies: _Strategy) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    def _decorator(fn: Callable[..., Any]) -> Callable[..., Any]:
        sig = inspect.signature(fn)
        fixture_params = [name for name in sig.parameters if name not in kw_strategies]

        @functools.wraps(fn)
        def _wrapper(*args: Any, **kwargs: Any) -> Any:
            rng = random.Random(0x5EED1234)
            for _ in range(getattr(fn, "_max_examples", 10)):
                drawn = {k: strat.draw(rng) for k, strat in kw_strategies.items()}
                fn(*args, **{**kwargs, **drawn})

        _wrapper.__signature__ = sig.replace(  # type: ignore[attr-defined]
            parameters=[sig.parameters[p] for p in fixture_params]
        )
        return _wrapper

    return _decorator

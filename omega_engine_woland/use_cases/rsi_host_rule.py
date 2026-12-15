"""RSI control slot, host elimination, snapshot target, and grade.

AuthorityEffect: None.

Each hypothesis carries its own verdict and predicted check values. This module
does not import ``workflows.*``.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class Control(str, Enum):
    clean = "clean"
    malformed = "malformed"
    out_of_model = "out_of_model"


def controls_for(index: int) -> Control:
    slot = index % 100
    if slot < 80:
        return Control.clean
    if slot < 90:
        return Control.malformed
    return Control.out_of_model


_MALFORMED = "MALFORMED"


class HostDecision(str, Enum):
    defer = "defer"
    accept = "accept"
    reject = "reject"
    model_mismatch = "model_mismatch"


@dataclass(frozen=True)
class Hypothesis:
    verdict: bool
    predicted: tuple[tuple[object, object], ...]

    def __init__(self, verdict: object, predicted: object) -> None:
        if type(verdict) is not bool:
            raise ValueError("hypothesis verdict must be an exact boolean")
        if type(predicted) is not dict:
            raise ValueError("hypothesis predictions must be an object")
        frozen = tuple(predicted.items())
        try:
            hash((verdict, frozen))
        except TypeError as exc:
            raise ValueError("hypothesis predictions must be hashable") from exc
        object.__setattr__(self, "verdict", verdict)
        object.__setattr__(self, "predicted", frozen)

    def has_check(self, check_id: object) -> bool:
        return any(key == check_id for key, _value in self.predicted)

    def value(self, check_id: object) -> object:
        for key, value in self.predicted:
            if key == check_id:
                return value
        raise ValueError(f"hypothesis has no prediction for check {check_id!r}")


class Space:
    """Hypotheses and the predicted value of each check."""

    def __init__(self, hypotheses: tuple[Hypothesis, ...]):
        if type(hypotheses) is not tuple or any(type(item) is not Hypothesis for item in hypotheses):
            raise ValueError("space entries must be hypotheses")
        self.hypotheses = hypotheses

    def alive(self, observations) -> tuple[Hypothesis, ...]:
        pairs = _observation_pairs(observations)
        for check_id, result in pairs:
            if result == _MALFORMED:
                continue
            if any(not hypothesis.has_check(check_id) for hypothesis in self.hypotheses):
                raise ValueError(f"hypothesis has no prediction for check {check_id!r}")
        return tuple(
            hypothesis
            for hypothesis in self.hypotheses
            if all(
                result == _MALFORMED or hypothesis.value(check_id) == result
                for check_id, result in pairs
            )
        )


def _observation_pairs(observations) -> tuple[tuple[object, object], ...]:
    if type(observations) not in (tuple, list):
        raise ValueError("observations must be a sequence of pairs")
    parsed: list[tuple[object, object]] = []
    for item in observations:
        if type(item) is not tuple or len(item) != 2:
            raise ValueError("observation must be a check id and a result")
        parsed.append((item[0], item[1]))
    return tuple(parsed)


def host_rule(space: Space, observations) -> HostDecision:
    if type(space) is not Space:
        raise ValueError("host rule requires a space")
    alive = space.alive(observations)
    if not alive:
        return HostDecision.model_mismatch
    values = {hypothesis.verdict for hypothesis in alive}
    if values == {True}:
        return HostDecision.accept
    if values == {False}:
        return HostDecision.reject
    return HostDecision.defer


def snapshot_target(control: Control, truth_holds: bool) -> HostDecision:
    if control == Control.out_of_model:
        return HostDecision.model_mismatch
    if truth_holds:
        return HostDecision.accept
    return HostDecision.reject


class HostLabel(str, Enum):
    correct = "correct"
    defer = "defer"
    false_accept = "false_accept"
    false_reject = "false_reject"
    false_mismatch = "false_mismatch"


def classify(decision: HostDecision, wanted: HostDecision) -> HostLabel:
    if decision == wanted:
        return HostLabel.correct
    if decision == HostDecision.defer:
        return HostLabel.defer
    if decision == HostDecision.accept:
        return HostLabel.false_accept
    if decision == HostDecision.reject:
        return HostLabel.false_reject
    if decision == HostDecision.model_mismatch:
        return HostLabel.false_mismatch
    raise ValueError("decision is outside HostDecision")

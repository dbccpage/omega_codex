from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


@dataclass(frozen=True, slots=True)
class DetectorIdentity:
    """The detector that produced the matches, and what it evaluates itself.

    `predicates` are the host danger kinds the detector already evaluates;
    `offsets_are_content` says whether match offsets locate text in the content.
    """

    detector_id: str
    predicates: frozenset[str]
    offsets_are_content: bool

    def __post_init__(self) -> None:
        _text(self.detector_id, "detector_id")
        if type(self.predicates) is not frozenset or any(
            (type(p) is not str for p in self.predicates)
        ):
            raise ValueError("predicates must be a frozenset of str")
        if type(self.offsets_are_content) is not bool:
            raise ValueError("offsets_are_content must be an exact bool")

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


@dataclass(frozen=True, slots=True)
class ImmuneVerdict:
    """What the immune system decided, in OEOP's own terms.

    `blocks` is True when the guarded transition must not proceed (a
    suppressing danger decision, a quorum not reached, a rule refused by the
    thymus). `decision` is the immune system's own label; `rationale` its text.
    """

    blocks: bool
    decision: str
    rationale: str

    def __post_init__(self) -> None:
        if type(self.blocks) is not bool:
            raise TypeError("blocks must be an exact bool")
        _text(self.decision, "decision")
        _text(self.rationale, "rationale")

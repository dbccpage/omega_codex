from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence
from .colours_support import ADMITTED_FINITE_COLOURS
from .colour import Colour


@dataclass(frozen=True)
class ColourSignature:
    """Operadic signature specifying source colours and single target colour."""

    source: tuple[Colour, ...]
    target: Colour

    def __init__(self, source: Sequence[Colour | str], target: Colour | str) -> None:
        from .colour import Colour

        src_colours = tuple((c if isinstance(c, Colour) else Colour(str(c)) for c in source))
        tgt_colour = target if isinstance(target, Colour) else Colour(str(target))
        object.__setattr__(self, "source", src_colours)
        object.__setattr__(self, "target", tgt_colour)

    @property
    def arity(self) -> int:
        return len(self.source)

    @property
    def is_nullary(self) -> bool:
        return len(self.source) == 0

    def __str__(self) -> str:
        src = ", ".join((c.name for c in self.source))
        return f"({src}) -> {self.target.name}"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.source == other.source and self.target == other.target

    def __hash__(self) -> int:
        return hash((type(self), self.source, self.target))

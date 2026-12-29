from __future__ import annotations

from dataclasses import dataclass
from typing import FrozenSet, Iterable, Sequence
from .errors import InvalidColourError
from .colours_support import ADMITTED_FINITE_COLOURS


@dataclass(frozen=True)
class Colour:
    """A single object colour in a multi-coloured symmetric operad."""

    name: str

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name.strip():
            raise InvalidColourError("Colour name must be a non-empty string.")
        if self.name not in ADMITTED_FINITE_COLOURS:
            raise InvalidColourError(
                f"Colour '{self.name}' is not in admitted finite colours: {sorted(list(ADMITTED_FINITE_COLOURS))}"
            )

    def is_admitted(self, vocabulary: FrozenSet[str] = ADMITTED_FINITE_COLOURS) -> bool:
        return self.name in vocabulary

    def __str__(self) -> str:
        return self.name

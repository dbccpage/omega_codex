"""MSS-N Tower Grammar and Stage Retraction Contract.

Governs levels 0 to 21 source-bound grammars and opcode base(N) = 128 + 8*(N-22) for N >= 22.
Enforces stage retraction contract: d_N(u_N(x)) = x.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, Optional, TypeVar

T = TypeVar("T")


@dataclass(frozen=True)
class MSSNTowerStage:
    """A stage N in the MSS-N Tower."""

    stage_level: int
    grammar_version: str

    def opcode_base(self) -> int:
        if self.stage_level < 22:
            return 0
        return 128 + 8 * (self.stage_level - 22)


class MSSNRetractionContract(Generic[T]):
    """Validates that stage up-map u_N and down-map d_N form an exact retraction: d_N(u_N(x)) == x."""

    def __init__(
        self,
        stage_level: int,
        down_map: Callable[[T], Optional[T]],
        up_map: Callable[[T], T],
    ) -> None:
        self.stage_level = stage_level
        self.down_map = down_map
        self.up_map = up_map

    def verify_retraction(self, element: T) -> bool:
        lifted = self.up_map(element)
        retracted = self.down_map(lifted)
        return retracted == element

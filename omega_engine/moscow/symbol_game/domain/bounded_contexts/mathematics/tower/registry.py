"""MSS-N stage catalogue, read from the Rust host.

AuthorityEffect: None.

`STAGES` holds the 101 rows of the pinned stage table
(`omega_engine_pfp/infrastructure/reach/data/stages.tsv`, SHA-256 pinned in
`omega_symbol_game::mssn_tower`). The host parses and checks the table
(action `pfp_tower_stages`); this module only decodes the rows, once per
process, on first access.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from omega_engine_pfp.domain.ports.pfp_tower_port import PfpTowerUnavailable, get_pfp_tower_port

__all__ = ["Stage", "STAGES"]


@dataclass(frozen=True)
class Stage:
    level: int
    title: str
    capability_a: str
    capability_b: str
    obligation: str
    counterexample: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.level,
            self.title,
            self.capability_a,
            self.capability_b,
            self.obligation,
            self.counterexample,
        ) == (
            other.level,
            other.title,
            other.capability_a,
            other.capability_b,
            other.obligation,
            other.counterexample,
        )



STAGES: tuple[Stage, ...]  # filled from the host on first access, see __getattr__


def _decode(row: Any) -> Stage:
    if not isinstance(row, Mapping) or type(row.get("level")) is not int:
        raise PfpTowerUnavailable("pfp_tower_stages answered a malformed row")
    return Stage(
        row["level"],
        str(row["title"]),
        str(row["capability_a"]),
        str(row["capability_b"]),
        str(row["obligation"]),
        str(row["counterexample"]),
    )


def __getattr__(name: str) -> Any:
    if name == "STAGES":
        stages = tuple(_decode(row) for row in get_pfp_tower_port().stages())
        globals()["STAGES"] = stages
        return stages
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

"""Domain port for the native MSS-N tower grammar, stage table and S(n) checks.

AuthorityEffect: None.

The decisions live in the Rust host (`omega_symbol_game::mssn_tower` and
`mssn_sn_stages`, actions `pfp_tower_parse`, `pfp_tower_stages` and
`pfp_sn_stage_checks`). Domain modules shape requests and decode answers
through this port. When no adapter has been registered, the composition-root
default (the native adapter) is installed on first use; a missing or failing
host is the typed error `PfpTowerUnavailable`, never a Python fallback.
"""

from __future__ import annotations

import importlib
from collections.abc import Mapping, Sequence
from typing import Any, Protocol, runtime_checkable

_DEFAULT_ADAPTER = "omega_engine_pfp.infrastructure.adapters.pfp_tower_rust"


class PfpTowerUnavailable(RuntimeError):
    """The native tower host could not answer."""

    code = "PFP_TOWER_HOST_UNAVAILABLE"

    def __init__(self, detail: str) -> None:
        super().__init__(f"{self.code}: {detail}")
        self.detail = detail


@runtime_checkable
class PfpTowerPort(Protocol):
    def parse(self, text: str, profile: str, level: int | None = None) -> Mapping[str, Any]:
        """Answer of `pfp_tower_parse`: `ok`, then `packet`/`wire`/`active` or `error`."""
        ...

    def stages(self) -> Sequence[Mapping[str, Any]]:
        """The 101 rows of the pinned stage table."""
        ...

    def sn_checks(self, separation: tuple[str, str] | None = None) -> Mapping[str, Any]:
        """Answer of `pfp_sn_stage_checks`."""
        ...


_PORT: PfpTowerPort | None = None


def set_pfp_tower_port(port: PfpTowerPort | None) -> None:
    """Register (or, with None, clear) the tower adapter at the composition root."""
    global _PORT
    _PORT = port


def get_pfp_tower_port() -> PfpTowerPort:
    global _PORT
    if _PORT is None:
        _PORT = importlib.import_module(_DEFAULT_ADAPTER).RustPfpTowerAdapter()
    return _PORT


__all__ = [
    "PfpTowerPort",
    "PfpTowerUnavailable",
    "get_pfp_tower_port",
    "set_pfp_tower_port",
]

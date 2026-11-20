"""Symbol Game and MSS-N Tower Domain Models."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .cemetery_dag import CemeteryDAGMiner, CemeteryDAGNode
    from .manifold_retraction import ManifoldRetractionGuard, RetractionTurn, StrictDescentState
    from .mssn_tower import MSSNRetractionContract, MSSNTowerStage
    from .packet_envelopes import PacketEnvelopeV2, WireSyntaxValidator

__all__ = ['RetractionTurn', 'StrictDescentState', 'ManifoldRetractionGuard', 'MSSNTowerStage', 'MSSNRetractionContract', 'PacketEnvelopeV2', 'WireSyntaxValidator', 'CemeteryDAGNode', 'CemeteryDAGMiner']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'CemeteryDAGMiner': ('.cemetery_dag', 'CemeteryDAGMiner'),
    'CemeteryDAGNode': ('.cemetery_dag', 'CemeteryDAGNode'),
    'ManifoldRetractionGuard': ('.manifold_retraction', 'ManifoldRetractionGuard'),
    'RetractionTurn': ('.manifold_retraction', 'RetractionTurn'),
    'StrictDescentState': ('.manifold_retraction', 'StrictDescentState'),
    'MSSNRetractionContract': ('.mssn_tower', 'MSSNRetractionContract'),
    'MSSNTowerStage': ('.mssn_tower', 'MSSNTowerStage'),
    'PacketEnvelopeV2': ('.packet_envelopes', 'PacketEnvelopeV2'),
    'WireSyntaxValidator': ('.packet_envelopes', 'WireSyntaxValidator'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))

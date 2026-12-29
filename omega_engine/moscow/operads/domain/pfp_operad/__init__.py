"""Polarized operad domain package (constructive / interrogative / repair roles).

The coloured operad *prompt* (colours, leaf spans, operators, grafting,
congruence ideals, annihilator decoys) is owned by Rust
(``omega_symbol_game_runtime::operad``) and reached through
``omega_engine.moscow.operads.ffi.RustOperadHost``. Its Python twin was retired.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine.moscow.operads.domain.pfp_operad.errors import ArityMismatchError, IllTypedCompositionError, OperadError, OperadRoleViolationError, ProhibitedEvaluationError, ProhibitedRepairError, SliceViolationError
    from omega_engine.moscow.operads.domain.pfp_operad.graft import GraftSite, PlanarGraft
    from omega_engine.moscow.operads.domain.pfp_operad.morphisms import CandidatePatch, ConstructiveMorphism, Finding, InterrogativeMorphism, RepairMorphism
    from omega_engine.moscow.operads.domain.pfp_operad.operad import PolarizedOperadTriad
    from omega_engine.moscow.operads.domain.pfp_operad.polarity import Polarity

__all__ = ['ArityMismatchError', 'CandidatePatch', 'ConstructiveMorphism', 'Finding', 'GraftSite', 'IllTypedCompositionError', 'InterrogativeMorphism', 'OperadError', 'OperadRoleViolationError', 'PlanarGraft', 'Polarity', 'PolarizedOperadTriad', 'ProhibitedEvaluationError', 'ProhibitedRepairError', 'RepairMorphism', 'SliceViolationError']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ArityMismatchError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'ArityMismatchError'),
    'IllTypedCompositionError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'IllTypedCompositionError'),
    'OperadError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'OperadError'),
    'OperadRoleViolationError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'OperadRoleViolationError'),
    'ProhibitedEvaluationError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'ProhibitedEvaluationError'),
    'ProhibitedRepairError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'ProhibitedRepairError'),
    'SliceViolationError': ('omega_engine.moscow.operads.domain.pfp_operad.errors', 'SliceViolationError'),
    'GraftSite': ('omega_engine.moscow.operads.domain.pfp_operad.graft', 'GraftSite'),
    'PlanarGraft': ('omega_engine.moscow.operads.domain.pfp_operad.graft', 'PlanarGraft'),
    'CandidatePatch': ('omega_engine.moscow.operads.domain.pfp_operad.morphisms', 'CandidatePatch'),
    'ConstructiveMorphism': ('omega_engine.moscow.operads.domain.pfp_operad.morphisms', 'ConstructiveMorphism'),
    'Finding': ('omega_engine.moscow.operads.domain.pfp_operad.morphisms', 'Finding'),
    'InterrogativeMorphism': ('omega_engine.moscow.operads.domain.pfp_operad.morphisms', 'InterrogativeMorphism'),
    'RepairMorphism': ('omega_engine.moscow.operads.domain.pfp_operad.morphisms', 'RepairMorphism'),
    'PolarizedOperadTriad': ('omega_engine.moscow.operads.domain.pfp_operad.operad', 'PolarizedOperadTriad'),
    'Polarity': ('omega_engine.moscow.operads.domain.pfp_operad.polarity', 'Polarity'),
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

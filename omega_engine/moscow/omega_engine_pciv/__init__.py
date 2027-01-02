"""omega_engine_prompt_civilization

Sovereign Clean Architecture package for Prompt Civilization, Lamarckian Retro-Inheritance,
Lineage DAGs, Genetic Prompt Forge, Demographic Reserves, and Epistemic Immunity Gatekeeping.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .controllers.prompt_civ_controller import PromptCivilizationController
    from .controllers.workbench_controller import PromptWorkbenchController
    from .domain.elenchus import ElenchusResult, SocraticElenchusBureau
    from .domain.lamarckian import CochainResidualV1, LamarckianMutationReceiptV1
    from .domain.models import (
        AntibodyEntryV1,
        CemeteryHeadstoneV1,
        CivilizationPrompt,
        CivilizationState,
        CustodyTier,
        DomainPlacementV1,
        ExecutionOccurrenceV1,
        GenealogyEntryV1,
        PopulationTier,
        PromotionDecision,
        PromptGenomeV1,
        PromptPerception,
        PromptViewV1,
        ProtectedSpanV1,
        UnauthorizedAdmissionError,
        hard_domain_eligible,
    )
    from .domain.society import (
        AggregateFitnessVectorV1,
        MigrationPolicyV1,
        PromptCivilizationV1,
        PromptSocietyV1,
    )
    from .ffi import (
        RustPromptCivilizationHost,
        RustPromptWorkbenchHost,
        RustSymbolGameHost,
        find_omega_symbol_game_binary,
        get_default_host,
    )

__version__ = '0.1.0'

__all__ = [
    'AggregateFitnessVectorV1',
    'AntibodyEntryV1',
    'CemeteryHeadstoneV1',
    'CivilizationPrompt',
    'CivilizationState',
    'CochainResidualV1',
    'CustodyTier',
    'DomainPlacementV1',
    'ElenchusResult',
    'ExecutionOccurrenceV1',
    'GenealogyEntryV1',
    'LamarckianMutationReceiptV1',
    'MigrationPolicyV1',
    'PopulationTier',
    'PromotionDecision',
    'PromptCivilizationController',
    'PromptCivilizationV1',
    'PromptGenomeV1',
    'PromptPerception',
    'PromptSocietyV1',
    'PromptViewV1',
    'PromptWorkbenchController',
    'ProtectedSpanV1',
    'RustPromptCivilizationHost',
    'RustPromptWorkbenchHost',
    'RustSymbolGameHost',
    'SocraticElenchusBureau',
    'UnauthorizedAdmissionError',
    '__version__',
    'find_omega_symbol_game_binary',
    'get_default_host',
    'hard_domain_eligible',
]

_EXPORTS: dict[str, tuple[str, str]] = {
    'ElenchusResult': ('.domain.elenchus', 'ElenchusResult'),
    'SocraticElenchusBureau': ('.domain.elenchus', 'SocraticElenchusBureau'),
    'AntibodyEntryV1': ('.domain.models', 'AntibodyEntryV1'),
    'CemeteryHeadstoneV1': ('.domain.models', 'CemeteryHeadstoneV1'),
    'CivilizationPrompt': ('.domain.models', 'CivilizationPrompt'),
    'CivilizationState': ('.domain.models', 'CivilizationState'),
    'CustodyTier': ('.domain.models', 'CustodyTier'),
    'DomainPlacementV1': ('.domain.models', 'DomainPlacementV1'),
    'ExecutionOccurrenceV1': ('.domain.models', 'ExecutionOccurrenceV1'),
    'GenealogyEntryV1': ('.domain.models', 'GenealogyEntryV1'),
    'PopulationTier': ('.domain.models', 'PopulationTier'),
    'PromotionDecision': ('.domain.models', 'PromotionDecision'),
    'PromptGenomeV1': ('.domain.models', 'PromptGenomeV1'),
    'PromptPerception': ('.domain.models', 'PromptPerception'),
    'PromptViewV1': ('.domain.models', 'PromptViewV1'),
    'ProtectedSpanV1': ('.domain.models', 'ProtectedSpanV1'),
    'UnauthorizedAdmissionError': ('.domain.models', 'UnauthorizedAdmissionError'),
    'hard_domain_eligible': ('.domain.models', 'hard_domain_eligible'),
    'CochainResidualV1': ('.domain.lamarckian', 'CochainResidualV1'),
    'LamarckianMutationReceiptV1': ('.domain.lamarckian', 'LamarckianMutationReceiptV1'),
    'AggregateFitnessVectorV1': ('.domain.society', 'AggregateFitnessVectorV1'),
    'MigrationPolicyV1': ('.domain.society', 'MigrationPolicyV1'),
    'PromptCivilizationV1': ('.domain.society', 'PromptCivilizationV1'),
    'PromptSocietyV1': ('.domain.society', 'PromptSocietyV1'),
    'PromptCivilizationController': ('.controllers.prompt_civ_controller', 'PromptCivilizationController'),
    'PromptWorkbenchController': ('.controllers.workbench_controller', 'PromptWorkbenchController'),
    'RustPromptCivilizationHost': ('.ffi', 'RustPromptCivilizationHost'),
    'RustPromptWorkbenchHost': ('.ffi', 'RustPromptWorkbenchHost'),
    'RustSymbolGameHost': ('.ffi', 'RustSymbolGameHost'),
    'find_omega_symbol_game_binary': ('.ffi', 'find_omega_symbol_game_binary'),
    'get_default_host': ('.ffi', 'get_default_host'),
}

_LAZY_IMPORTS = _EXPORTS


def __getattr__(name: str) -> Any:
    target = _EXPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))

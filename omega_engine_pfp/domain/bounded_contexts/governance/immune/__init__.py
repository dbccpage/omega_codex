"""Legacy Symbol Game copy of the epistemic immune domain.

LEGACY COPY (notice added 2026-09-29). The owner of immune logic is the
Epistemic Immune System package, `omega_engine_epistemic_immune_system`
(OEEIS); new code must use it (Woland and OEWAS consume it through ports).
This package is a second, diverged copy kept only because existing callers
import it (the PFP turn driver, Symbol Game tests and the c001 attention-mask
challenge). Its rules now run in Rust
(`omega_epistemic_immune_system::pfp_turn_loop`, action `pfp_immune_turn_loop`)
behind the port in `ports.py`; the Python here shapes requests and decodes
answers. The thymus, Treg, clonal-selection and pharmacy copies had no
production caller and were deleted on 2026-11-10. It is not reconciled with
OEEIS: the danger gate here puts a HIGH or CRITICAL Signal 2 alone into
DEFENSIVE_LOCKDOWN; OEEIS requires both signals to suppress and refuses a
Signal 2 derived from Signal 1 (`TWO_SIGNAL_COLLAPSE`).

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .allostery import AllostericQuorumGate, QuorumState
    from .complement import ComplementCascade, ComplementCascadeReceipt, ComplementStage
    from .danger_gate import (
        DangerDecision,
        DangerEvaluationResult,
        DangerSeverity,
        Signal1AstMatch,
        Signal1Match,
        Signal2Danger,
        Signal2DangerState,
        TwoSignalDangerGate,
        TwoSignalDecision,
    )
    from .mhc import EpitopeSlice, MhcPresentationWindow
    from .ports import ImmuneKernelPort, ImmuneKernelRefusal, register_immune_kernel
    from .proofreading import KineticProofreader

__all__ = ['DangerDecision', 'DangerEvaluationResult', 'DangerSeverity', 'Signal1AstMatch', 'Signal1Match', 'Signal2DangerState', 'Signal2Danger', 'TwoSignalDecision', 'TwoSignalDangerGate', 'AllostericQuorumGate', 'QuorumState', 'ComplementCascade', 'ComplementCascadeReceipt', 'ComplementStage', 'KineticProofreader', 'EpitopeSlice', 'MhcPresentationWindow', 'ImmuneKernelPort', 'ImmuneKernelRefusal', 'register_immune_kernel']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'DangerDecision': ('.danger_gate', 'DangerDecision'),
    'DangerEvaluationResult': ('.danger_gate', 'DangerEvaluationResult'),
    'DangerSeverity': ('.danger_gate', 'DangerSeverity'),
    'Signal1AstMatch': ('.danger_gate', 'Signal1AstMatch'),
    'Signal1Match': ('.danger_gate', 'Signal1Match'),
    'Signal2Danger': ('.danger_gate', 'Signal2Danger'),
    'Signal2DangerState': ('.danger_gate', 'Signal2DangerState'),
    'TwoSignalDangerGate': ('.danger_gate', 'TwoSignalDangerGate'),
    'TwoSignalDecision': ('.danger_gate', 'TwoSignalDecision'),
    'AllostericQuorumGate': ('.allostery', 'AllostericQuorumGate'),
    'QuorumState': ('.allostery', 'QuorumState'),
    'ComplementCascade': ('.complement', 'ComplementCascade'),
    'ComplementCascadeReceipt': ('.complement', 'ComplementCascadeReceipt'),
    'ComplementStage': ('.complement', 'ComplementStage'),
    'EpitopeSlice': ('.mhc', 'EpitopeSlice'),
    'MhcPresentationWindow': ('.mhc', 'MhcPresentationWindow'),
    'KineticProofreader': ('.proofreading', 'KineticProofreader'),
    'ImmuneKernelPort': ('.ports', 'ImmuneKernelPort'),
    'ImmuneKernelRefusal': ('.ports', 'ImmuneKernelRefusal'),
    'register_immune_kernel': ('.ports', 'register_immune_kernel'),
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

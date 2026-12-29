from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[4]))
    __package__ = "omega_engine.moscow.operads.skill_operad"
"coloured_operad.py\n==================\n\nClean Architecture Colored Operad Registry & Multicategory Model.\n\nResponsibilities:\n-----------------\n1. Symbolic Registry & Verification:\n   - ColouredOperad: Central registry tracking colours, declared operations,\n     partial compositions o_i, identity units, and symmetric group orbits.\n   - Capability Slices (AgentSlice): Functorial capability boundaries restricting\n     an agent to its licensed sub-operad with typed ROP Result returns.\n\n2. Executable constructors & Interoperability:\n   - Owns the skill constructors formerly in colored_operad.py and imports\n     planar morphisms, terms, residuals, witnesses and antibodies directly\n     from their domain owners. There is no alternate-spelling module.\n\nResult / DomainError come from omega_engine.moscow.operads.skill_operad.domain.errors (single ROP kernel).\nAuthorityEffect: None. Finite residual structure only.\n"
import json
from dataclasses import dataclass
from itertools import permutations
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    from .domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
try:
    from .domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from .domain.evidence import EMPTY, Residual, Witness
    from .domain.antibodies import AntiMorphism
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from omega_engine.moscow.operads.skill_operad.domain.evidence import EMPTY, Residual, Witness
    from omega_engine.moscow.operads.skill_operad.domain.antibodies import AntiMorphism
from .coloured_operad_support import Color
from .ill_typed_composition_refusal import IllTypedCompositionRefusal
from .missing_colour_refusal import MissingColourRefusal
from .non_monotone_residual_refusal import NonMonotoneResidualRefusal
from .colour import Colour
from .operation import Operation
from .composition_key import CompositionKey
from .coloured_operad_coloured_operad import ColouredOperad
from .agent_slice import AgentSlice
from .coloured_operad_support import make_principal_developer
from .coloured_operad_support import make_type_strengthen
from .coloured_operad_support import make_tester
from .coloured_operad_support import make_apply_contract
from .coloured_operad_support import make_binary_merge
from .coloured_operad_support import _assert_raises
from .coloured_operad_support import _run_tests

if __name__ == "__main__":
    _run_tests()
    print("All coloured_operad constructor self-tests passed.")

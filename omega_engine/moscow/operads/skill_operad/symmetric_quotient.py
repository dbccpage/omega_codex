from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[4]))
    __package__ = "omega_engine.moscow.operads.skill_operad"

"""symmetric_quotient.py

Declared symmetric normalization plus residual comparison candidates.
AuthorityEffect: None. Finite residual structure only.
"""
from itertools import permutations
from typing import Dict, List, Tuple, Optional, Set
from collections import defaultdict
from dataclasses import dataclass, field
import json
from .coloured_operad import ColouredOperad, Operation, Colour, CompositionKey
from .quotient_operad import QuotientFunctor, EvidenceLedger, ResidualEvidence, congruence_key
from .symmetric_quotient_support import admissible_permutations
from .symmetric_orbit_engine import SymmetricOrbitEngine
from .symmetric_quotient_functor import SymmetricQuotientFunctor
from .symmetric_quotient_support import orbit_report

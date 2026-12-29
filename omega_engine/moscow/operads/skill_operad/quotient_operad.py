from __future__ import annotations

"""quotient_operad.py

Candidate quotient analysis for coloured operads.

Matching type signatures and a few scalar residual observations are necessary
diagnostics, not a semantic congruence proof. This module therefore reports
candidate classes but never merges or culls distinct declared operations.

AuthorityEffect: None. Finite residual structure only.
"""
from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, Any
from collections import defaultdict
import json
import math

if __package__:
    from .evidence_observations import classify_residual_rows
    from .coloured_operad import (
        ColouredOperad,
        Colour,
        Operation,
        CompositionKey,
        IllTypedCompositionRefusal,
    )
else:
    from evidence_observations import classify_residual_rows
    from coloured_operad import (
        ColouredOperad,
        Colour,
        Operation,
        CompositionKey,
        IllTypedCompositionRefusal,
    )
from .residual_evidence import ResidualEvidence
from .evidence_ledger import EvidenceLedger
from .quotient_operad_support import congruence_key
from .quotient_functor import QuotientFunctor
from .quotient_operad_support import load_ledgers_from_trace

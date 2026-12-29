from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, Any
from collections import defaultdict
import json
import math
from .evidence_observations import classify_residual_rows


def congruence_key(op: Operation, residual_class: str) -> Tuple:
    """
    Two operations are congruent when this key coincides and both
    possess stable evidence ledgers.
    """
    return (tuple((c.name for c in op.source)), op.target.name, residual_class)


def load_ledgers_from_trace(path: str, q: QuotientFunctor) -> None:
    with open(path, encoding="utf-8") as f:
        rows = json.load(f)
    for observation in classify_residual_rows(rows):
        q.record(
            observation.skill_id, observation.run_id, observation.phi_before, observation.phi_after
        )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .operation import Operation
    from .quotient_functor import QuotientFunctor

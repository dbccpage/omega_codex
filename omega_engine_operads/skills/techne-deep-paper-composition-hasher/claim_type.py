from __future__ import annotations

from enum import Enum
from typing import Any, Dict, List, Optional
from uuid import UUID
from pydantic import BaseModel, ConfigDict, Field


class ClaimType(str, Enum):
    """Classification of formal epistemic claims."""

    THEOREM = "theorem"
    LEMMA = "lemma"
    PROPOSITION = "proposition"
    COROLLARY = "corollary"
    DEFINITION = "definition"
    REMARK = "remark"
    CONJECTURE = "conjecture"
    AXIOM = "axiom"
    EMPIRICAL_ASSERTION = "empirical_assertion"
    NUMERICAL_BOUND = "numerical_bound"

from __future__ import annotations

"""Typed domain errors and invariant violations for OEWAS V3."""
from dataclasses import dataclass
from typing import Tuple
from .oeop_domain_error import OeopDomainError
from .domain_invariant_error import DomainInvariantError
from .schema_mismatch_error import SchemaMismatchError
from .unresolved_residual_error import UnresolvedResidualError
from .authority_ceiling_exceeded_error import AuthorityCeilingExceededError
from .invalid_composition_error import InvalidCompositionError

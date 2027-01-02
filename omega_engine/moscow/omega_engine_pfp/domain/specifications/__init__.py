"""Domain Specifications and Invariant Checkers for PFP.

AuthorityEffect: None.

Encapsulates business rules, predicates, and invariant validators
evaluated against entities, value objects, and aggregates.
"""

from __future__ import annotations

from omega_engine_pfp.domain.specifications import invariants, validation

__all__ = [
    "invariants",
    "validation",
]

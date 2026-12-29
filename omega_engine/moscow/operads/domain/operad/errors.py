from __future__ import annotations

"""
Domain Errors and Railway-Oriented Programming (ROP) Result Monad for Operads.
=============================================================================

AuthorityEffect: None.
"""
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Callable, Generic, TypeVar, Union
from .errors_support import T
from .errors_support import E
from .errors_support import U
from .operad_domain_error import OperadDomainError
from .invalid_colour_error import InvalidColourError
from .arity_mismatch_error import ArityMismatchError
from .ill_typed_composition_error import IllTypedCompositionError
from .operad_associativity_error import OperadAssociativityError
from .slice_violation_error import SliceViolationError
from .missing_unit_error import MissingUnitError
from .errors_support import SKILL_SIGNATURE_REFUSAL_CODES
from .skill_signature_refusal import SkillSignatureRefusal

from __future__ import annotations

"""Domain errors for the operad Bounded Context.

AuthorityEffect: None.
"""
from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError
from .refusal import Refusal
from .unknown_morphism_error import UnknownMorphismError
from .arity_mismatch_error import ArityMismatchError
from .colour_mismatch_error import ColourMismatchError
from .permission_denied_error import PermissionDeniedError
from .residual_honesty_error import ResidualHonestyError
from .trace_ledger_storage_error import TraceLedgerStorageError

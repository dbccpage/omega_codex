"""D-4 ladder choice and Jeremy's selected canonical contract root.

AuthorityEffect: None.
"""

from __future__ import annotations

from . import AuthorityEffect
from .authority_effect import LADDER_ORDER, AuthorityEffectValue, AuthorityRung

CANONICAL_LADDER: tuple[AuthorityRung, ...] = LADDER_ORDER
REFUSED_SPELLINGS = frozenset({"sovereign", "diagnostic_only"})
CANONICAL_CONTRACT_ROOT: str = "omega_engine_governance/contracts/contract_governance"

_MAP = {
    AuthorityEffect.None_: AuthorityEffectValue.NONE,
    AuthorityEffect.EvidenceOnly: AuthorityEffectValue.EVIDENCE_ONLY,
    AuthorityEffect.FactOnly: AuthorityEffectValue.FACT_ONLY,
    AuthorityEffect.RequiresEvaluator: AuthorityEffectValue.REQUESTS_DECISION,
    AuthorityEffect.RequestsDecision: AuthorityEffectValue.REQUESTS_DECISION,
    AuthorityEffect.AuthorizesTransition: AuthorityEffectValue.STATE_TRANSITION,
    AuthorityEffect.StateTransition: AuthorityEffectValue.STATE_TRANSITION,
}


def to_canonical(value: AuthorityEffect) -> AuthorityEffectValue:
    if not isinstance(value, AuthorityEffect):
        raise TypeError("AuthorityEffect member required")
    return _MAP[value]

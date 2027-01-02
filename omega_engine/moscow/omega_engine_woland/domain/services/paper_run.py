"""Domain services for PaperRunGraph research repair calculus.

AuthorityEffect: None.
The policy (claim classification, obligation derivation, stage planning and
fail-closed transition validation) is decided by
``omega_woland::research_policy`` through the ``woland_domain`` action. These
services shape the request and wrap the answer in the domain records.
"""

from __future__ import annotations

from typing import Any, Iterable

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_woland.domain.domain_laws import domain_value
from omega_engine_woland.domain.research.enums import AUTHORITY_EFFECT
from omega_engine_woland.domain.research.errors import PaperRunGraphError
from omega_engine_woland.domain.research.obligation_node import ObligationNode
from omega_engine_woland.domain.research.transition_event import TransitionEvent


def _text(value: Any) -> str:
    return str(getattr(value, "value", value))


class ObligationPolicyService:
    """Claim-to-obligation policy, answered natively."""

    @staticmethod
    def classify_claims(mechanization_classes: Iterable[str]) -> list[dict[str, str]]:
        """Kind and claim ceiling for each mechanization class, in order."""
        return domain_value(
            "claims_classify", mechanization_classes=[m or "" for m in mechanization_classes]
        )

    @classmethod
    def kind_from_mechanization_class(cls, mech: str) -> str:
        return cls.classify_claims([mech])[0]["kind"]

    @classmethod
    def derive_obligations(cls, claims: Iterable[Any]) -> list[Any]:
        rows = domain_value(
            "obligations_derive",
            claims=[
                {
                    "claim_id": str(getattr(c, "claim_id", "")),
                    "kind": _text(getattr(c, "kind", "unknown")),
                    "mechanization_class": str(getattr(c, "mechanization_class", "") or ""),
                    "lean_na_reason": str(getattr(c, "lean_na_reason", "") or ""),
                }
                for c in claims
            ],
        )
        return [ObligationNode(**row) for row in rows]


class StagePipelinePlanningService:
    """Obligation-to-stage planning, answered natively."""

    @staticmethod
    def stages_for_obligations(obs: Iterable[Any]) -> list[str]:
        kinds = [str(getattr(o, "value", getattr(o, "kind", o))) for o in obs]
        return domain_value("stages_for_obligations", kinds=kinds)

    @classmethod
    def recompute_stages(
        cls,
        obligations: Iterable[Any],
        dev_only: bool = False,
    ) -> tuple[list[str], list[str], list[str]]:
        plan = domain_value(
            "stages_recompute",
            obligations=[
                {
                    "kind": str(getattr(o, "kind", o)),
                    "disposition": str(getattr(o, "disposition", "unchecked")),
                }
                for o in obligations
            ],
            dev_only=bool(dev_only),
        )
        return plan["required"], plan["skipped"], plan["notes"]


class TransitionValidatorService:
    """Fail-closed research state transitions, validated natively."""

    @staticmethod
    def validate_transition(ev: Any) -> Result[None, Refusal]:
        answer = domain_value(
            "transition_validate",
            event={
                "role": str(getattr(ev, "role", "")),
                "event_type": str(getattr(ev, "event_type", "")),
                "carrier_hash": str(getattr(ev, "carrier_hash", "") or ""),
                "post_build": bool(getattr(ev, "post_build", False)),
                "source_mutated_after_build": bool(
                    getattr(ev, "source_mutated_after_build", False)
                ),
                "claims_pass": bool(getattr(ev, "claims_pass", False)),
                "authority_effect": str(getattr(ev, "authority_effect", "None") or "None"),
            },
        )
        refusal = answer["refusal"]
        if refusal is None:
            return Ok(None)
        return Err(Refusal(code=refusal["code"], message=refusal["message"], locus=refusal["locus"]))

    @classmethod
    def validate_transition_dict(cls, d: dict[str, Any]) -> Result[None, Refusal]:
        ev = TransitionEvent(
            role=str(d.get("role") or ""),
            event_type=str(d.get("event_type") or ""),
            carrier_hash=str(d.get("carrier_hash") or ""),
            candidate_hash=str(d.get("candidate_hash") or ""),
            post_build=bool(d.get("post_build")),
            source_mutated_after_build=bool(d.get("source_mutated_after_build")),
            claims_pass=bool(d.get("claims_pass")),
            authority_effect=str(d.get("authority_effect") or AUTHORITY_EFFECT),
        )
        return cls.validate_transition(ev)

    @classmethod
    def validate_transition_or_raise(cls, ev: Any) -> None:
        res = cls.validate_transition(ev)
        if res.is_err:
            ref = res.unwrap_err()
            raise PaperRunGraphError(ref.message)


__all__ = [
    "ObligationPolicyService",
    "StagePipelinePlanningService",
    "TransitionValidatorService",
]

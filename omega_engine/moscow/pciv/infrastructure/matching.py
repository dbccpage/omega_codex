"""Precedent matching and reference trail evaporation.

Enforces:
- F-DOMAIN-01: Hard domain eligibility check (excludes Shelved, Dormant, or unadmitted prompts).
- F-SELECT-02: Unmeasured prompts receive exploration quota among eligible population.
- F-BIO-04: Evaporation is per contribution, epoch-based, and view-only.
AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple


class ReferenceTrailEvaporationCalculatorV1:
    """Calculates exact rational evaporated weights for reference trail uses."""

    def __init__(self, half_life_epochs: int = 10) -> None:
        if half_life_epochs <= 0:
            raise ValueError("half_life_epochs must be positive")
        self.half_life_epochs = half_life_epochs

    def calculate_weight(
        self,
        uses: Sequence[Tuple[int, int]],
        current_epoch: int,
    ) -> Fraction:
        from ..ffi import get_default_host

        payload = {
            "operation": "calculate_evaporation_weight",
            "uses": [list(u) for u in uses],
            "current_epoch": current_epoch,
            "half_life_epochs": self.half_life_epochs,
        }
        res = get_default_host().invoke_runtime("prompt_civilization", payload)
        if hasattr(res, "is_err") and res.is_err:
            ref = res.unwrap_err()
            raise RuntimeError(f"{getattr(ref, 'code', 'ERROR')}: {getattr(ref, 'message', str(ref))}")
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        if not outcome.get("success"):
            err = outcome.get("error") or "Unknown error"
            raise RuntimeError(f"PROMPT_CIVILIZATION_ERROR: {err}")
        result = outcome.get("result", {})
        refusal = result.get("refusal")
        if refusal:
            raise RuntimeError(f"{refusal.get('code')}: {refusal.get('message')}")
        val = result["outcome"]["value"]
        return Fraction(val["total_weight"])


def is_candidate_eligible(c: Dict[str, Any], query_domain: Optional[str] = None) -> bool:
    """Check if candidate satisfies retrieval eligibility and hard domain eligibility."""
    # 1. Retrieval eligibility: must not be Shelved or Dormant
    retrieval = c.get("retrieval_eligibility", "Active")
    if retrieval in ("Shelved", "Dormant"):
        return False

    # 2. Domain placement: must not be PROPOSED or unadmitted
    placement = c.get("domain_placement") or c.get("placement", {}).get("disposition")
    if placement in ("PROPOSED", "INDEXED_UNREAD", "QUARANTINED"):
        return False

    # If query domain specified, verify read scope
    if query_domain is not None:
        scope = c.get("read_scope") or c.get("placement", {}).get("read_scope", [])
        if scope and query_domain not in scope:
            return False

    return True


class PrecedentMatcherV1:
    """Selects prompt precedents respecting exploration quotas for unmeasured candidates."""

    def __init__(self, exploration_quota_slots: int = 1) -> None:
        self.exploration_quota_slots = exploration_quota_slots

    def select_precedents(
        self,
        candidates: Sequence[Dict[str, Any]],
        count: int = 2,
        query_domain: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        from ..ffi import get_default_host

        payload = {
            "operation": "select_precedents",
            "candidates": list(candidates),
            "count": count,
            "query_domain": query_domain,
            "exploration_quota_slots": self.exploration_quota_slots,
        }
        res = get_default_host().invoke_runtime("prompt_civilization", payload)
        if hasattr(res, "is_err") and res.is_err:
            ref = res.unwrap_err()
            raise RuntimeError(f"{getattr(ref, 'code', 'ERROR')}: {getattr(ref, 'message', str(ref))}")
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        if not outcome.get("success"):
            err = outcome.get("error") or "Unknown error"
            raise RuntimeError(f"PROMPT_CIVILIZATION_ERROR: {err}")
        result = outcome.get("result", {})
        refusal = result.get("refusal")
        if refusal:
            raise RuntimeError(f"{refusal.get('code')}: {refusal.get('message')}")
        val = result["outcome"]["value"]
        selected_indices = val["selected_indices"]
        return [candidates[idx] for idx in selected_indices]


__all__ = [
    "PrecedentMatcherV1",
    "ReferenceTrailEvaporationCalculatorV1",
    "is_candidate_eligible",
]

PromptPatternMatcherV1 = PrecedentMatcherV1

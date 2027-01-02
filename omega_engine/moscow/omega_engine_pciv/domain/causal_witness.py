"""Sealed causal witnesses. A caller dict is not a witness.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from typing import Any

PLACEHOLDER_WITNESS = "sha256:causal_witness_ok"
_SHA256 = re.compile(r"^sha256:[0-9a-f]{64}$")


def is_sealed_digest(digest: Any) -> bool:
    return isinstance(digest, str) and _SHA256.fullmatch(digest) is not None and digest != PLACEHOLDER_WITNESS


def canonical_witness_body(body: Any) -> str:
    return json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def canonical_lineage_witness_body(parent_id: str, child_id: str, relationship: str) -> str:
    return json.dumps(
        ["omega.lineage.edge.v1", parent_id, child_id, relationship],
        separators=(",", ":"),
        ensure_ascii=True,
    )


@dataclass(frozen=True)
class SealedCausalWitness:
    """Digest bound to canonical JSON. Construction refuses a mismatched or placeholder digest."""

    receipt_sha256: str
    canonical_body: str

    def __post_init__(self) -> None:
        if not is_sealed_digest(self.receipt_sha256):
            raise ValueError("CAUSAL_WITNESS_REQUIRED: witness digest is not a sealed sha256")
        expected = "sha256:" + hashlib.sha256(self.canonical_body.encode("utf-8")).hexdigest()
        if self.receipt_sha256 != expected:
            raise ValueError("CAUSAL_WITNESS_REQUIRED: witness digest does not match its body")


def seal_causal_witness(body: Any) -> SealedCausalWitness:
    canonical = canonical_witness_body(body)
    digest = "sha256:" + hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return SealedCausalWitness(digest, canonical)


def seal_lineage_witness(parent_id: str, child_id: str, relationship: Any) -> SealedCausalWitness:
    rel_str = relationship.value if hasattr(relationship, "value") else str(relationship)
    canonical = canonical_lineage_witness_body(parent_id, child_id, rel_str)
    digest = "sha256:" + hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return SealedCausalWitness(digest, canonical)


__all__ = [
    "PLACEHOLDER_WITNESS",
    "SealedCausalWitness",
    "canonical_lineage_witness_body",
    "canonical_witness_body",
    "is_sealed_digest",
    "seal_causal_witness",
    "seal_lineage_witness",
]

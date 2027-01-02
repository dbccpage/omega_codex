"""Constants and wire domain schemas for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.domain.shared_kernel import DEFAULT_REQUIRED_FIELDS

PROMPT_ARTIFACT_SCHEMA: str = "omega.symbol-game.prompt-artifact.v1"
PROMPT_ARTIFACT_FAMILY: str = "prompt_artifact"
PAYLOAD_DOMAIN: str = "omega.symbol-game.prompt-artifact-payload.v1"
REGIME_DOMAIN: str = "omega.symbol-game.regime-definition.v1"

ELIMINATION_RECEIPT_SCHEMA: str = "omega.symbol-game.elimination-receipt.v1"
ELIMINATION_RECEIPT_FAMILY: str = "elimination_receipt"
ELIMINATION_RECEIPT_DOMAIN: str = "omega.symbol-game.elimination-receipt.v1"
AUTHORITY_EFFECT_NONE: str = "None"
DEFAULT_REQUIRED_REPLY_FIELDS: tuple[str, ...] = DEFAULT_REQUIRED_FIELDS

__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "DEFAULT_REQUIRED_FIELDS",
    "DEFAULT_REQUIRED_REPLY_FIELDS",
    "ELIMINATION_RECEIPT_DOMAIN",
    "ELIMINATION_RECEIPT_FAMILY",
    "ELIMINATION_RECEIPT_SCHEMA",
    "PAYLOAD_DOMAIN",
    "PROMPT_ARTIFACT_FAMILY",
    "PROMPT_ARTIFACT_SCHEMA",
    "REGIME_DOMAIN",
]

"""Persistence and projection crash recovery for Prompt Civ (Operating System Adapter).

Re-exports VerifiedProjectionEngineV1 and associated types from
omega_engine_prompt_civilization.infrastructure.persistence.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_prompt_civilization.infrastructure.persistence import (
    CORRUPTION_CODES,
    GENESIS_PREV_SHA256,
    PromptCivProjectionEngineV1,
    PromptProjectionV1,
    RecoveredProjections,
    VerifiedProjectionEngineV1,
    VerifiedRecoveredProjections,
    compute_event_sha256,
)

__all__ = [
    "CORRUPTION_CODES",
    "GENESIS_PREV_SHA256",
    "PromptCivProjectionEngineV1",
    "PromptProjectionV1",
    "RecoveredProjections",
    "VerifiedProjectionEngineV1",
    "VerifiedRecoveredProjections",
    "compute_event_sha256",
]

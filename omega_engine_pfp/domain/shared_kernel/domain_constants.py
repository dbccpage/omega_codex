"""Shared Kernel: Core Domain Constants and Pydantic Meta-Schema.

Eliminates duplicated magic strings and raw string literals across domain packages.
AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Any

from pydantic import BaseModel, ConfigDict

# ------------------------------------------------------------------------------
# Discrete Enums for Categorical Domains
# ------------------------------------------------------------------------------

class AuthorityEffectConstant(str, Enum):
    """Canonical AuthorityEffect values."""

    NONE = "None"


class TerminalStatusConstant(str, Enum):
    """Canonical terminal status values."""

    PASS = "PASS"
    FAIL = "FAIL"
    REFUSED = "REFUSED"
    ACCEPTED = "ACCEPTED"
    OPEN = "OPEN"
    CLOSED = "CLOSED"


class VerificationOutcomeConstant(str, Enum):
    """Calculus and verification outcome values."""

    REDERIVED = "rederived"
    CONTRADICTED = "contradicted"
    UNCHECKABLE = "uncheckable"
    REFUSED = "refused"


class RegexPatternConstant(str, Enum):
    """Common regular expression validation patterns."""

    SHA256_HEX = r"^[0-9a-f]{64}$"
    STAGE = r"^s[0-9]+$"
    DEFAULT_ID = r"^[a-zA-Z0-9_\-\.:]{1,128}$"
    SCHEMA_VERSION = r"^[a-zA-Z0-9_\-\.]+\.v[0-9]+$"


class CommonKeyConstant(str, Enum):
    """Ubiquitous field and dictionary keys across domain aggregates."""

    SCHEMA_VERSION = "schema_version"
    TASK_ID = "task_id"
    PACKET_ID = "packet_id"
    CANDIDATE_ID = "candidate_id"
    CARRIER_ID = "carrier_id"
    RECEIPT_ID = "receipt_id"
    SOURCE_ID = "source_id"
    CASE_ID = "case_id"
    STATUS = "status"
    TERMINAL_STATUS = "terminal_status"
    DISPOSITION = "disposition"
    OBJECTIVE = "objective"
    FAMILY = "family"
    REASON = "reason"
    CONTENT_SHA256 = "content_sha256"
    SOURCE_SHA256 = "source_sha256"
    PROPOSAL_SHA256 = "proposal_sha256"
    PROMPT_SHA256 = "prompt_sha256"
    AUTHORITY_EFFECT = "authority_effect"


class PolicyIdentifierConstant(str, Enum):
    """Standard domain policy and governance IDs."""

    DEFAULT_POLICY_ID = "SPK-001"


class ExtensionKindConstant(str, Enum):
    """Document and asset classification tokens."""

    MARKDOWN = "markdown"
    STRUCTURED_DATA = "structured_data"
    NOTEBOOK = "notebook"
    SOURCE_CODE = "source_code"
    ASSET = "asset"
    TABULAR_DATA = "tabular_data"
    DIAGRAM_SOURCE = "diagram_source"
    TEXT_RECORD = "text_record"
    PLACEHOLDER = "placeholder"
    OTHER = "other"


# ------------------------------------------------------------------------------
# Direct Module Constants for High-Frequency Access
# ------------------------------------------------------------------------------

AUTHORITY_EFFECT_NONE: str = AuthorityEffectConstant.NONE.value
DEFAULT_POLICY_ID: str = PolicyIdentifierConstant.DEFAULT_POLICY_ID.value

PATTERN_SHA256_HEX: str = RegexPatternConstant.SHA256_HEX.value
PATTERN_STAGE: str = RegexPatternConstant.STAGE.value
PATTERN_DEFAULT_ID: str = RegexPatternConstant.DEFAULT_ID.value
PATTERN_SCHEMA_VERSION: str = RegexPatternConstant.SCHEMA_VERSION.value

STATUS_PASS: str = TerminalStatusConstant.PASS.value
STATUS_FAIL: str = TerminalStatusConstant.FAIL.value
STATUS_REFUSED: str = TerminalStatusConstant.REFUSED.value
STATUS_ACCEPTED: str = TerminalStatusConstant.ACCEPTED.value
STATUS_OPEN: str = TerminalStatusConstant.OPEN.value
STATUS_CLOSED: str = TerminalStatusConstant.CLOSED.value

OUTCOME_REDERIVED: str = VerificationOutcomeConstant.REDERIVED.value
OUTCOME_CONTRADICTED: str = VerificationOutcomeConstant.CONTRADICTED.value
OUTCOME_UNCHECKABLE: str = VerificationOutcomeConstant.UNCHECKABLE.value

EXTRA_FORBID: str = "forbid"
MODE_AFTER: str = "after"


# ------------------------------------------------------------------------------
# Pydantic Model for Domain Constants Catalog
# ------------------------------------------------------------------------------

class DomainConstants(BaseModel):
    """Frozen Pydantic model encapsulating common domain constants."""

    model_config = ConfigDict(frozen=True, extra="forbid")

    authority_effect: str = AUTHORITY_EFFECT_NONE
    default_policy_id: str = DEFAULT_POLICY_ID

    pattern_sha256_hex: str = PATTERN_SHA256_HEX
    pattern_stage: str = PATTERN_STAGE
    pattern_default_id: str = PATTERN_DEFAULT_ID
    pattern_schema_version: str = PATTERN_SCHEMA_VERSION

    status_pass: str = STATUS_PASS
    status_fail: str = STATUS_FAIL
    status_refused: str = STATUS_REFUSED
    status_accepted: str = STATUS_ACCEPTED
    status_open: str = STATUS_OPEN
    status_closed: str = STATUS_CLOSED

    outcome_rederived: str = OUTCOME_REDERIVED
    outcome_contradicted: str = OUTCOME_CONTRADICTED
    outcome_uncheckable: str = OUTCOME_UNCHECKABLE

    key_schema_version: str = CommonKeyConstant.SCHEMA_VERSION.value
    key_task_id: str = CommonKeyConstant.TASK_ID.value
    key_packet_id: str = CommonKeyConstant.PACKET_ID.value
    key_candidate_id: str = CommonKeyConstant.CANDIDATE_ID.value
    key_carrier_id: str = CommonKeyConstant.CARRIER_ID.value
    key_receipt_id: str = CommonKeyConstant.RECEIPT_ID.value
    key_source_id: str = CommonKeyConstant.SOURCE_ID.value
    key_case_id: str = CommonKeyConstant.CASE_ID.value
    key_status: str = CommonKeyConstant.STATUS.value
    key_terminal_status: str = CommonKeyConstant.TERMINAL_STATUS.value
    key_disposition: str = CommonKeyConstant.DISPOSITION.value
    key_objective: str = CommonKeyConstant.OBJECTIVE.value
    key_family: str = CommonKeyConstant.FAMILY.value
    key_reason: str = CommonKeyConstant.REASON.value
    key_content_sha256: str = CommonKeyConstant.CONTENT_SHA256.value
    key_source_sha256: str = CommonKeyConstant.SOURCE_SHA256.value
    key_proposal_sha256: str = CommonKeyConstant.PROPOSAL_SHA256.value
    key_prompt_sha256: str = CommonKeyConstant.PROMPT_SHA256.value
    key_authority_effect: str = CommonKeyConstant.AUTHORITY_EFFECT.value

    extra_forbid: str = EXTRA_FORBID
    mode_after: str = MODE_AFTER

    def as_dict(self) -> dict[str, Any]:
        """Return constants dictionary for external consumption."""
        return self.model_dump()


DomainConstants.model_rebuild()

DEFAULT_DOMAIN_CONSTANTS = DomainConstants()

__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "AuthorityEffectConstant",
    "CommonKeyConstant",
    "DEFAULT_DOMAIN_CONSTANTS",
    "DEFAULT_POLICY_ID",
    "DomainConstants",
    "EXTRA_FORBID",
    "ExtensionKindConstant",
    "MODE_AFTER",
    "OUTCOME_CONTRADICTED",
    "OUTCOME_REDERIVED",
    "OUTCOME_UNCHECKABLE",
    "PATTERN_DEFAULT_ID",
    "PATTERN_SCHEMA_VERSION",
    "PATTERN_SHA256_HEX",
    "PATTERN_STAGE",
    "PolicyIdentifierConstant",
    "RegexPatternConstant",
    "STATUS_ACCEPTED",
    "STATUS_CLOSED",
    "STATUS_FAIL",
    "STATUS_OPEN",
    "STATUS_PASS",
    "STATUS_REFUSED",
    "TerminalStatusConstant",
    "VerificationOutcomeConstant",
]

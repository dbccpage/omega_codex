"""Carrier types for one LLM turn run root.

AuthorityEffect: None.
"""


import json
from dataclasses import dataclass, field
from typing import Any, Mapping

from omega_engine_pfp.domain.shared_kernel.canonical import (
    CanonicalizationError,
    domain_digest,
)
from omega_engine_pfp.domain.validation import (
    MAX_ARRAY_LENGTH,
    _fail,
    _require_digest,
    _require_exact_dict,
    _require_fields,
    _require_nonnegative_int,
    _require_stable_id,
    _require_string,
)

LLM_TURN_SCHEMA = "omega.symbol-game.llm-turn.v1"
LLM_TURN_CONTENT_SCHEMA = "omega.symbol-game.llm-turn-content.v1"
LLM_TURN_RUN_ROOT_SCHEMA = "omega.symbol-game.llm-turn-run-root.v1"
LLM_TURN_ATTEMPT_SCHEMA = "omega.symbol-game.llm-turn-attempt.v1"

LLM_TURN_PACKET_FAMILY = "llm_turn_v1"
LLM_TURN_FAMILY = "llm_turn"

PAYLOAD_DOMAIN = "omega.symbol-game.llm-turn-payload.v1"
CONTENT_DOMAIN = "omega.symbol-game.llm-turn-content.v1"
RUN_ROOT_DOMAIN = "omega.symbol-game.llm-turn-run-root.v1"
TURN_MANIFEST_DOMAIN = "omega.symbol-game.llm-turn-manifest.v1"

LLM_TURN_TERMINAL_TARGET = "TypedTurnOrProsePromptRefused"
LLM_TURN_EVIDENCE_CEILING = "ReplayableLabEvidence"
LLM_TURN_ORACLE_POLICY = "IndependentHostEvaluationRequired"

LLM_TURN_ENVELOPE_CONSTRAINTS = (
    "authority_effect_none",
    "objective_bound",
    "budgets_bound",
    "parent_packet_id_bound",
    "model_verdicts_untrusted",
    "consequential_turns_require_packet",
)

ALLOWED_ROLES = frozenset({"user", "assistant", "system", "tool"})
ALLOWED_TURN_KINDS = frozenset(
    {
        "prose",
        "code_change",
        "claimed_result",
        "tool_result",
        "status",
    }
)
CONSEQUENTIAL_TURN_KINDS = frozenset({"code_change", "claimed_result"})
REQUIRED_REPLY_FIELD_IDS = frozenset(
    {
        "PACKET_ID",
        "PARENT",
        "CANDIDATE",
        "RUN_ROOT",
        "OPEN_OBSTRUCTIONS",
        "AUTHORITY_EFFECT",
        "RESIDUAL_COLOUR",
    }
)
DEFAULT_REQUIRED_REPLY_FIELDS = (
    "AUTHORITY_EFFECT",
    "CANDIDATE",
    "OPEN_OBSTRUCTIONS",
    "PACKET_ID",
    "PARENT",
    "RESIDUAL_COLOUR",
    "RUN_ROOT",
)
RUN_ROOT_TERMINAL_STATUSES = frozenset(
    {
        "BudgetExhausted",
        "InvalidPacket",
        "OpenEvaluation",
        "PacketizedTurn",
        "ProsePromptRefused",
        "TransportValidated",
        "TypedRefusal",
    }
)
ATTEMPT_DISPOSITIONS = frozenset(
    {
        "AcceptedForEvaluation",
        "BudgetExhausted",
        "Refused",
    }
)

MAX_CANDIDATE_BUDGET = 32
MAX_OPERATION_BUDGET = 4096
MAX_CANONICAL_PAYLOAD_BYTES = 256 * 1024
MAX_CONTENT_BYTES = 1024 * 1024
MAX_REFUSALS = 256
MAX_ATTEMPTS = 64

REFUSAL_PROSE_PROMPT_REFUSED = "PROSE_PROMPT_REFUSED"
REFUSAL_MISSING_REPLY_FIELD = "MISSING_REPLY_FIELD"
REFUSAL_CONTENT_DIGEST_MISMATCH = "CONTENT_DIGEST_MISMATCH"
REFUSAL_CANDIDATE_BUDGET_EXCEEDED = "CANDIDATE_BUDGET_EXCEEDED"
REFUSAL_OPERATION_BUDGET_EXCEEDED = "OPERATION_BUDGET_EXCEEDED"
REFUSAL_MODEL_VERDICT_UNTRUSTED = "MODEL_VERDICT_UNTRUSTED"
REFUSAL_MARKDOWN_CLAIM_INJECTION = "MARKDOWN_CLAIM_INJECTION"
REFUSAL_REFUSAL_ERASURE = "REFUSAL_ERASURE"
REFUSAL_AUTHORITY_NON_NONE = "AUTHORITY_EFFECT_NON_NONE"
REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET = "CONSEQUENTIAL_WITHOUT_PACKET"
REFUSAL_INVALID_MACHINE_BLOCK = "INVALID_MACHINE_BLOCK"
REFUSAL_PACKET_ID_ABSENT = "PACKET_ID_ABSENT_WITH_KNOWN_PACKET"
REFUSAL_PARENT_ABSENT = "PARENT_ABSENT_WITH_KNOWN_PARENT"
REFUSAL_MACHINE_FIELD_ORDER = "MACHINE_FIELD_ORDER_INVALID"
REFUSAL_REPLY_NOT_BOUND = "REPLY_TEXT_NOT_BOUND_TO_CANDIDATE"
REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN = "VERIFIED_PROPOSAL_FORBIDDEN"
REFUSAL_TERMINAL_NOT_DERIVED = "TERMINAL_NOT_DERIVED_FROM_EVIDENCE"
REFUSAL_CANDIDATE_CONTENT_MISBIND = "CANDIDATE_CONTENT_MISBIND"
REFUSAL_ATTEMPT_ID_MISBIND = "ATTEMPT_ID_MISBIND"
REFUSAL_CONTENT_BYTES_REQUIRED = "CONTENT_BYTES_REQUIRED_FOR_CONSEQUENTIAL"
REFUSAL_REPLY_REQUIRED = "REPLY_TEXT_REQUIRED_FOR_CONSEQUENTIAL"
REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY = "POSITIVE_TERMINAL_NEEDS_EVIDENCE_REPLAY"
REFUSAL_EXACT_WITHOUT_DUAL_WITNESS = "EXACT_WITHOUT_DUAL_WITNESS"
REFUSAL_EXACT_RESIDUAL_WITHOUT_DUAL_WITNESS = "EXACT_RESIDUAL_WITHOUT_DUAL_WITNESS"
REFUSAL_HOST_BINDING_OPEN = "HOST_BINDING_OPEN"
OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED = "CLAIM_EVALUATOR_RECEIPT_REQUIRED"
POSITIVE_LLM_TERMINALS = frozenset({"TransportValidated", "PacketizedTurn"})


def _canonical_json_size(value: Any) -> int:
    try:
        encoded = json.dumps(
            value,
            ensure_ascii=False,
            allow_nan=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
    except (TypeError, ValueError) as exc:
        raise CanonicalizationError("value is not strict JSON data") from exc
    return len(encoded)


def _validate_ordered_unique_strings(
    value: Any, label: str, *, maximum: int = MAX_ARRAY_LENGTH
) -> tuple[str, ...]:
    if type(value) is not tuple or any(type(item) is not str for item in value):
        _fail(f"{label} must be an exact tuple of strings")
    if len(value) > maximum:
        _fail(f"{label} exceeds the array resource limit")
    for index, item in enumerate(value):
        _require_string(item, f"{label}[{index}]", nonempty=True)
    if tuple(sorted(value)) != value or len(value) != len(set(value)):
        _fail(f"{label} must be unique and sorted")
    return value


def _string_tuple_from_wire(
    value: Any, label: str, *, maximum: int = MAX_ARRAY_LENGTH
) -> tuple[str, ...]:
    if type(value) is not list:
        _fail(f"{label} must be an array")
    if len(value) > maximum:
        _fail(f"{label} exceeds the array resource limit")
    result = tuple(
        _require_string(item, f"{label}[{index}]", nonempty=True)
        for index, item in enumerate(value)
    )
    return _validate_ordered_unique_strings(result, label, maximum=maximum)


def _turn_manifest_root(
    *,
    objective: str,
    role: str,
    turn_kind: str,
    content_sha256: str,
    parent_packet_id: str | None,
    conversation_root_id: str | None,
) -> str:
    return domain_digest(
        TURN_MANIFEST_DOMAIN,
        {
            "content_sha256": content_sha256,
            "conversation_root_id": conversation_root_id,
            "objective": objective,
            "parent_packet_id": parent_packet_id,
            "role": role,
            "turn_kind": turn_kind,
        },
    )

@dataclass(frozen=True, slots=True)
class LlmTurnContentArtifactV1:
    """Immutable content-addressed binding for one turn body."""

    packet_id: str
    producer_id: str
    content_encoding: str
    content_sha256: str
    content_byte_count: int
    claimed_summary: str | None = None
    schema_version: str = field(default=LLM_TURN_CONTENT_SCHEMA)
    authority_effect: str = field(default="None")
    explicit_task_id: str | None = None
    explicit_payload: Any = None

    def __post_init__(self) -> None:
        _require_digest(self.packet_id, "packet_id")
        _require_stable_id(self.producer_id, "producer_id")
        _require_string(self.content_encoding, "content_encoding", nonempty=True)
        if self.content_encoding != "utf8-lf-v1":
            _fail("content_encoding is unsupported")
        _require_digest(self.content_sha256, "content_sha256")
        _require_nonnegative_int(self.content_byte_count, "content_byte_count")
        if self.content_byte_count > MAX_CONTENT_BYTES:
            _fail("content_byte_count exceeds the content resource limit")
        if self.claimed_summary is not None:
            _require_string(self.claimed_summary, "claimed_summary")
        if self.schema_version != LLM_TURN_CONTENT_SCHEMA:
            _fail("llm-turn content schema version is unsupported")
        if self.authority_effect != "None":
            _fail("llm-turn content artifacts must carry AuthorityEffect None")

    @property
    def task_id(self) -> str:
        if self.explicit_task_id is not None:
            return self.explicit_task_id
        return self.task_packet_id

    @property
    def payload(self) -> Any:
        return self.explicit_payload

    def identity_fields(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "packet_id": self.packet_id,
            "producer_id": self.producer_id,
            "content_encoding": self.content_encoding,
            "content_sha256": self.content_sha256,
            "content_byte_count": self.content_byte_count,
            "claimed_summary": self.claimed_summary,
            "authority_effect": self.authority_effect,
        }

    @property
    def content_id(self) -> str:
        return domain_digest(CONTENT_DOMAIN, self.identity_fields())

    def to_dict(self) -> dict[str, Any]:
        return {
            "content_id": self.content_id,
            **self.identity_fields(),
        }

    @classmethod
    def from_dict(cls, wire: Mapping[str, Any]) -> "LlmTurnContentArtifactV1":
        wire = _require_exact_dict(wire, "llm-turn content artifact")
        if "passed" in wire or "promotion_eligible" in wire or "verified" in wire:
            _fail("content artifact carries forbidden authority-bearing fields")
        _require_fields(
            wire,
            frozenset(
                {
                    "schema_version",
                    "content_id",
                    "packet_id",
                    "producer_id",
                    "content_encoding",
                    "content_sha256",
                    "content_byte_count",
                    "claimed_summary",
                    "authority_effect",
                }
            ),
            "llm-turn content artifact",
        )
        expected = _require_digest(wire["content_id"], "content_id")
        artifact = cls(
            packet_id=_require_digest(wire["packet_id"], "packet_id"),
            producer_id=_require_stable_id(wire["producer_id"], "producer_id"),
            content_encoding=_require_string(
                wire["content_encoding"], "content_encoding", nonempty=True
            ),
            content_sha256=_require_digest(wire["content_sha256"], "content_sha256"),
            content_byte_count=_require_nonnegative_int(
                wire["content_byte_count"], "content_byte_count"
            ),
            claimed_summary=(
                None
                if wire["claimed_summary"] is None
                else _require_string(wire["claimed_summary"], "claimed_summary")
            ),
            schema_version=_require_string(
                wire["schema_version"], "schema_version", nonempty=True
            ),
            authority_effect=_require_string(
                wire["authority_effect"], "authority_effect", nonempty=True
            ),
        )
        if expected != artifact.content_id:
            _fail("content_id does not match canonical wire content")
        return artifact


@dataclass(frozen=True, slots=True)
class LlmTurnAttemptV1:
    """One attach/evaluate attempt against an llm_turn packet."""

    attempt_index: int
    candidate_id: str
    content_id: str
    operation_count: int
    disposition: str
    refusal_codes: tuple[str, ...]
    schema_version: str = field(default=LLM_TURN_ATTEMPT_SCHEMA)
    authority_effect: str = field(default="None")
    explicit_task_id: str | None = None
    explicit_payload: Any = None

    def __post_init__(self) -> None:
        if type(self.attempt_index) is not int or self.attempt_index < 0:
            _fail("attempt_index must be a nonnegative integer")
        _require_digest(self.candidate_id, "candidate_id")
        _require_digest(self.content_id, "content_id")
        _require_nonnegative_int(self.operation_count, "operation_count")
        _require_string(self.disposition, "attempt disposition", nonempty=True)
        if self.disposition not in ATTEMPT_DISPOSITIONS:
            _fail("attempt disposition is unsupported")
        codes = _validate_ordered_unique_strings(
            self.refusal_codes, "attempt refusal_codes", maximum=MAX_REFUSALS
        )
        object.__setattr__(self, "refusal_codes", codes)
        if self.disposition == "AcceptedForEvaluation" and codes:
            _fail("accepted attempts cannot carry refusal codes")
        if self.disposition != "AcceptedForEvaluation" and not codes:
            _fail("refused/budget attempts require refusal codes")
        if self.schema_version != LLM_TURN_ATTEMPT_SCHEMA:
            _fail("attempt schema version is unsupported")
        if self.authority_effect != "None":
            _fail("attempts must carry AuthorityEffect None")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "attempt_index": self.attempt_index,
            "candidate_id": self.candidate_id,
            "content_id": self.content_id,
            "operation_count": self.operation_count,
            "disposition": self.disposition,
            "refusal_codes": list(self.refusal_codes),
            "authority_effect": self.authority_effect,
        }

    @classmethod
    def from_dict(cls, wire: Mapping[str, Any]) -> "LlmTurnAttemptV1":
        wire = _require_exact_dict(wire, "llm-turn attempt")
        _require_fields(
            wire,
            frozenset(
                {
                    "schema_version",
                    "attempt_index",
                    "candidate_id",
                    "content_id",
                    "operation_count",
                    "disposition",
                    "refusal_codes",
                    "authority_effect",
                }
            ),
            "llm-turn attempt",
        )
        return cls(
            attempt_index=_require_nonnegative_int(
                wire["attempt_index"], "attempt_index"
            ),
            candidate_id=_require_digest(wire["candidate_id"], "candidate_id"),
            content_id=_require_digest(wire["content_id"], "content_id"),
            operation_count=_require_nonnegative_int(
                wire["operation_count"], "operation_count"
            ),
            disposition=_require_string(
                wire["disposition"], "attempt disposition", nonempty=True
            ),
            refusal_codes=_string_tuple_from_wire(
                wire["refusal_codes"], "attempt refusal_codes", maximum=MAX_REFUSALS
            ),
            schema_version=_require_string(
                wire["schema_version"], "schema_version", nonempty=True
            ),
            authority_effect=_require_string(
                wire["authority_effect"], "authority_effect", nonempty=True
            ),
        )


@dataclass(frozen=True, slots=True)
class LlmTurnRunRootV1:
    """Complete llm-turn run root linking task, candidates, and terminal."""

    task_packet_id: str
    task_packet_sha256: str
    turn_kind: str
    candidate_ids: tuple[str, ...]
    content_ids: tuple[str, ...]
    attempts: tuple[LlmTurnAttemptV1, ...]
    refusals: tuple[str, ...]
    terminal_status: str
    open_obstruction_ids: tuple[str, ...]
    schema_version: str = field(default=LLM_TURN_RUN_ROOT_SCHEMA)
    authority_effect: str = field(default="None")
    explicit_task_id: str | None = None
    explicit_payload: Any = None

    def __post_init__(self) -> None:
        _require_digest(self.task_packet_id, "task_packet_id")
        _require_digest(self.task_packet_sha256, "task_packet_sha256")
        _require_string(self.turn_kind, "turn_kind", nonempty=True)
        if self.turn_kind not in ALLOWED_TURN_KINDS:
            _fail("turn_kind is unsupported")
        candidates = _validate_ordered_unique_strings(
            self.candidate_ids, "candidate_ids", maximum=MAX_CANDIDATE_BUDGET
        )
        contents = _validate_ordered_unique_strings(
            self.content_ids, "content_ids", maximum=MAX_CANDIDATE_BUDGET
        )
        object.__setattr__(self, "candidate_ids", candidates)
        object.__setattr__(self, "content_ids", contents)
        if type(self.attempts) is not tuple or any(
            not isinstance(item, LlmTurnAttemptV1) for item in self.attempts
        ):
            _fail("attempts must be a tuple of LlmTurnAttemptV1")
        if len(self.attempts) > MAX_ATTEMPTS:
            _fail("attempts exceed the resource limit")
        for index, attempt in enumerate(self.attempts):
            if attempt.attempt_index != index:
                _fail("attempts must be contiguous and zero-indexed")
        refusals = _validate_ordered_unique_strings(
            self.refusals, "refusals", maximum=MAX_REFUSALS
        )
        object.__setattr__(self, "refusals", refusals)
        _require_string(self.terminal_status, "terminal_status", nonempty=True)
        if self.terminal_status == "VerifiedProposal":
            _fail(REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN)
        if self.terminal_status not in RUN_ROOT_TERMINAL_STATUSES:
            _fail("terminal_status is unsupported")
        open_ids = _validate_ordered_unique_strings(
            self.open_obstruction_ids,
            "open_obstruction_ids",
            maximum=MAX_REFUSALS,
        )
        object.__setattr__(self, "open_obstruction_ids", open_ids)
        if self.terminal_status in {"TransportValidated", "PacketizedTurn"}:
            if not candidates or not contents or not self.attempts:
                _fail(
                    "TransportValidated/PacketizedTurn requires candidates, "
                    "content, and attempts"
                )
            if refusals:
                _fail(
                    "TransportValidated/PacketizedTurn cannot retain refusals"
                )
        if self.terminal_status == "TransportValidated" and open_ids:
            _fail("TransportValidated cannot retain open obstructions")
        if self.terminal_status == "TypedRefusal" and not refusals:
            _fail("TypedRefusal requires at least one refusal code")
        if self.terminal_status == "ProsePromptRefused" and (
            REFUSAL_PROSE_PROMPT_REFUSED not in refusals
        ):
            _fail("ProsePromptRefused requires PROSE_PROMPT_REFUSED")
        if self.schema_version != LLM_TURN_RUN_ROOT_SCHEMA:
            _fail("llm-turn run root schema version is unsupported")
        if self.authority_effect != "None":
            _fail("llm-turn run roots must carry AuthorityEffect None")

    @property
    def task_id(self) -> str:
        if self.explicit_task_id is not None:
            return self.explicit_task_id
        return self.task_packet_id

    @property
    def payload(self) -> Any:
        return self.explicit_payload

    def identity_fields(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "task_packet_id": self.task_packet_id,
            "task_packet_sha256": self.task_packet_sha256,
            "turn_kind": self.turn_kind,
            "candidate_ids": list(self.candidate_ids),
            "content_ids": list(self.content_ids),
            "attempts": [attempt.to_dict() for attempt in self.attempts],
            "refusals": list(self.refusals),
            "terminal_status": self.terminal_status,
            "open_obstruction_ids": list(self.open_obstruction_ids),
            "authority_effect": self.authority_effect,
        }

    @property
    def run_root_id(self) -> str:
        return domain_digest(RUN_ROOT_DOMAIN, self.identity_fields())

    def to_dict(self) -> dict[str, Any]:
        return {
            "run_root_id": self.run_root_id,
            **self.identity_fields(),
        }

    @classmethod
    def from_dict(cls, wire: Mapping[str, Any]) -> "LlmTurnRunRootV1":
        wire = _require_exact_dict(wire, "llm-turn run root")
        if "passed" in wire or "promotion_eligible" in wire or "verified" in wire:
            _fail("run root carries forbidden authority-bearing fields")
        _require_fields(
            wire,
            frozenset(
                {
                    "schema_version",
                    "run_root_id",
                    "task_packet_id",
                    "task_packet_sha256",
                    "turn_kind",
                    "candidate_ids",
                    "content_ids",
                    "attempts",
                    "refusals",
                    "terminal_status",
                    "open_obstruction_ids",
                    "authority_effect",
                }
            ),
            "llm-turn run root",
        )
        expected = _require_digest(wire["run_root_id"], "run_root_id")
        raw_attempts = wire["attempts"]
        if type(raw_attempts) is not list or len(raw_attempts) > MAX_ATTEMPTS:
            _fail("attempts must be a bounded array")
        root = cls(
            task_packet_id=_require_digest(wire["task_packet_id"], "task_packet_id"),
            task_packet_sha256=_require_digest(
                wire["task_packet_sha256"], "task_packet_sha256"
            ),
            turn_kind=_require_string(wire["turn_kind"], "turn_kind", nonempty=True),
            candidate_ids=_string_tuple_from_wire(
                wire["candidate_ids"],
                "candidate_ids",
                maximum=MAX_CANDIDATE_BUDGET,
            ),
            content_ids=_string_tuple_from_wire(
                wire["content_ids"], "content_ids", maximum=MAX_CANDIDATE_BUDGET
            ),
            attempts=tuple(LlmTurnAttemptV1.from_dict(item) for item in raw_attempts),
            refusals=_string_tuple_from_wire(
                wire["refusals"], "refusals", maximum=MAX_REFUSALS
            ),
            terminal_status=_require_string(
                wire["terminal_status"], "terminal_status", nonempty=True
            ),
            open_obstruction_ids=_string_tuple_from_wire(
                wire["open_obstruction_ids"],
                "open_obstruction_ids",
                maximum=MAX_REFUSALS,
            ),
            schema_version=_require_string(
                wire["schema_version"], "schema_version", nonempty=True
            ),
            authority_effect=_require_string(
                wire["authority_effect"], "authority_effect", nonempty=True
            ),
        )
        if expected != root.run_root_id:
            _fail("run_root_id does not match canonical wire content")
        return root

"""Semantic, content-addressed roots for bounded research-family runs.

This module deliberately separates replay identity from occurrence identity.
Trace timestamps, random run identifiers, temporary paths, challenges, and the
TraceLogger's occurrence hash chain are not authority and do not participate in
the semantic DDA root.  All remaining declared evidence is canonicalized and
hashed.  The resulting receipt is still lab evidence: ``authority_effect`` is
always ``"None"`` and no signature or authentication claim is made here.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping

from omega_engine_governance.contracts.ddc_packets import (
    DDATapeDFA,
    DDATapeValidationError,
)


SEMANTIC_STEP_SCHEMA = "omega.symbol-game.semantic-dda-step.v1"

MAX_TRACE_BYTES = 16 * 1024 * 1024
MAX_TRACE_LINE_BYTES = 1024 * 1024
MAX_TRACE_STEPS = 4096
MAX_SEMANTIC_DEPTH = 64
MAX_SEMANTIC_COLLECTION_ITEMS = 4096
MAX_RUN_ROOT_STRING_BYTES = 8192


# Keys in this exact allowlist carry occurrence metadata rather than scientific
# semantics.  Matching is case-insensitive but never suffix- or substring-based.
# In particular, ``source_path`` is not discarded merely because it contains
# the word "path".
OCCURRENCE_ONLY_KEYS = frozenset(
    {
        "artifact_path",
        "challenge",
        "challenge_id",
        "created_at",
        "jsonl_path",
        "nonce",
        "occurrence_id",
        "oesos_trace",
        "output_path",
        "packet_artifact",
        "path",
        "prev_step_hash",
        "recorded_at",
        "run_id",
        "runner_id",
        "step_hash",
        "step_id",
        "source_intake_artifact",
        "temp_path",
        "temporary_path",
        "timestamp",
        "timestamp_utc",
        "trace_path",
        "uuid",
        "uuid_hex",
    }
)

_TRACE_REQUIRED_FIELDS = frozenset(
    {
        "schema_version",
        "dda_dialect",
        "timestamp_utc",
        "runner_id",
        "campaign",
        "run_id",
        "step_id",
        "letter",
        "effect",
        "action_name",
        "cochain_dim",
        "coboundary_map",
        "input_state",
        "output_state",
        "witness",
        "obstruction_id",
        "residual_before",
        "residual_after",
        "residual_delta",
        "residual_energy",
        "structure_delta",
        "evidence",
        "refusal_reason",
        "authority_effect",
        "prev_step_hash",
        "step_hash",
    }
)
_TRACE_OPTIONAL_OCCURRENCE_FIELDS = OCCURRENCE_ONLY_KEYS - _TRACE_REQUIRED_FIELDS
_TRACE_PROFILES = {
    "omega.dda.trace.v2": ("dda_dialect", "DDA_STEP_"),
    "omega.ddc.trace.v2": ("ddc_dialect", "DDC_STEP_"),
}
_DIGEST_PATTERN = re.compile(r"^[0-9a-f]{64}$")


class ResearchRunRootError(ValueError):
    """Raised when a semantic run root or one of its artifacts fails closed."""


def _canonical_json(value: Any) -> str:
    try:
        return json.dumps(
            value,
            ensure_ascii=False,
            allow_nan=False,
            sort_keys=True,
            separators=(",", ":"),
        )
    except (TypeError, ValueError) as exc:
        raise ResearchRunRootError("value has no strict JSON representation") from exc


def _domain_digest(domain: str, value: Any) -> str:
    if type(domain) is not str or not domain:
        raise ResearchRunRootError("digest domain must be a nonempty string")
    payload = domain.encode("utf-8") + b"\x00" + _canonical_json(value).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _is_digest(value: Any) -> bool:
    return type(value) is str and _DIGEST_PATTERN.fullmatch(value) is not None


def _require_digest(value: Any, label: str) -> str:
    if not _is_digest(value):
        raise ResearchRunRootError(f"{label} must be a lowercase SHA-256 digest")
    return value


def _require_nonempty_string(value: Any, label: str) -> str:
    if type(value) is not str or not value or value != value.strip():
        raise ResearchRunRootError(f"{label} must be a trimmed nonempty string")
    if len(value.encode("utf-8")) > MAX_RUN_ROOT_STRING_BYTES:
        raise ResearchRunRootError(f"{label} exceeds the string resource limit")
    return value


def _require_optional_string(value: Any, label: str) -> str | None:
    if value is None:
        return None
    return _require_nonempty_string(value, label)


def _require_exact_fields(
    value: Any,
    expected: frozenset[str],
    label: str,
) -> Mapping[str, Any]:
    if type(value) is not dict or any(type(key) is not str for key in value):
        raise ResearchRunRootError(f"{label} must be an exact JSON object")
    actual = frozenset(value)
    missing = expected - actual
    unknown = actual - expected
    if missing:
        raise ResearchRunRootError(
            f"{label} is missing fields: {', '.join(sorted(missing))}"
        )
    if unknown:
        raise ResearchRunRootError(
            f"{label} has unknown fields: {', '.join(sorted(unknown))}"
        )
    return value


def _float_hex(value: Any, label: str) -> str | None:
    if value is None:
        return None
    if type(value) not in {int, float}:
        raise ResearchRunRootError(f"{label} must be a finite number or null")
    try:
        number = float(value)
    except (OverflowError, ValueError) as exc:
        raise ResearchRunRootError(f"{label} must be finite") from exc
    if not math.isfinite(number):
        raise ResearchRunRootError(f"{label} must be finite")
    return number.hex()


def _validate_float_hex(value: Any, label: str) -> str | None:
    if value is None:
        return None
    if type(value) is not str:
        raise ResearchRunRootError(f"{label} must be a canonical float hex or null")
    try:
        number = float.fromhex(value)
    except ValueError as exc:
        raise ResearchRunRootError(f"{label} is not a float hex") from exc
    if not math.isfinite(number) or number.hex() != value:
        raise ResearchRunRootError(f"{label} is not a canonical finite float hex")
    return value


def _duplicate_rejecting_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ResearchRunRootError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def _reject_json_constant(value: str) -> None:
    raise ResearchRunRootError(f"non-finite JSON number is refused: {value}")


def _loads_json(text: str, label: str) -> Any:
    try:
        return json.loads(
            text,
            object_pairs_hook=_duplicate_rejecting_object,
            parse_constant=_reject_json_constant,
        )
    except ResearchRunRootError:
        raise
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise ResearchRunRootError(f"invalid JSON in {label}") from exc


def _sanitize_semantic_value(value: Any, *, depth: int = 0) -> Any:
    """Canonicalize evidence while dropping only declared occurrence fields.

    Occurrence values are never harvested as global replacement tokens.  A path,
    UUID, or challenge may also be legitimate scientific data elsewhere in a
    record; rewriting matching strings outside their declared field would make
    distinct semantic traces collide.
    """

    if depth > MAX_SEMANTIC_DEPTH:
        raise ResearchRunRootError("semantic evidence exceeds the nesting limit")
    if value is None or type(value) in {bool, int}:
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ResearchRunRootError("semantic evidence contains a non-finite float")
        return {"$float_hex": value.hex()}
    if type(value) is str:
        return value
    if type(value) is list:
        if len(value) > MAX_SEMANTIC_COLLECTION_ITEMS:
            raise ResearchRunRootError("semantic evidence collection is too large")
        return [_sanitize_semantic_value(item, depth=depth + 1) for item in value]
    if type(value) is tuple:
        if len(value) > MAX_SEMANTIC_COLLECTION_ITEMS:
            raise ResearchRunRootError("semantic evidence collection is too large")
        return [_sanitize_semantic_value(item, depth=depth + 1) for item in value]
    if type(value) is dict:
        if len(value) > MAX_SEMANTIC_COLLECTION_ITEMS:
            raise ResearchRunRootError("semantic evidence object is too large")
        sanitized: dict[str, Any] = {}
        for key in sorted(value):
            if type(key) is not str:
                raise ResearchRunRootError("semantic evidence keys must be strings")
            if key.casefold() in OCCURRENCE_ONLY_KEYS:
                continue
            sanitized[key] = _sanitize_semantic_value(value[key], depth=depth + 1)
        return sanitized
    raise ResearchRunRootError(
        f"unsupported semantic evidence value: {type(value).__qualname__}"
    )


@dataclass(frozen=True, slots=True)
class SemanticDdaStepV1:
    """Occurrence-free semantic view of one TraceLogger step."""

    letter: str
    operation: str
    input_type: str
    output_type: str
    certificate: str
    residual_before_hex: str | None
    residual_after_hex: str | None
    effect: str
    obstruction_id: str | None
    evidence_root: str

    def __post_init__(self) -> None:
        _require_nonempty_string(self.letter, "DDA letter")
        _require_nonempty_string(self.operation, "DDA operation")
        _require_nonempty_string(self.input_type, "DDA input_type")
        _require_nonempty_string(self.output_type, "DDA output_type")
        _require_nonempty_string(self.certificate, "DDA certificate")
        _validate_float_hex(self.residual_before_hex, "residual_before_hex")
        _validate_float_hex(self.residual_after_hex, "residual_after_hex")
        _require_nonempty_string(self.effect, "DDA effect")
        _require_optional_string(self.obstruction_id, "DDA obstruction_id")
        _require_digest(self.evidence_root, "DDA evidence_root")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": SEMANTIC_STEP_SCHEMA,
            "letter": self.letter,
            "operation": self.operation,
            "input_type": self.input_type,
            "output_type": self.output_type,
            "certificate": self.certificate,
            "residual_before_hex": self.residual_before_hex,
            "residual_after_hex": self.residual_after_hex,
            "effect": self.effect,
            "obstruction_id": self.obstruction_id,
            "evidence_root": self.evidence_root,
        }

    @classmethod
    def from_dict(cls, value: Any) -> SemanticDdaStepV1:
        wire = _require_exact_fields(
            value,
            frozenset(
                {
                    "schema_version",
                    "letter",
                    "operation",
                    "input_type",
                    "output_type",
                    "certificate",
                    "residual_before_hex",
                    "residual_after_hex",
                    "effect",
                    "obstruction_id",
                    "evidence_root",
                }
            ),
            "semantic DDA step",
        )
        if wire["schema_version"] != SEMANTIC_STEP_SCHEMA:
            raise ResearchRunRootError("unsupported semantic DDA step schema")
        return cls(
            letter=wire["letter"],
            operation=wire["operation"],
            input_type=wire["input_type"],
            output_type=wire["output_type"],
            certificate=wire["certificate"],
            residual_before_hex=wire["residual_before_hex"],
            residual_after_hex=wire["residual_after_hex"],
            effect=wire["effect"],
            obstruction_id=wire["obstruction_id"],
            evidence_root=wire["evidence_root"],
        )


def _semantic_step_from_record(record: Any, line_number: int) -> SemanticDdaStepV1:
    if type(record) is not dict or any(type(key) is not str for key in record):
        raise ResearchRunRootError(f"trace line {line_number} must be an object")
    schema = record.get("schema_version")
    profile = _TRACE_PROFILES.get(schema) if type(schema) is str else None
    if profile is None:
        raise ResearchRunRootError(f"trace line {line_number} has an unsupported schema")
    dialect_key, _ = profile
    required = (_TRACE_REQUIRED_FIELDS - {"dda_dialect"}) | {dialect_key}
    keys = frozenset(record)
    missing = required - keys
    unknown = keys - required - _TRACE_OPTIONAL_OCCURRENCE_FIELDS
    if missing:
        raise ResearchRunRootError(
            f"trace line {line_number} is missing fields: {', '.join(sorted(missing))}"
        )
    if unknown:
        raise ResearchRunRootError(
            f"trace line {line_number} has unknown fields: {', '.join(sorted(unknown))}"
        )
    if record["authority_effect"] != "None":
        raise ResearchRunRootError(f"trace line {line_number} elevates authority")
    for key in (
        dialect_key,
        "runner_id",
        "campaign",
        "run_id",
        "step_id",
        "letter",
        "effect",
        "action_name",
        "cochain_dim",
        "coboundary_map",
        "input_state",
        "output_state",
        "witness",
    ):
        _require_nonempty_string(record[key], f"trace line {line_number} {key}")
    if record["letter"] not in {"C", "R", "E", "I", "Λ", "Lambda", "L", "D", "M", "T", "Z"}:
        raise ResearchRunRootError("DDA trace record must contain exactly one letter")
    _require_optional_string(
        record["obstruction_id"], f"trace line {line_number} obstruction_id"
    )
    _require_optional_string(
        record["refusal_reason"], f"trace line {line_number} refusal_reason"
    )
    _float_hex(record["residual_before"], "residual_before")
    _float_hex(record["residual_after"], "residual_after")
    _float_hex(record["residual_delta"], "residual_delta")
    _float_hex(record["residual_energy"], "residual_energy")
    if type(record["structure_delta"]) is not dict:
        raise ResearchRunRootError("trace structure_delta must be an object")
    if type(record["evidence"]) is not dict:
        raise ResearchRunRootError("trace evidence must be an object")
    if record["prev_step_hash"] is not None:
        _require_digest(record["prev_step_hash"], "trace prev_step_hash")
    _require_digest(record["step_hash"], "trace step_hash")

    evidence_payload = {
        "trace_schema": record["schema_version"],
        dialect_key: record[dialect_key],
        "cochain_dim": record["cochain_dim"],
        "coboundary_map": record["coboundary_map"],
        "residual_delta": record["residual_delta"],
        "residual_energy": record["residual_energy"],
        "structure_delta": record["structure_delta"],
        "evidence": record["evidence"],
        "refusal_reason": record["refusal_reason"],
        "authority_effect": record["authority_effect"],
    }
    sanitized_evidence = _sanitize_semantic_value(evidence_payload)
    evidence_root = _domain_digest(
        "omega.symbol-game.semantic-dda-evidence.v1", sanitized_evidence
    )

    def semantic_text(key: str) -> str:
        sanitized = _sanitize_semantic_value(record[key])
        if type(sanitized) is not str or not sanitized:
            raise ResearchRunRootError(f"trace {key} has no semantic text")
        return sanitized

    obstruction = record["obstruction_id"]
    if obstruction is not None:
        obstruction = _sanitize_semantic_value(obstruction)
    return SemanticDdaStepV1(
        letter=semantic_text("letter"),
        operation=semantic_text("action_name"),
        input_type=semantic_text("input_state"),
        output_type=semantic_text("output_state"),
        certificate=semantic_text("witness"),
        residual_before_hex=_float_hex(record["residual_before"], "residual_before"),
        residual_after_hex=_float_hex(record["residual_after"], "residual_after"),
        effect=semantic_text("effect"),
        obstruction_id=obstruction,
        evidence_root=evidence_root,
    )


def semantic_dda_root(steps: tuple[SemanticDdaStepV1, ...]) -> str:
    """Return an order-sensitive, domain-separated hash chain for DDA steps."""

    if type(steps) is not tuple or not steps:
        raise ResearchRunRootError("semantic DDA trace must be a nonempty tuple")
    if any(type(step) is not SemanticDdaStepV1 for step in steps):
        raise ResearchRunRootError("semantic DDA trace contains an invalid step")
    head = _domain_digest(
        "omega.symbol-game.semantic-dda-chain.seed.v1",
        {"schema_version": SEMANTIC_STEP_SCHEMA},
    )
    for index, step in enumerate(steps):
        head = _domain_digest(
            "omega.symbol-game.semantic-dda-chain.step.v1",
            {"index": index, "previous": head, "step": step.to_dict()},
        )
    return _domain_digest(
        "omega.symbol-game.semantic-dda-chain.terminal.v1",
        {"step_count": len(steps), "head": head},
    )


def _native_trace_step_hash(record: Mapping[str, Any]) -> str:
    payload = {key: value for key, value in record.items() if key != "step_hash"}
    encoded = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        default=str,
    )
    return hashlib.sha256(encoded.encode("utf-8")).hexdigest()


def _validate_native_trace_chain(records: tuple[dict[str, Any], ...]) -> None:
    if not records:
        raise ResearchRunRootError("DDA trace must contain at least one step")
    first = records[0]
    dialect_key, step_prefix = _TRACE_PROFILES[first["schema_version"]]
    stable_fields = ("schema_version", dialect_key, "runner_id", "campaign", "run_id")
    previous: dict[str, Any] | None = None
    for index, record in enumerate(records, start=1):
        if any(record.get(field) != first[field] for field in stable_fields):
            raise ResearchRunRootError(
                "DDA trace occurrence identity changed mid-chain"
            )
        if record["step_id"] != f"{step_prefix}{index:03d}":
            raise ResearchRunRootError("DDA trace step sequence is not canonical")
        expected_parent = None if previous is None else previous["step_hash"]
        if record["prev_step_hash"] != expected_parent:
            raise ResearchRunRootError("DDA trace prev_step_hash chain is broken")
        if record["step_hash"] != _native_trace_step_hash(record):
            raise ResearchRunRootError("DDA trace step_hash does not replay")
        if previous is not None:
            if previous["output_state"] != record["input_state"]:
                raise ResearchRunRootError("DDA trace state continuity is broken")
            if previous["residual_after"] != record["residual_before"]:
                raise ResearchRunRootError("DDA trace residual continuity is broken")

        before = record["residual_before"]
        after = record["residual_after"]
        expected_delta = (
            None if before is None or after is None else float(after) - float(before)
        )
        if record["residual_delta"] != expected_delta:
            raise ResearchRunRootError("DDA trace residual_delta does not replay")
        expected_energy = 0.0 if after is None else float(after)
        if record["residual_energy"] != expected_energy:
            raise ResearchRunRootError("DDA trace residual_energy does not replay")

        letter = record["letter"]
        effect = record["effect"]
        if letter == "E":
            if (
                effect != "obstruction_eliminated"
                or not record["obstruction_id"]
                or before is None
                or after is None
                or float(after) >= float(before)
            ):
                raise ResearchRunRootError("DDA E step does not eliminate obstruction")
        if letter in {"L", "Lambda", "Λ"} and (
            effect != "structure_added" or not record["structure_delta"]
        ):
            raise ResearchRunRootError("DDA lift step lacks declared structure")
        if letter == "Z" and (
            effect != "refusal" or before != after or not record["refusal_reason"]
        ):
            raise ResearchRunRootError("DDA Z step does not retain a typed refusal")
        if letter == "I" and effect != "integration":
            raise ResearchRunRootError("DDA I step lacks integration semantics")
        if letter == "T" and effect != "terminalization":
            raise ResearchRunRootError("DDA T step lacks terminal semantics")
        previous = record

    tape = ".".join(record["letter"] for record in records)
    try:
        DDATapeDFA.validate(tape, dialect=first[dialect_key])
    except DDATapeValidationError as exc:
        raise ResearchRunRootError("DDA trace violates its declared grammar") from exc


def _read_validated_trace_records(trace_path: str | Path) -> tuple[dict[str, Any], ...]:
    path = Path(trace_path)
    try:
        byte_count = path.stat().st_size
        if byte_count > MAX_TRACE_BYTES:
            raise ResearchRunRootError("DDA trace exceeds the byte resource limit")
        data = path.read_bytes()
        if len(data) != byte_count:
            raise ResearchRunRootError("DDA trace changed while it was read")
        text = data.decode("utf-8", errors="strict")
    except ResearchRunRootError:
        raise
    except (OSError, UnicodeError) as exc:
        raise ResearchRunRootError(f"cannot read DDA trace: {path}") from exc
    lines = text.splitlines()
    if not lines:
        raise ResearchRunRootError("DDA trace must contain at least one step")
    if len(lines) > MAX_TRACE_STEPS:
        raise ResearchRunRootError("DDA trace exceeds the step resource limit")
    if any(len(line.encode("utf-8")) > MAX_TRACE_LINE_BYTES for line in lines):
        raise ResearchRunRootError("DDA trace line exceeds the byte resource limit")
    records = tuple(
        _loads_json(line, f"trace line {number}")
        for number, line in enumerate(lines, start=1)
    )
    steps = tuple(
        _semantic_step_from_record(record, number)
        for number, record in enumerate(records, start=1)
    )
    del steps
    _validate_native_trace_chain(records)
    return records


def semantic_dda_from_trace(
    trace_path: str | Path,
) -> tuple[tuple[SemanticDdaStepV1, ...], str]:
    """Strictly decode a TraceLogger JSONL file and derive its semantic root."""

    records = _read_validated_trace_records(trace_path)
    steps = tuple(
        _semantic_step_from_record(record, number)
        for number, record in enumerate(records, start=1)
    )
    return steps, semantic_dda_root(steps)


def semantic_dda_from_records(
    records: tuple[dict[str, Any], ...],
) -> tuple[tuple[SemanticDdaStepV1, ...], str]:
    """Validate original trace records extracted from a checked storage envelope.

    Envelope custody belongs to its storage owner. This operation still checks
    the original occurrence hashes, grammar, effects and continuity.
    """
    if type(records) is not tuple or not records or len(records) > MAX_TRACE_STEPS:
        raise ResearchRunRootError("DDA trace record count is invalid")
    try:
        lines = tuple(json.dumps(row, ensure_ascii=False, allow_nan=False).encode("utf-8")
                      for row in records)
    except (ValueError, TypeError, UnicodeError) as exc:
        raise ResearchRunRootError("DDA trace records are not finite UTF-8 JSON") from exc
    raw = b"\n".join(lines)
    if len(raw) > MAX_TRACE_BYTES:
        raise ResearchRunRootError("DDA trace exceeds the byte resource limit")
    if any(len(line) > MAX_TRACE_LINE_BYTES for line in lines):
        raise ResearchRunRootError("DDA trace line exceeds the byte resource limit")
    steps = tuple(_semantic_step_from_record(row, i) for i, row in enumerate(records, 1))
    _validate_native_trace_chain(records)
    return steps, semantic_dda_root(steps)



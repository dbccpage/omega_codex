from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any, Mapping, cast
from .canonical import canonical_id
from .constants import AUTHORITY_EFFECT_NONE, DIGEST_PATTERN, IDENTIFIER_PATTERN

MAX_ANTI_SKILL_ITEMS = 64
MAX_ANTI_SKILL_TEXT_BYTES = 4096
MAX_PREDICATE_ATOMS = 16
SUBJECT_SCHEMA_V1 = "omega.antiskill.subject.v1"
PREDICATE_ATOM_SCHEMA_V1 = "omega.antiskill.predicate-atom.v1"
PREDICATE_EXPRESSION_SCHEMA_V1 = "omega.antiskill.predicate-expression.v1"
SPEC_SCHEMA_V2 = "omega.antiskill.spec.v2"
FIXTURE_CASE_SCHEMA_V1 = "omega.antiskill.fixture-case.v1"
FIXTURE_BANK_SCHEMA_V1 = "omega.antiskill.fixture-bank.v1"
CASE_RESULT_SCHEMA_V1 = "omega.antiskill.case-result.v1"
EVALUATION_RECEIPT_SCHEMA_V2 = "omega.antiskill.evaluation-receipt.v2"
HUMAN_DECISION_SCHEMA_V1 = "omega.antiskill.human-admission-decision.v1"
VERIFIED_REGISTRY_SCHEMA_V1 = "omega.antiskill.verified-registry.v1"
ACTIVATION_PROFILE_SCHEMA_V1 = "omega.antiskill.activation-profile.v1"
HIT_SCHEMA_V1 = "omega.antiskill.hit.v1"
CLAIM_MODES = frozenset({"PROPOSAL", "BOUNDED", "UNRESTRICTED", "SELF_CERTIFIED"})
REQUESTED_EFFECTS = frozenset(
    {"NONE", "FINDING", "HOLD", "REFUSE", "ACTION_LICENSE", "ENGINE_TRANSITION", "MERGE", "PUBLISH"}
)
HIT_DISPOSITIONS = frozenset({"FINDING", "HOLD", "REFUSE"})
PREDICATE_OPERATORS = frozenset({"EQUAL_FIELDS", "NOT_SUBSET_FIELDS", "VALUE_IN", "IS_EMPTY"})
PREDICATE_MODES = frozenset({"ALL", "ANY"})
SUBJECT_FIELDS = frozenset(
    {
        "claim_scope",
        "evidence_scope",
        "producer_identity",
        "verifier_identity",
        "claim_mode",
        "requested_effect",
        "approval_reference",
        "nonclaims",
    }
)
COLLECTION_FIELDS = frozenset({"claim_scope", "evidence_scope", "nonclaims"})
SCALAR_FIELDS = SUBJECT_FIELDS - COLLECTION_FIELDS


def _exact_object(value: Any, fields: frozenset[str], label: str) -> dict[str, Any]:
    if type(value) is not dict or any((type(key) is not str for key in value)):
        raise ValueError(f"{label} must be an exact string-keyed object")
    wire = cast(dict[str, Any], value)
    missing = fields - set(wire)
    unknown = set(wire) - fields
    if missing:
        raise ValueError(f"{label} missing fields: {', '.join(sorted(missing))}")
    if unknown:
        raise ValueError(f"{label} unknown fields: {', '.join(sorted(unknown))}")
    return wire


def _text(value: Any, label: str, *, allow_empty: bool = False) -> str:
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact string")
    if len(value.encode("utf-8")) > MAX_ANTI_SKILL_TEXT_BYTES:
        raise ValueError(f"{label} exceeds the text limit")
    if not allow_empty and (not value or value.strip() != value):
        raise ValueError(f"{label} must be a normalized nonempty string")
    if allow_empty and value and (value.strip() != value):
        raise ValueError(f"{label} must be normalized")
    return value


def _identifier(value: Any, label: str) -> str:
    result = _text(value, label)
    if IDENTIFIER_PATTERN.fullmatch(result) is None:
        raise ValueError(f"{label} must be a canonical identifier")
    return result


def _digest(value: Any, label: str) -> str:
    if type(value) is not str or DIGEST_PATTERN.fullmatch(value) is None:
        raise ValueError(f"{label} must be a lowercase sha256 digest")
    return value


def _exact_bool(value: Any, label: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact boolean")
    return value


def _string_tuple(
    value: Any,
    label: str,
    *,
    identifiers: bool = False,
    digests: bool = False,
    allow_empty: bool = False,
) -> tuple[str, ...]:
    if type(value) is not tuple:
        raise TypeError(f"{label} must be an exact tuple")
    if len(value) > MAX_ANTI_SKILL_ITEMS:
        raise ValueError(f"{label} exceeds the item limit")
    parsed: list[str] = []
    for index, item in enumerate(value):
        item_label = f"{label}[{index}]"
        if identifiers:
            parsed.append(_identifier(item, item_label))
        elif digests:
            parsed.append(_digest(item, item_label))
        else:
            parsed.append(_text(item, item_label, allow_empty=allow_empty))
    if len(parsed) != len(set(parsed)):
        raise ValueError(f"{label} must not contain duplicates")
    return tuple(parsed)


def _wire_tuple(
    value: Any,
    label: str,
    *,
    identifiers: bool = False,
    digests: bool = False,
    allow_empty: bool = False,
) -> tuple[str, ...]:
    if type(value) is not list:
        raise ValueError(f"{label} must be an exact JSON array")
    return _string_tuple(
        tuple(value), label, identifiers=identifiers, digests=digests, allow_empty=allow_empty
    )


def canonical_json_bytes(value: Mapping[str, Any]) -> bytes:
    if type(value) is not dict:
        raise TypeError("canonical JSON input must be an exact dictionary")
    return json.dumps(
        value, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")


def _semantic_id(schema: str, payload: Mapping[str, Any]) -> str:
    return cast(str, canonical_id(schema, dict(payload)))


_EXPORTS = [
    "ACTIVATION_PROFILE_SCHEMA_V1",
    "AntiSkillActivationProfileV1",
    "AntiSkillCaseResultV1",
    "AntiSkillEvaluationReceiptV2",
    "AntiSkillFixtureBankV1",
    "AntiSkillFixtureCaseV1",
    "AntiSkillHitV1",
    "AntiSkillSpecV2",
    "AntiSkillSubjectV1",
    "HumanAntiSkillAdmissionDecisionV1",
    "PredicateAtomV1",
    "PredicateExpressionV1",
    "SUBJECT_SCHEMA_V1",
    "VerifiedAntiSkillRegistryV1",
    "canonical_json_bytes",
]

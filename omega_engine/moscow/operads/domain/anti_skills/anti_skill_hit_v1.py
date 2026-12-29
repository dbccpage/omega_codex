from __future__ import annotations
import json
from dataclasses import dataclass
from typing import Any, Mapping, cast
from .canonical import canonical_id
from .constants import AUTHORITY_EFFECT_NONE, DIGEST_PATTERN, IDENTIFIER_PATTERN
from .anti_skill_v2_support import (
    ACTIVATION_PROFILE_SCHEMA_V1,
    CASE_RESULT_SCHEMA_V1,
    CLAIM_MODES,
    COLLECTION_FIELDS,
    EVALUATION_RECEIPT_SCHEMA_V2,
    FIXTURE_BANK_SCHEMA_V1,
    FIXTURE_CASE_SCHEMA_V1,
    HIT_DISPOSITIONS,
    HIT_SCHEMA_V1,
    HUMAN_DECISION_SCHEMA_V1,
    MAX_ANTI_SKILL_ITEMS,
    MAX_ANTI_SKILL_TEXT_BYTES,
    MAX_PREDICATE_ATOMS,
    PREDICATE_ATOM_SCHEMA_V1,
    PREDICATE_EXPRESSION_SCHEMA_V1,
    PREDICATE_MODES,
    PREDICATE_OPERATORS,
    REQUESTED_EFFECTS,
    SCALAR_FIELDS,
    SPEC_SCHEMA_V2,
    SUBJECT_FIELDS,
    SUBJECT_SCHEMA_V1,
    VERIFIED_REGISTRY_SCHEMA_V1,
    _digest,
    _exact_bool,
    _exact_object,
    _identifier,
    _semantic_id,
    _string_tuple,
    _text,
    _wire_tuple,
    canonical_json_bytes,
)


@dataclass(frozen=True, slots=True)
class AntiSkillHitV1:
    spec_id: str
    failure_code: str
    disposition: str
    subject_id: str
    protected_fields: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = HIT_SCHEMA_V1
    hit_id: str = ""

    def __post_init__(self) -> None:
        _identifier(self.spec_id, "spec_id")
        _identifier(self.failure_code, "failure_code")
        if self.disposition not in HIT_DISPOSITIONS:
            raise ValueError("hit disposition is not closed")
        _digest(self.subject_id, "subject_id")
        object.__setattr__(
            self,
            "protected_fields",
            _string_tuple(self.protected_fields, "protected_fields", identifiers=True),
        )
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("anti-skill hit authority_effect must be None")
        if self.schema_version != HIT_SCHEMA_V1:
            raise ValueError("unsupported anti-skill hit schema")
        expected = _semantic_id(HIT_SCHEMA_V1, self._payload())
        if self.hit_id and self.hit_id != expected:
            raise ValueError("hit_id does not match canonical content")
        object.__setattr__(self, "hit_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "failure_code": self.failure_code,
            "disposition": self.disposition,
            "subject_id": self.subject_id,
            "protected_fields": list(self.protected_fields),
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "hit_id": self.hit_id}

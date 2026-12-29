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
from .anti_skill_fixture_case_v1 import AntiSkillFixtureCaseV1


@dataclass(frozen=True, slots=True)
class AntiSkillFixtureBankV1:
    cases: tuple[AntiSkillFixtureCaseV1, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = FIXTURE_BANK_SCHEMA_V1
    bank_id: str = ""

    def __post_init__(self) -> None:
        from .anti_skill_fixture_case_v1 import AntiSkillFixtureCaseV1

        if type(self.cases) is not tuple or not self.cases:
            raise TypeError("fixture bank cases must be a nonempty exact tuple")
        if len(self.cases) > MAX_ANTI_SKILL_ITEMS:
            raise ValueError("fixture bank exceeds the case limit")
        if any((type(case) is not AntiSkillFixtureCaseV1 for case in self.cases)):
            raise TypeError("fixture bank contains a non-exact case")
        if tuple(sorted(self.cases, key=lambda item: item.case_id)) != self.cases:
            raise ValueError("fixture cases must be sorted by case_id")
        case_ids = tuple((case.case_id for case in self.cases))
        subject_ids = tuple((case.subject.subject_id for case in self.cases))
        if len(case_ids) != len(set(case_ids)):
            raise ValueError("fixture case ids must be unique")
        if len(subject_ids) != len(set(subject_ids)):
            raise ValueError("copied fixture subjects are forbidden")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("fixture bank authority_effect must be None")
        if self.schema_version != FIXTURE_BANK_SCHEMA_V1:
            raise ValueError("unsupported fixture bank schema")
        expected = _semantic_id(FIXTURE_BANK_SCHEMA_V1, self._payload())
        if self.bank_id and self.bank_id != expected:
            raise ValueError("bank_id does not match canonical content")
        object.__setattr__(self, "bank_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "cases": [case.to_dict() for case in self.cases],
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "bank_id": self.bank_id}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillFixtureBankV1":
        from .anti_skill_fixture_case_v1 import AntiSkillFixtureCaseV1

        wire = _exact_object(
            value,
            frozenset({"cases", "authority_effect", "schema_version", "bank_id"}),
            "anti-skill fixture bank",
        )
        if type(wire["cases"]) is not list:
            raise ValueError("fixture cases must be an exact JSON array")
        return cls(
            cases=tuple((AntiSkillFixtureCaseV1.from_dict(case) for case in wire["cases"])),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            bank_id=_digest(wire["bank_id"], "bank_id"),
        )

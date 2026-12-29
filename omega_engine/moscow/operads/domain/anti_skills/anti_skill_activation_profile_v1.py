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
class AntiSkillActivationProfileV1:
    profile_id: str
    registry_id: str
    active_spec_ids: tuple[str, ...]
    subject_scopes: tuple[str, ...]
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = ACTIVATION_PROFILE_SCHEMA_V1
    profile_digest: str = ""

    def __post_init__(self) -> None:
        _identifier(self.profile_id, "profile_id")
        _digest(self.registry_id, "registry_id")
        object.__setattr__(
            self,
            "active_spec_ids",
            _string_tuple(self.active_spec_ids, "active_spec_ids", identifiers=True),
        )
        object.__setattr__(
            self,
            "subject_scopes",
            _string_tuple(self.subject_scopes, "subject_scopes", identifiers=True),
        )
        if not self.active_spec_ids or not self.subject_scopes:
            raise ValueError("activation profile requires specs and subject scopes")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("activation profile authority_effect must be None")
        if self.schema_version != ACTIVATION_PROFILE_SCHEMA_V1:
            raise ValueError("unsupported activation profile schema")
        expected = _semantic_id(ACTIVATION_PROFILE_SCHEMA_V1, self._payload())
        if self.profile_digest and self.profile_digest != expected:
            raise ValueError("profile_digest does not match canonical content")
        object.__setattr__(self, "profile_digest", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "profile_id": self.profile_id,
            "registry_id": self.registry_id,
            "active_spec_ids": list(self.active_spec_ids),
            "subject_scopes": list(self.subject_scopes),
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "profile_digest": self.profile_digest}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillActivationProfileV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "profile_id",
                    "registry_id",
                    "active_spec_ids",
                    "subject_scopes",
                    "authority_effect",
                    "schema_version",
                    "profile_digest",
                }
            ),
            "anti-skill activation profile",
        )
        return cls(
            profile_id=_identifier(wire["profile_id"], "profile_id"),
            registry_id=_digest(wire["registry_id"], "registry_id"),
            active_spec_ids=_wire_tuple(
                wire["active_spec_ids"], "active_spec_ids", identifiers=True
            ),
            subject_scopes=_wire_tuple(wire["subject_scopes"], "subject_scopes", identifiers=True),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            profile_digest=_digest(wire["profile_digest"], "profile_digest"),
        )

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
class PredicateAtomV1:
    operator: str
    fields: tuple[str, ...]
    values: tuple[str, ...] = ()
    schema_version: str = PREDICATE_ATOM_SCHEMA_V1

    def __post_init__(self) -> None:
        if self.operator not in PREDICATE_OPERATORS:
            raise ValueError("predicate operator is not closed")
        object.__setattr__(self, "fields", _string_tuple(self.fields, "fields", identifiers=True))
        object.__setattr__(self, "values", _string_tuple(self.values, "values"))
        if not self.fields or any((field not in SUBJECT_FIELDS for field in self.fields)):
            raise ValueError("predicate references an unknown subject field")
        if self.operator == "EQUAL_FIELDS":
            if len(self.fields) != 2 or self.values:
                raise ValueError("EQUAL_FIELDS requires exactly two fields and no values")
            both_collection = all((field in COLLECTION_FIELDS for field in self.fields))
            both_scalar = all((field in SCALAR_FIELDS for field in self.fields))
            if not (both_collection or both_scalar):
                raise ValueError("EQUAL_FIELDS requires fields of the same kind")
        elif self.operator == "NOT_SUBSET_FIELDS":
            if len(self.fields) != 2 or self.values:
                raise ValueError(
                    "NOT_SUBSET_FIELDS requires exactly two collection fields and no values"
                )
            if any((field not in COLLECTION_FIELDS for field in self.fields)):
                raise ValueError("NOT_SUBSET_FIELDS requires collection fields")
        elif self.operator == "VALUE_IN":
            if len(self.fields) != 1 or self.fields[0] not in SCALAR_FIELDS or (not self.values):
                raise ValueError("VALUE_IN requires one scalar field and at least one value")
        elif self.operator == "IS_EMPTY":
            if len(self.fields) != 1 or self.values:
                raise ValueError("IS_EMPTY requires one field and no values")
        if self.schema_version != PREDICATE_ATOM_SCHEMA_V1:
            raise ValueError("unsupported predicate atom schema")

    def to_dict(self) -> dict[str, Any]:
        return {
            "operator": self.operator,
            "fields": list(self.fields),
            "values": list(self.values),
            "schema_version": self.schema_version,
        }

    @classmethod
    def from_dict(cls, value: Any) -> "PredicateAtomV1":
        wire = _exact_object(
            value, frozenset({"operator", "fields", "values", "schema_version"}), "predicate atom"
        )
        return cls(
            operator=_text(wire["operator"], "operator"),
            fields=_wire_tuple(wire["fields"], "fields", identifiers=True),
            values=_wire_tuple(wire["values"], "values"),
            schema_version=_text(wire["schema_version"], "schema_version"),
        )

    def matches(self, subject: AntiSkillSubjectV1) -> bool:
        from .anti_skill_subject_v1 import AntiSkillSubjectV1

        if type(subject) is not AntiSkillSubjectV1:
            raise TypeError("predicate subject must be exact AntiSkillSubjectV1")
        left = getattr(subject, self.fields[0])
        if self.operator == "EQUAL_FIELDS":
            return left == getattr(subject, self.fields[1])
        if self.operator == "NOT_SUBSET_FIELDS":
            return not set(left).issubset(set(getattr(subject, self.fields[1])))
        if self.operator == "VALUE_IN":
            return left in self.values
        if self.operator == "IS_EMPTY":
            return not left
        raise AssertionError("unreachable predicate operator")


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .anti_skill_subject_v1 import AntiSkillSubjectV1

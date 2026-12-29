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
from .predicate_atom_v1 import PredicateAtomV1


@dataclass(frozen=True, slots=True)
class PredicateExpressionV1:
    mode: str
    atoms: tuple[PredicateAtomV1, ...]
    schema_version: str = PREDICATE_EXPRESSION_SCHEMA_V1

    def __post_init__(self) -> None:
        from .predicate_atom_v1 import PredicateAtomV1

        if self.mode not in PREDICATE_MODES:
            raise ValueError("predicate mode is not closed")
        if type(self.atoms) is not tuple or not self.atoms:
            raise TypeError("predicate atoms must be a nonempty exact tuple")
        if len(self.atoms) > MAX_PREDICATE_ATOMS:
            raise ValueError("predicate expression exceeds the atom limit")
        if any((type(atom) is not PredicateAtomV1 for atom in self.atoms)):
            raise TypeError("predicate expression contains a non-exact atom")
        if self.schema_version != PREDICATE_EXPRESSION_SCHEMA_V1:
            raise ValueError("unsupported predicate expression schema")

    def to_dict(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "atoms": [atom.to_dict() for atom in self.atoms],
            "schema_version": self.schema_version,
        }

    @classmethod
    def from_dict(cls, value: Any) -> "PredicateExpressionV1":
        from .predicate_atom_v1 import PredicateAtomV1

        wire = _exact_object(
            value, frozenset({"mode", "atoms", "schema_version"}), "predicate expression"
        )
        if type(wire["atoms"]) is not list:
            raise ValueError("predicate atoms must be an exact JSON array")
        return cls(
            mode=_text(wire["mode"], "mode"),
            atoms=tuple((PredicateAtomV1.from_dict(atom) for atom in wire["atoms"])),
            schema_version=_text(wire["schema_version"], "schema_version"),
        )

    def matches(self, subject: AntiSkillSubjectV1) -> bool:
        results = tuple((atom.matches(subject) for atom in self.atoms))
        return all(results) if self.mode == "ALL" else any(results)


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .anti_skill_subject_v1 import AntiSkillSubjectV1

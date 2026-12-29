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
from .predicate_expression_v1 import PredicateExpressionV1


@dataclass(frozen=True, slots=True)
class AntiSkillSpecV2:
    spec_id: str = ""
    version: int = 1
    failure_code: str = "UNSPECIFIED_FAILURE"
    predicate: PredicateExpressionV1 | None = None
    disposition: str = "FINDING"
    protected_fields: tuple[str, ...] = ("claim_scope",)
    evidence_refs: tuple[str, ...] = ("ref_1",)
    counterexamples: tuple[str, ...] = ("ex_1",)
    implementation_digest: str = (
        "sha256:0000000000000000000000000000000000000000000000000000000000000000"
    )
    subject_schema: str = SUBJECT_SCHEMA_V1
    status: str = "PROPOSED"
    runtime_enforcement: bool = False
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = SPEC_SCHEMA_V2
    spec_digest: str = ""
    skill_id: str = ""

    def __post_init__(self) -> None:
        from .predicate_atom_v1 import PredicateAtomV1
        from .predicate_expression_v1 import PredicateExpressionV1

        if self.status != "PROPOSED":
            raise ValueError("PROPOSED_STATUS_REQUIRED: anti-skill spec status must be PROPOSED")
        if type(self.runtime_enforcement) is not bool or self.runtime_enforcement:
            raise ValueError(
                "RUNTIME_ENFORCEMENT_MUST_BE_FALSE: proposed anti-skill runtime_enforcement must be false"
            )
        if self.skill_id and (not self.spec_id):
            object.__setattr__(self, "spec_id", self.skill_id)
        if not self.skill_id and self.spec_id:
            object.__setattr__(self, "skill_id", self.spec_id)
        if self.predicate is None:
            object.__setattr__(
                self,
                "predicate",
                PredicateExpressionV1(
                    mode="ALL",
                    atoms=(
                        PredicateAtomV1(
                            operator="VALUE_IN", fields=("claim_mode",), values=("SELF_CERTIFIED",)
                        ),
                    ),
                ),
            )
        _identifier(self.spec_id, "spec_id")
        if type(self.version) is not int or self.version < 1:
            raise ValueError("version must be an exact positive integer")
        _identifier(self.failure_code, "failure_code")
        if type(self.predicate) is not PredicateExpressionV1:
            raise TypeError("predicate must be exact PredicateExpressionV1")
        if self.disposition not in HIT_DISPOSITIONS:
            raise ValueError("disposition is not closed")
        object.__setattr__(
            self,
            "protected_fields",
            _string_tuple(self.protected_fields, "protected_fields", identifiers=True),
        )
        if not self.protected_fields or any(
            (field not in SUBJECT_FIELDS for field in self.protected_fields)
        ):
            raise ValueError("protected_fields must name subject fields")
        object.__setattr__(
            self, "evidence_refs", _string_tuple(self.evidence_refs, "evidence_refs")
        )
        object.__setattr__(
            self, "counterexamples", _string_tuple(self.counterexamples, "counterexamples")
        )
        if not self.evidence_refs or not self.counterexamples:
            raise ValueError("spec requires evidence and counterexamples")
        _digest(self.implementation_digest, "implementation_digest")
        if self.subject_schema != SUBJECT_SCHEMA_V1:
            raise ValueError("spec subject schema is not supported")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("anti-skill spec authority_effect must be None")
        if self.schema_version != SPEC_SCHEMA_V2:
            raise ValueError("unsupported anti-skill spec schema")
        expected = _semantic_id(SPEC_SCHEMA_V2, self._payload())
        if self.spec_digest and self.spec_digest != expected:
            raise ValueError("spec_digest does not match canonical content")
        object.__setattr__(self, "spec_digest", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "version": self.version,
            "failure_code": self.failure_code,
            "predicate": self.predicate.to_dict(),
            "disposition": self.disposition,
            "protected_fields": list(self.protected_fields),
            "evidence_refs": list(self.evidence_refs),
            "counterexamples": list(self.counterexamples),
            "implementation_digest": self.implementation_digest,
            "subject_schema": self.subject_schema,
            "status": self.status,
            "runtime_enforcement": self.runtime_enforcement,
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "spec_digest": self.spec_digest}

    @classmethod
    def from_dict(cls, value: Any) -> "AntiSkillSpecV2":
        from .predicate_expression_v1 import PredicateExpressionV1

        wire = _exact_object(
            value,
            frozenset(
                {
                    "spec_id",
                    "version",
                    "failure_code",
                    "predicate",
                    "disposition",
                    "protected_fields",
                    "evidence_refs",
                    "counterexamples",
                    "implementation_digest",
                    "subject_schema",
                    "status",
                    "runtime_enforcement",
                    "authority_effect",
                    "schema_version",
                    "spec_digest",
                }
            ),
            "anti-skill spec v2",
        )
        if type(wire["version"]) is not int:
            raise ValueError("version must be an exact integer")
        return cls(
            spec_id=_identifier(wire["spec_id"], "spec_id"),
            version=wire["version"],
            failure_code=_identifier(wire["failure_code"], "failure_code"),
            predicate=PredicateExpressionV1.from_dict(wire["predicate"]),
            disposition=_text(wire["disposition"], "disposition"),
            protected_fields=_wire_tuple(
                wire["protected_fields"], "protected_fields", identifiers=True
            ),
            evidence_refs=_wire_tuple(wire["evidence_refs"], "evidence_refs"),
            counterexamples=_wire_tuple(wire["counterexamples"], "counterexamples"),
            implementation_digest=_digest(wire["implementation_digest"], "implementation_digest"),
            subject_schema=_text(wire["subject_schema"], "subject_schema"),
            status=_text(wire["status"], "status"),
            runtime_enforcement=_exact_bool(wire["runtime_enforcement"], "runtime_enforcement"),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            spec_digest=_digest(wire["spec_digest"], "spec_digest"),
        )

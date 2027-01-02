"""Entity and aggregate root definitions for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping

from omega_engine_pfp.domain.errors import (
    REFUSAL_ARRAY_NOT_SORTED,
    REFUSAL_AUTHORITY_NON_NONE,
    REFUSAL_BODY_DIGEST_MISMATCH,
    REFUSAL_EXACT_WITHOUT_DUAL_WITNESS,
    REFUSAL_ID_MISMATCH,
    REFUSAL_OPEN_WITH_DUAL_WITNESS,
)
from omega_engine_pfp.domain.shared_kernel import Kind, Summary
from omega_engine_pfp.domain.shared_kernel.canonical import domain_digest
from omega_engine_pfp.domain.validation import (
    MAX_BODY_BYTES,
    MAX_CONSTRUCTORS,
    MAX_DEMANDS,
    MAX_KILL_CONDITIONS,
    MAX_OBSTRUCTIONS,
    _fail,
    _require_bool,
    _require_digest,
    _require_exact_dict,
    _require_fields,
    _require_int,
    _require_stable_id,
    _require_string,
    raw_content_sha256,
)
from omega_engine_pfp.domain.value_objects.wire_keys import (
    ELIMINATION_RECEIPT_WIRE_FIELDS,
    PROMPT_ARTIFACT_WIRE_FIELDS,
    REGIME_KINDS,
    RESIDUAL_COLOURS,
    EliminationReceiptWireKey,
    PromptArtifactWireKey,
)

from .constants import (
    ELIMINATION_RECEIPT_DOMAIN,
    ELIMINATION_RECEIPT_FAMILY,
    ELIMINATION_RECEIPT_SCHEMA,
    PAYLOAD_DOMAIN,
    PROMPT_ARTIFACT_FAMILY,
    PROMPT_ARTIFACT_SCHEMA,
)
from .value_objects import (
    DemandItemV1,
    ObjectiveTypedV1,
    ObstructionHintV1,
)


@dataclass(frozen=True, slots=True)
class PromptArtifactV1:
    """Content-addressed, schema-locked prompt artifact for L1 swarm communication.

    Layer A identity: domain_digest over identity_fields() (excludes prompt_artifact_id).
    Layer B content: prompt_body_sha256/byte_count over exact UTF-8 bytes shown to model.
    """

    regime_id: str
    regime_kind: str
    admitted_constructors: tuple[str, ...]
    open_obstructions: tuple[ObstructionHintV1, ...]
    demand_set: tuple[DemandItemV1, ...]
    kill_conditions: tuple[str, ...]
    required_reply_fields: tuple[str, ...]
    objective_typed: ObjectiveTypedV1
    residual_colour: str
    dual_witness_required: bool
    dual_witness_ref: str | None
    prompt_body_sha256: str
    prompt_body_byte_count: int
    parent_packet_id: str | None = None
    conversation_root_id: str | None = None
    schema_version: str = field(default=PROMPT_ARTIFACT_SCHEMA)
    family: str = field(default=PROMPT_ARTIFACT_FAMILY)
    authority_effect: str = field(default="None")
    explicit_artifact_id: str | None = None

    def __post_init__(self) -> None:
        _require_digest(self.regime_id, "regime_id")
        if self.regime_kind not in REGIME_KINDS:
            _fail("regime_kind is unsupported")
        if self.residual_colour not in RESIDUAL_COLOURS:
            _fail("residual_colour is unsupported")
        if self.authority_effect != "None":
            _fail(f"{REFUSAL_AUTHORITY_NON_NONE}: prompt artifacts must carry AuthorityEffect None")
        if self.schema_version != PROMPT_ARTIFACT_SCHEMA:
            _fail("prompt artifact schema version is unsupported")
        if self.family != PROMPT_ARTIFACT_FAMILY:
            _fail("prompt artifact family is unsupported")
        _require_bool(self.dual_witness_required, "dual_witness_required")

        # Residual honesty
        if self.residual_colour == "Exact":
            if self.dual_witness_required is not True:
                _fail(REFUSAL_EXACT_WITHOUT_DUAL_WITNESS)
            if self.dual_witness_ref is None:
                _fail(REFUSAL_EXACT_WITHOUT_DUAL_WITNESS)
            _require_digest(self.dual_witness_ref, "dual_witness_ref")
        else:
            if self.dual_witness_ref is not None:
                _fail(REFUSAL_OPEN_WITH_DUAL_WITNESS)

        if self.admitted_constructors != tuple(sorted(set(self.admitted_constructors))):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        if len(self.admitted_constructors) > MAX_CONSTRUCTORS:
            _fail("admitted_constructors exceeds resource limit")
        for idx, ctor in enumerate(self.admitted_constructors):
            _require_stable_id(ctor, f"admitted_constructors[{idx}]")

        if not self.kill_conditions or self.kill_conditions != tuple(sorted(set(self.kill_conditions))):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        if len(self.kill_conditions) > MAX_KILL_CONDITIONS:
            _fail("kill_conditions exceeds resource limit")
        for idx, kc in enumerate(self.kill_conditions):
            _require_stable_id(kc, f"kill_conditions[{idx}]")

        for idx, reply_field in enumerate(self.required_reply_fields):
            _require_string(reply_field, f"required_reply_fields[{idx}]", nonempty=True)
        if not self.required_reply_fields or self.required_reply_fields != tuple(sorted(set(self.required_reply_fields))):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        if len(self.required_reply_fields) > 32:
            _fail("required_reply_fields exceeds resource limit")

        obs_ids = tuple(str(o.obstruction_id) for o in self.open_obstructions)
        if obs_ids != tuple(sorted(obs_ids)) or len(obs_ids) != len(set(obs_ids)):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        if len(self.open_obstructions) > MAX_OBSTRUCTIONS:
            _fail("open_obstructions exceeds resource limit")

        dem_ids = tuple(str(d.demand_id) for d in self.demand_set)
        if dem_ids != tuple(sorted(dem_ids)) or len(dem_ids) != len(set(dem_ids)):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        if len(self.demand_set) > MAX_DEMANDS:
            _fail("demand_set exceeds resource limit")

        if not isinstance(self.objective_typed, ObjectiveTypedV1):
            if hasattr(self.objective_typed, "kind") and hasattr(self.objective_typed, "summary"):
                object.__setattr__(
                    self,
                    "objective_typed",
                    ObjectiveTypedV1(
                        kind=Kind.from_str(str(self.objective_typed.kind)),
                        summary=Summary.from_str(str(self.objective_typed.summary)),
                        target_obstruction_ids=tuple(getattr(self.objective_typed, "target_obstruction_ids", ())),
                        target_demand_ids=tuple(getattr(self.objective_typed, "target_demand_ids", ())),
                    ),
                )
            else:
                _fail("objective_typed must be an ObjectiveTypedV1 instance")

        _require_digest(self.prompt_body_sha256, "prompt_body_sha256")
        _require_int(self.prompt_body_byte_count, "prompt_body_byte_count", min_value=0, max_value=MAX_BODY_BYTES)

        if self.parent_packet_id is not None:
            _require_digest(self.parent_packet_id, "parent_packet_id")
        if self.conversation_root_id is not None:
            _require_digest(self.conversation_root_id, "conversation_root_id")

    def identity_fields(self) -> dict[str, Any]:
        """Layer A preimage — excludes prompt_artifact_id."""
        return {
            "schema_version": self.schema_version,
            "family": self.family,
            "regime_id": self.regime_id,
            "regime_kind": self.regime_kind,
            "admitted_constructors": list(self.admitted_constructors),
            "open_obstructions": [o.to_dict() for o in self.open_obstructions],
            "demand_set": [d.to_dict() for d in self.demand_set],
            "kill_conditions": list(self.kill_conditions),
            "required_reply_fields": list(self.required_reply_fields),
            "objective_typed": self.objective_typed.to_dict(),
            "residual_colour": self.residual_colour,
            "dual_witness_required": self.dual_witness_required,
            "dual_witness_ref": self.dual_witness_ref,
            "prompt_body_sha256": self.prompt_body_sha256,
            "prompt_body_byte_count": self.prompt_body_byte_count,
            "parent_packet_id": self.parent_packet_id,
            "conversation_root_id": self.conversation_root_id,
            "authority_effect": self.authority_effect,
        }

    @property
    def prompt_artifact_id(self) -> str:
        if self.explicit_artifact_id is not None:
            return self.explicit_artifact_id
        return domain_digest(PAYLOAD_DOMAIN, self.identity_fields())

    def to_dict(self) -> dict[str, Any]:
        wire = self.identity_fields()
        wire["prompt_artifact_id"] = self.prompt_artifact_id
        return wire

    def verify_prompt_body(self, body: bytes) -> None:
        """Verify body bytes match prompt_body_sha256 and prompt_body_byte_count."""
        digest, count = raw_content_sha256(body)
        if digest != self.prompt_body_sha256 or count != self.prompt_body_byte_count:
            _fail(REFUSAL_BODY_DIGEST_MISMATCH)

    @classmethod
    def from_dict(cls, wire: Mapping[str, Any]) -> PromptArtifactV1:
        wire = _require_exact_dict(wire, "prompt artifact")
        _require_fields(wire, PROMPT_ARTIFACT_WIRE_FIELDS, "prompt artifact")
        expected_id = _require_digest(wire["prompt_artifact_id"], "prompt_artifact_id")

        constructors_raw = wire["admitted_constructors"]
        if type(constructors_raw) is not list:
            _fail("admitted_constructors must be an array")
        constructors_tuple = tuple(
            _require_stable_id(item, f"admitted_constructors[{i}]")
            for i, item in enumerate(constructors_raw)
        )
        if tuple(sorted(set(constructors_tuple))) != constructors_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: admitted_constructors must be sorted and unique on wire"
            )

        obstructions_raw = wire["open_obstructions"]
        if type(obstructions_raw) is not list:
            _fail("open_obstructions must be an array")
        open_obstructions = tuple(
            ObstructionHintV1.from_dict(item) for item in obstructions_raw
        )
        obs_ids = [str(obs.obstruction_id) for obs in open_obstructions]
        if tuple(sorted(obs_ids)) != tuple(obs_ids) or len(obs_ids) != len(set(obs_ids)):
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: open_obstructions must be sorted by obstruction_id on wire"
            )

        demands_raw = wire["demand_set"]
        if type(demands_raw) is not list:
            _fail("demand_set must be an array")
        demand_set = tuple(DemandItemV1.from_dict(item) for item in demands_raw)
        dem_ids = [str(dem.demand_id) for dem in demand_set]
        if tuple(sorted(dem_ids)) != tuple(dem_ids) or len(dem_ids) != len(set(dem_ids)):
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: demand_set must be sorted by demand_id on wire"
            )

        kills_raw = wire["kill_conditions"]
        if type(kills_raw) is not list:
            _fail("kill_conditions must be an array")
        kills_tuple = tuple(
            _require_stable_id(item, f"kill_conditions[{i}]")
            for i, item in enumerate(kills_raw)
        )
        if tuple(sorted(set(kills_tuple))) != kills_tuple or not kills_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: kill_conditions must be sorted and unique on wire"
            )

        reply_raw = wire["required_reply_fields"]
        if type(reply_raw) is not list:
            _fail("required_reply_fields must be an array")
        reply_tuple = tuple(
            _require_string(item, f"required_reply_fields[{i}]", nonempty=True)
            for i, item in enumerate(reply_raw)
        )
        if tuple(sorted(set(reply_tuple))) != reply_tuple or not reply_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: required_reply_fields must be sorted and unique on wire"
            )

        objective_typed = ObjectiveTypedV1.from_dict(wire["objective_typed"])

        artifact = cls(
            regime_id=_require_digest(wire["regime_id"], "regime_id"),
            regime_kind=_require_string(wire["regime_kind"], "regime_kind", nonempty=True),
            admitted_constructors=constructors_tuple,
            open_obstructions=open_obstructions,
            demand_set=demand_set,
            kill_conditions=kills_tuple,
            required_reply_fields=reply_tuple,
            objective_typed=objective_typed,
            residual_colour=_require_string(
                wire["residual_colour"], "residual_colour", nonempty=True
            ),
            dual_witness_required=_require_bool(
                wire["dual_witness_required"], "dual_witness_required"
            ),
            dual_witness_ref=(
                None
                if wire["dual_witness_ref"] is None
                else _require_digest(wire["dual_witness_ref"], "dual_witness_ref")
            ),
            prompt_body_sha256=_require_digest(
                wire["prompt_body_sha256"], "prompt_body_sha256"
            ),
            prompt_body_byte_count=_require_int(
                wire["prompt_body_byte_count"], "prompt_body_byte_count", min_value=0
            ),
            parent_packet_id=(
                None
                if wire["parent_packet_id"] is None
                else _require_digest(wire["parent_packet_id"], "parent_packet_id")
            ),
            conversation_root_id=(
                None
                if wire["conversation_root_id"] is None
                else _require_digest(wire["conversation_root_id"], "conversation_root_id")
            ),
            schema_version=_require_string(
                wire["schema_version"], "schema_version", nonempty=True
            ),
            family=_require_string(wire["family"], "family", nonempty=True),
            authority_effect=_require_string(
                wire["authority_effect"], "authority_effect", nonempty=True
            ),
        )

        if artifact.prompt_artifact_id != expected_id:
            _fail(
                f"{REFUSAL_ID_MISMATCH}: wire prompt_artifact_id {expected_id!r} does not match computed {artifact.prompt_artifact_id!r}"
            )
        return artifact


@dataclass(frozen=True, slots=True)
class EliminationReceiptV1:
    """Host-issued residual elimination receipt for accepted turn steps.

    Records which obstructions were eliminated, prior -> new residual colours,
    content-addressed evidence root, and optional dual witness reference.
    AuthorityEffect is const None.
    """

    packet_id: str
    eliminated_obstruction_ids: tuple[str, ...]
    prior_residual_colour: str
    new_residual_colour: str
    evidence_root: str
    dual_witness_ref: str | None = None
    schema_version: str = field(default=ELIMINATION_RECEIPT_SCHEMA)
    family: str = field(default=ELIMINATION_RECEIPT_FAMILY)
    authority_effect: str = field(default="None")
    explicit_artifact_id: str | None = None

    def __post_init__(self) -> None:
        _require_digest(self.packet_id, "packet_id")
        _require_digest(self.evidence_root, "evidence_root")
        if self.prior_residual_colour not in RESIDUAL_COLOURS:
            _fail("prior_residual_colour is unsupported")
        if self.new_residual_colour not in RESIDUAL_COLOURS:
            _fail("new_residual_colour is unsupported")
        if self.authority_effect != "None":
            _fail(f"{REFUSAL_AUTHORITY_NON_NONE}: elimination receipts must carry AuthorityEffect None")
        if self.schema_version != ELIMINATION_RECEIPT_SCHEMA:
            _fail("elimination receipt schema version is unsupported")
        if self.family != ELIMINATION_RECEIPT_FAMILY:
            _fail("elimination receipt family is unsupported")

        if self.eliminated_obstruction_ids != tuple(sorted(set(self.eliminated_obstruction_ids))):
            _fail(REFUSAL_ARRAY_NOT_SORTED)
        for idx, obs_id in enumerate(self.eliminated_obstruction_ids):
            _require_stable_id(obs_id, f"eliminated_obstruction_ids[{idx}]")

        # Residual honesty law
        if self.new_residual_colour == "Exact":
            if self.dual_witness_ref is None:
                _fail(REFUSAL_EXACT_WITHOUT_DUAL_WITNESS)
            _require_digest(self.dual_witness_ref, "dual_witness_ref")
        else:
            if self.dual_witness_ref is not None:
                _fail(REFUSAL_OPEN_WITH_DUAL_WITNESS)

    def identity_fields(self) -> dict[str, Any]:
        """Layer A preimage — excludes elimination_receipt_id."""
        return {
            "schema_version": self.schema_version,
            "family": self.family,
            "packet_id": self.packet_id,
            "eliminated_obstruction_ids": list(self.eliminated_obstruction_ids),
            "prior_residual_colour": self.prior_residual_colour,
            "new_residual_colour": self.new_residual_colour,
            "evidence_root": self.evidence_root,
            "dual_witness_ref": self.dual_witness_ref,
            "authority_effect": self.authority_effect,
        }

    @property
    def elimination_receipt_id(self) -> str:
        return domain_digest(ELIMINATION_RECEIPT_DOMAIN, self.identity_fields())

    def to_dict(self) -> dict[str, Any]:
        wire = self.identity_fields()
        wire["elimination_receipt_id"] = self.elimination_receipt_id
        return wire

    @classmethod
    def from_dict(cls, wire: Mapping[str, Any]) -> EliminationReceiptV1:
        wire = _require_exact_dict(wire, "elimination receipt")
        _require_fields(wire, ELIMINATION_RECEIPT_WIRE_FIELDS, "elimination receipt")
        expected_id = _require_digest(wire["elimination_receipt_id"], "elimination_receipt_id")

        elim_raw = wire["eliminated_obstruction_ids"]
        if type(elim_raw) is not list:
            _fail("eliminated_obstruction_ids must be an array")
        elim_tuple = tuple(
            _require_stable_id(item, f"eliminated_obstruction_ids[{i}]")
            for i, item in enumerate(elim_raw)
        )
        if tuple(sorted(set(elim_tuple))) != elim_tuple:
            _fail(
                f"{REFUSAL_ARRAY_NOT_SORTED}: eliminated_obstruction_ids must be sorted and unique on wire"
            )

        receipt = cls(
            packet_id=_require_digest(wire["packet_id"], "packet_id"),
            eliminated_obstruction_ids=elim_tuple,
            prior_residual_colour=_require_string(wire["prior_residual_colour"], "prior_residual_colour", nonempty=True),
            new_residual_colour=_require_string(wire["new_residual_colour"], "new_residual_colour", nonempty=True),
            evidence_root=_require_digest(wire["evidence_root"], "evidence_root"),
            dual_witness_ref=(
                None
                if wire["dual_witness_ref"] is None
                else _require_digest(wire["dual_witness_ref"], "dual_witness_ref")
            ),
            schema_version=_require_string(wire["schema_version"], "schema_version", nonempty=True),
            family=_require_string(wire["family"], "family", nonempty=True),
            authority_effect=_require_string(wire["authority_effect"], "authority_effect", nonempty=True),
        )
        if receipt.elimination_receipt_id != expected_id:
            _fail(
                f"{REFUSAL_ID_MISMATCH}: wire elimination_receipt_id {expected_id!r} != computed {receipt.elimination_receipt_id!r}"
            )
        return receipt


__all__ = [
    "ELIMINATION_RECEIPT_WIRE_FIELDS",
    "EliminationReceiptV1",
    "EliminationReceiptWireKey",
    "PROMPT_ARTIFACT_WIRE_FIELDS",
    "PromptArtifactV1",
    "PromptArtifactWireKey",
]

from __future__ import annotations

from dataclasses import dataclass, replace
import hashlib
import json
from .operad_realization_v1_support import (
    PLANAR,
    PROFILE,
    REINDEXED,
    _equal,
    _operation,
    _port,
    _request_model,
    canonical,
    canonical_id,
    realize_native_result,
    sha,
)


@dataclass(frozen=True)
class NativeModelBinding:
    """Immutable complete static model; executed prefixes remain in RunReceipt."""

    payload_json: str

    def __post_init__(self):
        from .model_binding_error import ModelBindingError

        value = json.loads(self.payload_json)
        if canonical(value) != self.payload_json or value.get("schema_version") != PROFILE:
            raise ModelBindingError("noncanonical native model binding")

    def to_json(self):
        self.__post_init__()
        return json.loads(self.payload_json)

    def digest(self):
        return hashlib.sha256(self.payload_json.encode("utf-8")).hexdigest()

    def with_input_digest(self, input_digest):
        from .model_binding_error import ModelBindingError

        if (
            type(input_digest) is not str
            or len(input_digest) != 64
            or any((c not in "0123456789abcdef" for c in input_digest))
        ):
            raise ModelBindingError("invalid input digest")
        value = self.to_json()
        value["input_digest"] = input_digest
        return replace(self, payload_json=canonical(value))

    def verify_invocation(self, snapshot):
        from .model_binding_error import ModelBindingError

        value = self.to_json()
        rows = value["occurrences"]
        if type(snapshot.ordinal) is not int or not 0 <= snapshot.ordinal < len(rows):
            raise ModelBindingError("invocation has no structural operation occurrence")
        row = rows[snapshot.ordinal]
        _equal(
            json.loads(snapshot.execution_json).get("native_model_occurrence"),
            self.occurrence_context(snapshot.ordinal),
            "execution coordinate",
        )
        for actual, expected, label in (
            (snapshot.op_id, row["op_id"], "occurrence operation"),
            (json.loads(snapshot.operation_json), row["operation"], "operation provenance"),
            (snapshot.native_term_id, value["native_term_id"], "term"),
            (snapshot.inventory_digest, value["inventory_digest"], "inventory"),
            (snapshot.wire_digest, value["wire_digest"], "wire"),
            (snapshot.input_order, value["input_order"], "input order"),
            (snapshot.root_inputs, value["root_inputs"], "root inputs"),
            (snapshot.root_output, value["root_output"], "root output"),
        ):
            _equal(actual, expected, label)
        if "input_digest" in value:
            _equal(snapshot.input_digest, value["input_digest"], "actual inputs")

    def occurrence_context(self, ordinal):
        row = self.to_json()["occurrences"][ordinal]
        return {
            "model_digest": self.digest(),
            "ordinal": ordinal,
            "path": row["path"],
            "operation_id": row["operation_id"],
            "arg_refs": row["arg_refs"],
            "output_ref": {"step": ordinal},
        }

    def verify_receipt(self, receipt):
        from .model_binding_error import ModelBindingError
        from omega_engine.moscow.operads.skill_operad.resolver.resolver import wire_json

        value = self.to_json()
        for actual, expected, label in (
            (wire_json(receipt.wire), value["wire"], "receipt wire"),
            (receipt.input_order, value["input_order"], "receipt input order"),
            (
                sha({"wire": wire_json(receipt.wire), "input_order": receipt.input_order}),
                value["wire_digest"],
                "receipt request",
            ),
            (receipt.native_term_id, value["native_term_id"], "receipt term"),
            (receipt.inventory_digest, value["inventory_digest"], "receipt inventory"),
            (
                receipt.native_plan_digest,
                sha({"steps": value["plan"], "output_ref": value["output_ref"]}),
                "receipt plan",
            ),
            (receipt.input_digest, value.get("input_digest"), "receipt inputs"),
            (receipt.interpreter_version, value["interpreter_version"], "receipt interpreter"),
        ):
            _equal(actual, expected, label)
        if len(receipt.steps) > len(value["occurrences"]):
            raise ModelBindingError("executed prefix exceeds structural model")
        for ordinal, (step, row) in enumerate(zip(receipt.steps, value["occurrences"])):
            _equal(step.op_id, row["op_id"], "executed prefix operation")
            _equal(step.operation_digest, sha(row["operation"]), "executed operation provenance")
            _equal(
                step.execution.get("native_model_occurrence"),
                self.occurrence_context(ordinal),
                "executed coordinate",
            )
        if receipt.completed and len(receipt.steps) != len(value["occurrences"]):
            raise ModelBindingError("completed receipt omits an operation occurrence")
        if receipt.completed and "step" in value["output_ref"]:
            _equal(
                sha(receipt.output),
                receipt.steps[value["output_ref"]["step"]].output_digest,
                "returned operation output",
            )

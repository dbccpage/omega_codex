"""Project five canonical declarations into existing typed/native carriers."""
from __future__ import annotations
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

from ..contracts.claim_hygiene_v1 import (
    COLOURS, EFFECTS, GUARD, LEGACY_COLOURS, OPERATIONS, PORTS, parse_operation,
)
from ..contracts.typed_capabilities_v1 import canonical_bytes
from ..domain.entities.operation_v3 import OperationV3, PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.entities.typed_workflow import TypedWorkflowV1, WorkflowNodeV1, WorkflowBindingV1, WorkflowInputV1
from ..domain.value_objects.byte_span import SourceByteSpan
from ..domain.value_objects.content_digest import ContentDigest
from ..domain.value_objects.identifier import ColourId, DocumentId, OperandId, OperationId, SchemaRef, SkillId
from ..domain.value_objects.lifecycle_facets import (
    AdmissionFacet, DeclarationFacet, ExecutorBindingFacet, SchemaBindingFacet, SkillLifecycleV3, ValidationFacet,
)
from ..domain.value_objects.operands import InstructionOperand
from ..application.commands.compile_catalog import operation_content_digest
from ..skill_operad.skill_compiler.op_inventory import (
    SCHEMA_VERSION, AntiOpSpec, HostBinding, OpInventory, OpSpec, SkillDecomposition, Wire,
)
from .typed_contract_compiler import _read

ROOT = "omega_engine_operads/catalog/contracts/v1"
RUNTIME = "omega_engine_woland/infrastructure/claim_hygiene_runtime.py"

@dataclass(frozen=True)
class ClaimHygieneFamily:
    documents: tuple
    workflow: TypedWorkflowV1
    inventory: OpInventory
    wire: Wire

def load_claim_hygiene_family(root: Path, *, executor_digest: ContentDigest):
    if type(executor_digest) is not ContentDigest or executor_digest.hex_digest == "0" * 64:
        raise ValueError("HYGIENE_EXECUTOR_UNBOUND")
    digest = lambda raw: ContentDigest.sha256(hashlib.sha256(raw).hexdigest())
    schemas = {name: adapter.json_schema() for name, adapter in PORTS.items()}
    validator = digest(_read(root, "omega_engine/moscow/operads/contracts/claim_hygiene_v1.py"))
    def port(name, slot=0):
        return PortSpecV3(f"{name}-{slot}", ColourId(COLOURS[name]), SchemaRef(f"schema:oeop:claim-hygiene:{name}:v1"),
                         digest(canonical_bytes(schemas[name])), f"oeop.claim-hygiene.{name}.v1", validator)
    life = SkillLifecycleV3(DeclarationFacet.DECLARED, SchemaBindingFacet.BOUND,
        ExecutorBindingFacet.BOUND, ValidationFacet.VALIDATED, AdmissionFacet.UNADMITTED,
        digest(canonical_bytes(schemas)), executor_digest)
    documents, ops, nodes = [], [], []
    for op_id, (inputs, output, method) in OPERATIONS.items():
        path = f"{ROOT}/glossa_{method}.json"
        raw = _read(root, path)
        decl = parse_operation(raw)
        if decl.operation_id != op_id:
            raise ValueError("HYGIENE_OPERATION_MISMATCH")
        operand_id = OperandId(op_id + ".instruction")
        operation = OperationV3(OperationId(op_id), tuple(port(n, i) for i, n in enumerate(inputs)),
            port(output), (operand_id,), life, "unknown", effects=tuple(sorted(EFFECTS)),
            description=decl.instruction)
        token = json.dumps(decl.instruction).encode("ascii")
        start = raw.index(token)
        line = raw[:start].count(b"\n") + 1
        column = start - raw.rfind(b"\n", 0, start) - 1
        span = SourceByteSpan(start, start + len(token), line, column, line, column + len(token))
        documents.append(SkillDocumentV3(DocumentId(op_id), SkillId("glossa-claim-hygiene-linter"),
            path, digest(raw), digest(raw),
            operands=(InstructionOperand(operand_id, "instruction", decl.instruction, span),),
            operations=(operation,)))
        nodes.append(WorkflowNodeV1(method, op_id, str(digest(raw)), str(operation_content_digest(operation))))
        ops.append(OpSpec(op_id=op_id, summary=decl.instruction,
            inputs=tuple(LEGACY_COLOURS[n] for n in inputs), output=LEGACY_COLOURS[output],
            binding=HostBinding(target=f"{RUNTIME}::ClaimHygieneRuntime.{method}")))
    wire = Wire(op="glossa.report", args=(Wire(op="glossa.propose_replacements", args=(
        Wire(op="glossa.merge_hits", args=(
            Wire(op="glossa.scan_hype_prose", args=("Paper",)),
            Wire(op="glossa.scan_hype_code", args=("Code",)),
        )),)),))
    inventory = OpInventory(schema_version=SCHEMA_VERSION,
        subcolours={"Audit": ("hype_hits", "lint_diff")},
        skills=(SkillDecomposition(skill_id="glossa-claim-hygiene-linter", ops=tuple(ops),
            anti_ops=(AntiOpSpec(op_id=GUARD, summary="Require the existing claim envelope.",
                guards="glossa.scan_hype_prose", slot=0, inspects="Paper",
                refusal="UNRESOLVED_VIOLATIONS",
                binding="omega_engine/moscow/operads/skill_operad/resolver/executors.py::_claim_envelope_missing"),),
            wiring=wire),))
    workflow = TypedWorkflowV1("claim-hygiene-v1", "report", tuple(nodes),
        (WorkflowBindingV1("prose", "merge", 0), WorkflowBindingV1("code", "merge", 1),
         WorkflowBindingV1("merge", "replacements", 0), WorkflowBindingV1("replacements", "report", 0)),
        (WorkflowInputV1("prose", 0), WorkflowInputV1("code", 0)))
    return ClaimHygieneFamily(tuple(documents), workflow, inventory, wire)

"""Woland-owned execution profiles for the bounded lexical hygiene family."""

from __future__ import annotations
from omega_engine.moscow.operads.infrastructure.native_workflow_runtime import build_workflow_validator

from hashlib import sha256
from pathlib import Path

from omega_engine.moscow.operads.application.queries.validate_workflows import ValidateWorkflowsHandler
from omega_engine.moscow.operads.application.typed_workflow_compiler import compile_typed_workflow
from omega_engine.moscow.operads.application.workflow_syntax import syntax_digest
from omega_engine.moscow.operads.application.woland_candidate_plan import port_contract
from omega_engine.moscow.operads.contracts.claim_hygiene_v1 import (
    EFFECTS,
    GUARD,
    LEGACY_COLOURS,
    OPERATIONS,
    validate_value,
)
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes
from omega_engine.moscow.operads.domain.value_objects.content_digest import ContentDigest
from omega_engine.moscow.operads.infrastructure.claim_hygiene_family import load_claim_hygiene_family
from omega_engine.moscow.operads.skill_operad.resolver import executors
from omega_engine.moscow.operads.skill_operad.resolver.native_runtime import run_native
from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import Wire
from omega_engine_operating_system.adapters.rust_host.ffi import (
    RustSymbolGameHost,
    locate_host_binary,
)
from omega_engine_operations.domain.rop.result import Err

_PAPER_PREFLIGHT = "omega_engine_research_papers/use_cases/paper_iteration/paper_preflight.py"


def implementation_source_file(root: Path, relative: str) -> Path:
    """Resolve a hygiene source, including the paper preflight that now lives in Omega Codex."""

    local = root / relative
    if local.is_file():
        return local
    if relative == _PAPER_PREFLIGHT:
        from omega_engine_operations.infrastructure.cicd.codex_research_root import (
            codex_research_package,
        )

        package = codex_research_package()
        if package is not None:
            relocated = package / "use_cases" / "paper_iteration" / "paper_preflight.py"
            if relocated.is_file():
                return relocated
    raise FileNotFoundError(relative)


class _OccurrenceCustody:
    def __init__(self, check_current):
        self.model = None
        self.check_current = check_current

    def bind_native_model(self, model):
        self.model = model

    def __call__(self, snapshot):
        self.model.verify_invocation(snapshot)
        self.check_current()
        return None


class ClaimHygieneRuntime:
    def __init__(
        self, root: Path, *, scanner=None, model=None, prompt_digest=None, model_configuration=None
    ):
        if (scanner is None) != (model is None) or (scanner is None) != (prompt_digest is None):
            raise ValueError("HYGIENE_PROFILE_BINDING_INVALID")
        if scanner is not None and (not callable(scanner) or type(model) is not str or not model):
            raise ValueError("HYGIENE_PROFILE_BINDING_INVALID")
        self.root = root.resolve()
        self.scanner = scanner
        self.profile = {
            "schema_version": "oeop.hygiene-execution-profile.v1",
            "profile": "deterministic-v1" if scanner is None else "llm-scanners-v1",
            "model": model,
            "prompt_digest": prompt_digest,
            "model_configuration": model_configuration,
            "authority_effect": "None",
        }
        paths = (
            "omega_engine_woland/infrastructure/claim_hygiene_runtime.py",
            "omega_engine/moscow/operads/contracts/claim_hygiene_v1.py",
            "omega_engine/moscow/operads/skill_operad/resolver/executors.py",
            "omega_engine_research_papers/use_cases/paper_iteration/paper_preflight.py",
        )
        if scanner is not None:
            paths += ("omega_engine_woland/infrastructure/workflow_comparison.py",)
        self.profile["implementation_sources"] = {
            path: sha256(implementation_source_file(self.root, path).read_bytes()).hexdigest()
            for path in paths
        }
        self.executor_digest = ContentDigest.sha256(
            sha256(canonical_bytes(self.profile)).hexdigest()
        )
        self.family = load_claim_hygiene_family(self.root, executor_digest=self.executor_digest)

    def _check_current(self):
        for path, expected in self.profile["implementation_sources"].items():
            if sha256(implementation_source_file(self.root, path).read_bytes()).hexdigest() != expected:
                raise ValueError("HYGIENE_EXECUTOR_CHANGED")
        current = load_claim_hygiene_family(self.root, executor_digest=self.executor_digest)
        if current != self.family:
            raise ValueError("HYGIENE_SOURCE_CHANGED")

    def prose(self, value):
        value = validate_value("paper", value)
        result = (
            executors._glossa_prose(value) if self.scanner is None else self.scanner("paper", value)
        )
        return validate_value("hits", result)

    def code(self, value):
        value = validate_value("code", value)
        result = (
            executors._glossa_code(value) if self.scanner is None else self.scanner("code", value)
        )
        return validate_value("hits", result)

    def merge(self, left, right):
        return validate_value(
            "hits",
            executors._glossa_merge(validate_value("hits", left), validate_value("hits", right)),
        )

    def replacements(self, value):
        return validate_value(
            "suggestions", executors._glossa_replacements(validate_value("hits", value))
        )

    def report(self, value):
        return validate_value(
            "audit", executors._glossa_report(validate_value("suggestions", value))
        )

    def direct(self, paper, code):
        self._check_current()
        paper, code = validate_value("paper", paper), validate_value("code", code)
        if executors._claim_envelope_missing(paper):
            raise ValueError("UNRESOLVED_VIOLATIONS")
        return self.report(self.replacements(self.merge(self.prose(paper), self.code(code))))

    def _wire(self, workflow):
        nodes = {node.node_id: node for node in workflow.nodes}
        edges = {
            (edge.target_node_id, edge.target_slot): edge.source_node_id
            for edge in workflow.bindings
        }

        def visit(node_id):
            op_id = nodes[node_id].operation_id
            return Wire(
                op=op_id,
                args=tuple(
                    visit(edges[node_id, slot])
                    if (node_id, slot) in edges
                    else LEGACY_COLOURS[kind]
                    for slot, kind in enumerate(OPERATIONS[op_id][0])
                ),
            )

        return visit(workflow.root_node_id)

    def run(self, paper, code, *, workflow=None, validate_graph=None, native_host=None):
        self._check_current()
        workflow = self.family.workflow if workflow is None else workflow
        selected = {node.operation_id for node in workflow.nodes}
        documents = tuple(
            doc for doc in self.family.documents if str(doc.operations[0].operation_id) in selected
        )
        compilation = compile_typed_workflow(
            documents,
            workflow,
            validate_graph=validate_graph or build_workflow_validator().handle,
            allowed_effects=EFFECTS,
        )
        if compilation.is_err:
            raise compilation.error
        compiled = compilation.value
        ops = [doc.operations[0] for doc in self.family.documents]
        if tuple(port_contract(p) for p in compiled.plan.inputs) != (
            port_contract(ops[0].inputs[0]),
            port_contract(ops[1].inputs[0]),
        ) or port_contract(compiled.plan.output) != port_contract(ops[-1].output):
            raise ValueError("HYGIENE_EXECUTION_BOUNDARY_MISMATCH")
        bindings = {key: getattr(self, value[2]) for key, value in OPERATIONS.items()}
        custody = _OccurrenceCustody(self._check_current)
        native_binding = None
        if native_host is None:
            located = locate_host_binary()
            if isinstance(located, Err):
                raise ValueError(located.error.code)
            binary = located.value.binary.resolve()
            native_binding = {
                "path": str(binary),
                "sha256": sha256(binary.read_bytes()).hexdigest(),
            }
            native_host = RustSymbolGameHost(binary=binary)
        run = run_native(
            self.family.inventory,
            self._wire(workflow),
            [validate_value("paper", paper), validate_value("code", code)],
            bindings,
            {GUARD: executors._claim_envelope_missing},
            host=native_host,
            input_order=(0, 1),
            occurrence_checker=custody,
        )
        if custody.model is not None:
            custody.model.verify_receipt(run)
        output = None if run.refusal else validate_value("audit", run.output)
        return {
            "schema_version": "oeop.claim-hygiene-run.v1",
            "authority_effect": "None",
            "admission": "Unadmitted",
            "profile": self.profile,
            "executor_digest": str(self.executor_digest),
            "source_bindings": list(compiled.plan.source_digests),
            "workflow_digest": compiled.workflow_digest,
            "plan_digest": compiled.plan.plan_digest,
            "syntax_digest": syntax_digest(workflow, documents),
            "input_digest": "sha256:" + sha256(canonical_bytes([paper, code])).hexdigest(),
            "native_run": run.to_json(),
            "output": output,
            "native_binary": native_binding,
            "status": "REFUSED" if run.refusal else "COMPLETED",
        }

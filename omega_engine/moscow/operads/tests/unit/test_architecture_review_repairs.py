from omega_engine.moscow.operads.infrastructure.file_skill_source import FileSkillSource
from omega_engine.moscow.operads.infrastructure.native_workflow_runtime import NativeWorkflowRuntime
from omega_engine.moscow.operads.skill_operad.infrastructure.adapters.file_diagnostic_trace_store import (
    FileDiagnosticTraceStore,
)
from omega_engine.moscow.operads.infrastructure.file_skill_source import FileSkillSource
from omega_engine.moscow.operads.infrastructure.native_workflow_runtime import build_workflow_validator

"Regression controls for the OEOP architectural review."
import json
from dataclasses import replace
from types import SimpleNamespace
import pytest
from omega_engine_operations.domain.rop.result import Ok
from omega_engine.moscow.operads.infrastructure.file_receipt_writer import receipt_destination_allowed
from omega_engine.moscow.operads.application.operad.budget_service import OperadBudgetService
from omega_engine.moscow.operads.application.operad.compiler_service import OperadCompilerService
from omega_engine.moscow.operads.application.queries import validate_workflows
from omega_engine.moscow.operads.application.queries.validate_workflows_query import ValidateWorkflowsQuery
from omega_engine.moscow.operads.domain.operad.operation import OperationSignature
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from omega_engine.moscow.operads.infrastructure.providers.manifest_signature_provider import (
    ManifestSignatureProvider,
)
from omega_engine.moscow.operads.skill_operad.application.use_cases.record_trace_use_case import (
    RecordTraceUseCase,
)
from omega_engine.moscow.operads.skill_operad.domain.evidence import DiagnosticObservation
from omega_engine.moscow.operads.skill_operad.infrastructure.adapters.file_lock_adapter import (
    exclusive_file_lock,
)


def test_receipt_rejects_canonical_sources_and_host_case_aliases(tmp_path, monkeypatch):
    assert not receipt_destination_allowed(
        str(tmp_path / "omega_engine_operads/skills/a/SKILL.md"), tmp_path
    )
    assert not receipt_destination_allowed(".Agents/skills/a/SKILL.md", tmp_path)
    assert receipt_destination_allowed(str(tmp_path / "runs/receipt.json"), tmp_path)
    from omega_engine.moscow.operads.infrastructure.file_receipt_writer import write_receipt

    skill_dir = tmp_path / "omega_engine_operads/skills/existing"
    skill_dir.mkdir(parents=True)
    skill_file = skill_dir / "SKILL.md"
    skill_file.write_text("canonical-skill\n", encoding="utf-8")
    monkeypatch.chdir(skill_dir.parent)
    assert write_receipt("existing/SKILL.md", '{"status":"ok"}\n', root=tmp_path).is_ok
    assert skill_file.read_text(encoding="utf-8") == "canonical-skill\n"
    assert (tmp_path / "existing/SKILL.md").read_text(encoding="utf-8") == '{"status":"ok"}\n'


def test_missing_budget_directory_and_wrong_declared_arity_refuse(tmp_path):
    assert (
        not OperadBudgetService(FileSkillSource())
        .audit_skills_directory(tmp_path / "missing")
        .passed
    )
    path = tmp_path / "sample" / "SKILL.md"
    path.parent.mkdir()
    path.write_text(
        "---\nname: sample\noperad_source_colours: [Code]\noperad_target_colour: Audit\noperad_arity: 99\n---\ntext\n",
        encoding="utf-8",
    )
    assert not OperadCompilerService(FileSkillSource(), tmp_path).compile_skills_garden().passed


def test_refusal_exposes_error_and_boolean_slot_refuses():
    f = OperationSignature.create("f", ["Code", "Code"], "Audit").unwrap()
    g = OperationSignature.create("g", ["Code"], "Code").unwrap()
    result = ColouredOperad().partial_compose(f, g, True)
    assert result.is_err
    assert result.unwrap_err() is result.error


def test_corrupt_trace_is_preserved(tmp_path):
    path = tmp_path / "trace.json"
    path.write_text('[{"prior":true}', encoding="utf-8")
    original = path.read_bytes()
    case = RecordTraceUseCase(
        FileDiagnosticTraceStore(path, tmp_path / "trace.lock", exclusive_file_lock)
    )
    refused = case.record(DiagnosticObservation("skill", "run", 2, 1, -1))
    assert refused.is_err and refused.error.code == "DIAGNOSTIC_TRACE_INVALID"
    assert path.read_bytes() == original


def test_workflow_malformed_native_report_refuses(monkeypatch):
    wire = {
        "is_valid": "false",
        "node_count": False,
        "edge_count": 0,
        "cycles": [],
        "execution_stages": [],
        "colour_mismatches": [],
        "orphaned_edges": [],
        "topological_order": [],
        "duplicate_node_ids": [],
    }
    host = SimpleNamespace(
        invoke_runtime=lambda *_: Ok(
            {"success": True, "result": {"refusal": None, "outcome": wire}}
        )
    )
    result = build_workflow_validator(host).handle(ValidateWorkflowsQuery((), ()))
    assert result.is_err and result.unwrap_err().code == "GRAPH_RESULT_MALFORMED"


def test_workflow_uses_injected_host(monkeypatch):
    host = SimpleNamespace(invoke_runtime=lambda *_: Ok({"success": True, "result": {}}))
    result = validate_workflows.ValidateWorkflowsHandler(NativeWorkflowRuntime(host)).handle(
        ValidateWorkflowsQuery((), ())
    )
    assert result.is_err and result.unwrap_err().code == "GRAPH_RESULT_MALFORMED"


def test_signature_binds_all_metadata():
    import hashlib
    import hmac

    provider = ManifestSignatureProvider()
    key = b"review-key"
    signed = provider.sign_manifest("id", "cat", 1, "2:json", "{}", "reviewer", key)
    assert provider.verify_envelope(signed, key).is_ok
    changed = replace(signed, catalog_id="cat:1", epoch=2, target_format="json")
    assert provider.verify_envelope(changed, key).is_err
    assert provider.verify_envelope(replace(signed, manifest_id="other"), key).is_err
    assert provider.verify_envelope(replace(signed, signature_algorithm="other"), key).is_err
    old_bytes = f"{signed.catalog_id}:{signed.epoch}:{signed.target_format}:{signed.content_digest}:{signed.signer_id}:{signed.payload}".encode(
        "utf-8"
    )
    old = replace(
        signed,
        signature_algorithm="HMAC-SHA256",
        signature_hex=hmac.new(key, old_bytes, hashlib.sha256).hexdigest(),
    )
    assert provider.verify_envelope(old, key).is_err
    assert provider.verify_envelope(old, key, allow_legacy=True).is_ok


def test_operad_validation_rejects_invalid_composition(tmp_path):
    from omega_engine.moscow.operads.skill_operad.infrastructure.repositories.json_operad_repository import (
        JsonOperadRepository,
    )
    from omega_engine.moscow.operads.skill_operad.application.use_cases.validate_operad_use_case import (
        ValidateOperadUseCase,
    )

    root = tmp_path / "skill_operad"
    root.mkdir()
    (tmp_path / "skills").mkdir()
    operations = [
        {"skill_id": "f", "source_colours": ["Code"], "target_colour": "Audit", "arity": 1},
        {"skill_id": "g", "source_colours": ["Paper"], "target_colour": "Paper", "arity": 1},
    ]
    (root / "operad_signature.json").write_text(
        json.dumps({"operations": operations}), encoding="utf-8"
    )
    (root / "composition_matrix.json").write_text(
        json.dumps(
            {"compositions": [{"outer": "f", "inner": "g", "slot": 0, "composite_id": "bad"}]}
        ),
        encoding="utf-8",
    )
    (root / "agent_capability_slices.json").write_text('{"agents": {}}', encoding="utf-8")
    result = ValidateOperadUseCase(JsonOperadRepository(root), FileSkillSource()).execute()
    assert result.is_err
    assert any(("Composition bad refused" in error for error in result.error.details))


def test_refused_composition_does_not_add_operation():
    from omega_engine.moscow.operads.skill_operad.coloured_operad import ColouredOperad as Registry

    registry = Registry()
    registry.add_operation("f", "f", ["Code"], "Audit")
    registry.add_operation("g", "g", ["Code"], "Code")
    assert registry.add_composition("f", 0, "g", "one").is_ok
    before = set(registry.operations)
    assert registry.add_composition("f", 0, "g", "two").is_err
    assert set(registry.operations) == before


def test_compile_race_and_catalog_integrity(tmp_path):
    import concurrent.futures
    import threading
    from omega_engine.moscow.operads.application.commands.compile_catalog import CompileCatalogHandler
    from omega_engine.moscow.operads.application.commands.verify_catalog import VerifyCatalogHandler
    from omega_engine.moscow.operads.application.commands.compile_catalog_command import (
        CompileCatalogCommand,
    )
    from omega_engine.moscow.operads.application.commands.verify_catalog_command import (
        VerifyCatalogCommand,
    )
    from omega_engine.moscow.operads.domain.entities import OperationV3, PortSpecV3, SkillDocumentV3
    from omega_engine.moscow.operads.domain.entities.skill_document_v3 import DocumentLeafNode
    from omega_engine.moscow.operads.domain.value_objects.byte_span import SourceByteSpan
    from omega_engine.moscow.operads.domain.value_objects.operands import (
        InstructionOperand,
        ResidualPackageSpan,
    )
    from omega_engine.moscow.operads.domain.value_objects import (
        AdmissionFacet,
        CausationId,
        ColourId,
        ContentDigest,
        CorrelationId,
        DeclarationFacet,
        DocumentId,
        EstateRef,
        ExecutorBindingFacet,
        OperandId,
        OperationId,
        SchemaBindingFacet,
        SchemaRef,
        SkillId,
        SkillLifecycleV3,
        ValidationFacet,
    )
    from omega_engine.moscow.operads.infrastructure.providers.system_clock import SystemClock
    from omega_engine.moscow.operads.infrastructure.providers.uuid_id_generator import UuidIdGenerator
    from omega_engine.moscow.operads.infrastructure.storage.sqlite_unit_of_work import SqliteUnitOfWork

    digest = ContentDigest.sha256("1" * 64)
    port = PortSpecV3("in", ColourId("Code"), SchemaRef("schema"), digest, "validator", digest)
    lifecycle = SkillLifecycleV3(
        DeclarationFacet.DECLARED,
        SchemaBindingFacet.BOUND,
        ExecutorBindingFacet.BOUND,
        ValidationFacet.VALIDATED,
        AdmissionFacet.UNADMITTED,
        digest,
        digest,
    )
    op = OperationV3(OperationId("op"), (port,), port, (), lifecycle, "unknown")
    operand = InstructionOperand(
        OperandId("body"), "instruction", "inspect", SourceByteSpan(0, 7, 1, 0, 1, 7)
    )
    leaf = DocumentLeafNode("prose", operand.span, "inspect")
    residual = ResidualPackageSpan("before", operand.span, "after", digest)
    document = SkillDocumentV3(
        DocumentId("doc"),
        SkillId("skill"),
        "skill/SKILL.md",
        digest,
        digest,
        operations=(op,),
        operands=(operand,),
        leaf_nodes=(leaf,),
        residual_spans=(residual,),
        proven_root_operation_id=op.operation_id,
    )
    barrier = threading.Barrier(2)

    class Source:
        def list_skill_paths(self, _):
            barrier.wait(timeout=10)
            return Ok(("skill/SKILL.md",))

        def read_compiled_skill_document(self, _):
            return Ok(document)

    path = str(tmp_path / "catalog.sqlite3")
    first, second = (SqliteUnitOfWork(path), SqliteUnitOfWork(path))
    command = CompileCatalogCommand(EstateRef("estate"), CorrelationId("c"), CausationId("c"))

    def run(uow):
        return CompileCatalogHandler(
            Source(), None, None, uow, SystemClock(), UuidIdGenerator()
        ).handle(command)

    try:
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            replies = list(pool.map(run, (first, second)))
        assert sum((result.is_ok for result in replies)) == 1
        assert (
            next((result.unwrap_err().code for result in replies if result.is_err))
            == "CONCURRENCY_CONFLICT"
        )
        cat_id = next((result.unwrap().catalog_id for result in replies if result.is_ok))
        restored = first.get_catalog(cat_id).unwrap().skills[document.skill_id]
        assert restored.source_content_complete and restored.operands == (operand,)
        assert restored.leaf_nodes == (leaf,) and restored.residual_spans == (residual,)
        assert restored.proven_root_operation_id == op.operation_id
        row = first._conn.execute(
            "SELECT payload_json FROM catalogs_v3 WHERE catalog_id = ?", (cat_id,)
        ).fetchone()
        original_payload_json = row[0]
        tampered_source = json.loads(original_payload_json)
        tampered_source["skills"]["skill"]["operands"][0]["instruction_body"] = (
            "tampered-instruction"
        )
        tampered_source["skills"]["skill"]["leaf_nodes"][0]["content"] = "tampered-leaf"
        with first._conn:
            first._conn.execute(
                "UPDATE catalogs_v3 SET payload_json = ? WHERE catalog_id = ?",
                (json.dumps(tampered_source), cat_id),
            )
        tampered_reloaded = first.get_catalog(cat_id).unwrap().skills[document.skill_id]
        assert not tampered_reloaded.source_content_complete
        verifier = VerifyCatalogHandler(first, None)
        tampered_report = verifier.handle(
            VerifyCatalogCommand(cat_id, CorrelationId("c"), CausationId("c"))
        ).unwrap()
        assert not tampered_report.is_valid
        assert "Catalog storage snapshot digest mismatch" in tampered_report.errors
        payload = json.loads(original_payload_json)
        payload["operations"]["op"]["effects"] = ["changed"]
        with first._conn:
            first._conn.execute(
                "UPDATE catalogs_v3 SET payload_json = ? WHERE catalog_id = ?",
                (json.dumps(payload), cat_id),
            )
        verifier = VerifyCatalogHandler(first, None)
        report = verifier.handle(
            VerifyCatalogCommand(cat_id, CorrelationId("c"), CausationId("c"))
        ).unwrap()
        assert not report.is_valid
        assert "Catalog content digest mismatch" in report.errors
    finally:
        first.close()
        second.close()


def test_closed_storage_returns_error():
    from omega_engine.moscow.operads.infrastructure.storage.sqlite_unit_of_work import SqliteUnitOfWork

    uow = SqliteUnitOfWork()
    uow.close()
    assert uow.get_catalog("id").unwrap_err().code == "CATALOG_READ_FAILED"


def test_python_facade_rejects_malformed_requests():
    from omega_engine.moscow.operads.controllers.python_facade import OeopApiV3

    api = OeopApiV3(None, None, None, None, None, None)
    results = [
        api.compile_catalog(estate_ref=""),
        api.compile_catalog(idempotency_key=123),
        api.validate_workflows([None], []),
        api.verify_catalog(""),
        api.get_catalog(""),
    ]
    assert all(
        (result.is_err and result.unwrap_err().code == "REQUEST_INVALID" for result in results)
    )


def test_concurrent_trace_appends_keep_both_runs(tmp_path):
    import concurrent.futures
    import threading
    from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
        SKILL,
        new_trace,
        request,
        record,
        grant_for,
    )
    from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage

    _, trace_id = new_trace(tmp_path)
    barrier = threading.Barrier(2)

    def append(i):
        store = FileTraceStorage(tmp_path)
        grant = grant_for(store, request(trace_id, text=str(i)))
        barrier.wait(timeout=5)
        return store.append_run(grant, record(str(i))).unwrap().report

    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        results = list(pool.map(append, (1, 2)))
    assert sorted((result.total_runs for result in results)) == [1, 2]
    assert FileTraceStorage(tmp_path).load_trace(SKILL).unwrap().total_runs == 2


def test_disagreeing_mirror_refuses_append_without_destroying_history(tmp_path):
    from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
        SKILL,
        new_trace,
        request,
        record,
        grant_for,
    )
    from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage

    store, trace_id = new_trace(tmp_path)
    grant = grant_for(store, request(trace_id, text="mirror-control"))
    mirror = tmp_path / ".claude/skills" / SKILL / "evidence_trace.json"
    changed = mirror.read_bytes() + b" "
    mirror.write_bytes(changed)
    refused = store.append_run(grant, record("mirror-control"))
    assert refused.is_err
    assert mirror.read_bytes() == changed

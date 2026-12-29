"""Executable layout, Result identity, and owned-error contract checks."""

import ast
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
OEOP = ROOT / "omega_engine_operads"
EXCLUDED = {"tests", "receipts", "documentation", "__pycache__"}


def production_files():
    return [
        path
        for path in OEOP.rglob("*.py")
        if not EXCLUDED.intersection(path.relative_to(OEOP).parts)
    ]


def test_every_production_class_has_its_own_file():
    files = production_files()
    assert len(files) > 1000
    failures = []
    for path in files:
        tree = ast.parse(path.read_text(encoding="utf-8-sig"))
        classes = [node for node in ast.walk(tree) if isinstance(node, ast.ClassDef)]
        if len(classes) > 1 or any(node not in tree.body for node in classes):
            failures.append(path.relative_to(ROOT).as_posix())
    assert failures == []


def test_full_inventory_declares_class_identity_and_architectural_role():
    from omega_engine.moscow.operads.infrastructure.generate_architecture_inventory import class_inventory

    inventory = json.loads((OEOP / "documentation/architecture_class_inventory.json").read_bytes())
    assert inventory["classes"] == class_inventory(ROOT)
    identities = [(row["module"], row["class"]) for row in inventory["classes"]]
    assert len(identities) == len(set(identities))
    assert all(
        row["bounded_context"] == "omega_engine_operads" and row["architectural_role"]
        for row in inventory["classes"]
    )


def test_extracted_exports_keep_defining_class_identity():
    examples = (
        ("domain.operad.operation", "domain.operad.operation_signature", "OperationSignature"),
        ("domain.operad.operad", "domain.operad.coloured_operad", "ColouredOperad"),
        (
            "domain.anti_skills.anti_skill_v2",
            "domain.anti_skills.anti_skill_spec_v2",
            "AntiSkillSpecV2",
        ),
        (
            "application.typed_contract_audit",
            "application.typed_contract_audit_receipt_v1",
            "TypedContractAuditReceiptV1",
        ),
        (
            "application.woland_instruction_admission",
            "domain.instruction_admission_refusal",
            "InstructionAdmissionRefusal",
        ),
    )
    for facade, leaf, name in examples:
        defining = getattr(importlib.import_module("omega_engine.moscow.operads." + leaf), name)
        assert getattr(importlib.import_module("omega_engine.moscow.operads." + facade), name) is defining
        assert defining.__module__ == "omega_engine.moscow.operads." + leaf


def test_all_inventoried_extractions_preserve_class_identity(monkeypatch):
    inventory = json.loads((OEOP / "documentation/architecture_class_inventory.json").read_bytes())
    standalone = "omega_engine/moscow/operads/skills/techne-code-python-code-reviewer/scripts/"
    monkeypatch.syspath_prepend(str(ROOT / standalone))

    def module_name(path):
        # This skill ships a standalone package with its own documented import root.
        if path.startswith(standalone):
            path = path[len(standalone) :]
        return path[:-3].replace("/", ".")

    for row in inventory["moves"]:
        old = importlib.import_module(module_name(row["old_module"]))
        new = importlib.import_module(module_name(row["new_module"]))
        assert getattr(old, row["class"]) is getattr(new, row["class"]), row


def test_result_public_surface_and_transitive_import_purity():
    source = f"""
import sys
sys.path.insert(0, {str(ROOT)!r})
from omega_engine_operations.domain.rop import result
assert set(result.__all__) == {{'Ok', 'Err', 'Result', 'Refusal', 'sequence', 'traverse'}}
from omega_engine_operations.domain.rop.ok import Ok
from omega_engine_operations.domain.rop.err import Err
from omega_engine_operations.domain.rop.refusal import Refusal
assert result.Ok is Ok and result.Err is Err and result.Refusal is Refusal
assert not any(name.startswith(('pydantic', 'yaml', 'omega_engine_operations.domain.ci')) or '.infrastructure' in name for name in sys.modules)
"""
    completed = subprocess.run(
        [sys.executable, "-I", "-c", source], capture_output=True, text=True, timeout=30
    )
    assert completed.returncode == 0, completed.stderr


def test_oeop_has_no_result_definitions_or_local_exports():
    for path in production_files():
        tree = ast.parse(path.read_text(encoding="utf-8-sig"))
        assert not any(
            isinstance(n, ast.ClassDef) and n.name in {"Ok", "Err", "Success", "Failure", "Result"}
            for n in ast.walk(tree)
        ), path
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.ImportFrom)
                and node.module == "omega_engine_operations.domain.rop.result"
            ):
                assert all(alias.asname not in {"Success", "Failure"} for alias in node.names), path
    for name in ("omega_engine.moscow.operads.domain.operad", "omega_engine.moscow.operads.skill_operad.domain"):
        package = importlib.import_module(name)
        assert not set(package.__all__).intersection({"Ok", "Err", "Result", "Success", "Failure"})


def test_domain_error_payloads_share_owned_base_and_preserve_codes():
    from omega_engine.moscow.operads.domain.domain_error import DomainError
    from omega_engine.moscow.operads.domain.errors.domain_errors import DomainInvariantError
    from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
    from omega_engine.moscow.operads.domain.instruction_admission_refusal import (
        InstructionAdmissionRefusal,
    )
    from omega_engine.moscow.operads.domain.operad.operation_conflict_error import OperationConflictError

    for error in (
        TraceError("TRACE_EVIDENCE_LOST", "missing"),
        InstructionAdmissionRefusal("SIGNATURE_INVALID"),
        OperationConflictError("different"),
    ):
        assert isinstance(error, DomainError)
    assert InstructionAdmissionRefusal("SIGNATURE_INVALID").code == "SIGNATURE_INVALID"
    assert issubclass(DomainInvariantError, DomainError)


def test_factories_and_aggregate_failures_are_values_without_mutation():
    from omega_engine.moscow.operads.domain.operad.operation_signature import OperationSignature
    from omega_engine.moscow.operads.domain.operad.coloured_operad import ColouredOperad

    invalid = OperationSignature.create("x", ["Code"], "Audit", arity=True)
    assert invalid.is_err and invalid.error.code == "INVALID_OPERATION_DECLARATION"
    aggregate = ColouredOperad()
    first = OperationSignature.create("x", ["Code"], "Audit").unwrap()
    second = OperationSignature.create("x", ["Paper"], "Audit").unwrap()
    assert aggregate.add_operation(first).is_ok
    before = aggregate.operations
    refused = aggregate.add_operation(second)
    assert refused.is_err and refused.error.code == "OPERATION_DECLARATION_CONFLICT"
    assert aggregate.operations == before
    assert aggregate.slice("agent", ["absent"]).is_err

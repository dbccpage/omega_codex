"""Public failure values remain typed; programming failures are never successes."""

import hashlib

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine.moscow.operads.application.woland_candidate_plan import (
    PlanNodeV01,
    compile_candidate_plan,
)
from omega_engine.moscow.operads.application.woland_task_selection import select_candidate_plan
from omega_engine.moscow.operads.application.typed_workflow_compiler import compile_typed_workflow
from omega_engine.moscow.operads.application.workflow_planner import plan_workflow
from omega_engine.moscow.operads.domain.domain_error import DomainError
from omega_engine.moscow.operads.domain.planar_substitution import (
    OperadOperation,
    substitute,
    associativity_witness,
)
from omega_engine.moscow.operads.domain.operad.colour import Colour
from omega_engine.moscow.operads.skill_operad.domain.span_operand import SpanOperand


def test_public_policies_return_canonical_owned_failures():
    failures = (
        compile_candidate_plan((), PlanNodeV01("missing")),
        select_candidate_plan(None, ()),
        compile_typed_workflow((), None, validate_graph=None),
        plan_workflow(None, (), validate_graph=None),
        substitute(None, 0, None),
        associativity_witness(None, 0, None, 0, None),
    )
    for refused in failures:
        assert isinstance(refused, Err)
        assert isinstance(refused.error, DomainError)
        assert refused.error.code != "DOMAIN_ERROR"


def test_policy_programming_failure_escapes_without_false_refusal(monkeypatch):
    from omega_engine.moscow.operads.application import woland_candidate_plan_support as owner

    def broken(*args, **kwargs):
        raise AssertionError("implementation defect")

    monkeypatch.setattr(owner, "_compile_candidate_plan", broken)
    with pytest.raises(AssertionError, match="implementation defect"):
        compile_candidate_plan((), PlanNodeV01("missing"))


def test_external_value_factories_validate_without_mutation():
    assert Colour.create("unknown").is_err
    assert Colour.create(True).is_err
    assert Colour.create("Code").value.name == "Code"
    raw = "one line"
    values = dict(
        file_path="source.md",
        start_line=1,
        end_line=1,
        byte_offset=0,
        byte_length=len(raw.encode()),
        colour="Code",
        raw_text=raw,
        content_sha256=hashlib.sha256(raw.encode()).hexdigest(),
    )
    assert isinstance(SpanOperand.create(**values), Ok)
    assert SpanOperand.create(**{**values, "start_line": True}).error.code == "SPAN_TYPE_INVALID"
    assert (
        SpanOperand.create(**{**values, "content_sha256": "a" * 64}).error.code == "DIGEST_MISMATCH"
    )


def test_planar_success_and_refusal_preserve_order_and_exact_code():
    outer = OperadOperation("outer", ("Code", "Audit"), "Receipt")
    inner = OperadOperation("inner", ("Proof",), "Code")
    assert substitute(outer, 0, inner).value.source_colours == ("Proof", "Audit")
    refused = substitute(outer, 1, inner)
    assert isinstance(refused, Err) and refused.error.code == "COLOUR_MISMATCH"


def test_project_factory_refuses_source_acquisition_without_partial_scan():
    from omega_engine.moscow.operads.application.python_development_office.project import ProjectScanner
    from omega_engine.moscow.operads.domain.python_development_office.architecture_config import (
        ArchitectureConfig,
    )
    from omega_engine.moscow.operads.domain.python_development_office.errors import SourceReadError

    class MissingSource:
        def current_directory(self):
            return Err(SourceReadError(".", "directory unavailable"))

        def resolve_path(self, *args):
            pytest.fail("source failure must stop before resolution")

    result = ProjectScanner.create(ArchitectureConfig(), sources=MissingSource())
    assert result.is_err and result.error.detail == "directory unavailable"


def test_extracted_ports_preserve_specific_owned_errors(tmp_path):
    from omega_engine.moscow.operads.domain.implementation_source_error import ImplementationSourceError
    from omega_engine.moscow.operads.domain.path_resolution_error import PathResolutionError
    from omega_engine.moscow.operads.domain.receipt_write_error import ReceiptWriteError
    from omega_engine.moscow.operads.domain.skill_source_error import SkillSourceError
    from omega_engine.moscow.operads.infrastructure.file_implementation_sources import (
        FileImplementationSources,
    )
    from omega_engine.moscow.operads.infrastructure.file_path_resolver import FilePathResolver
    from omega_engine.moscow.operads.infrastructure.file_receipt_writer import FileReceiptWriter
    from omega_engine.moscow.operads.infrastructure.file_skill_source import FileSkillSource

    assert isinstance(
        FileImplementationSources(tmp_path).read_group("missing").error, ImplementationSourceError
    )
    assert isinstance(FilePathResolver().resolve(tmp_path, "../escape").error, PathResolutionError)
    assert isinstance(
        FileReceiptWriter().write(".agents/skills/x/SKILL.md", "text", tmp_path).error,
        ReceiptWriteError,
    )
    assert isinstance(FileSkillSource().read_text(tmp_path / "absent").error, SkillSourceError)

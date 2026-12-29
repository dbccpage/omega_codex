"""Distinct diagnostic schemas cannot overwrite mirrored trace evidence."""

import os
import pytest
from omega_engine.moscow.operads.skill_operad.ddc_operad_parser import DdcOperadParser
from omega_engine.moscow.operads.skill_operad.domain.diagnostic_trace_error import DiagnosticTraceError
from omega_engine.moscow.operads.skill_operad.domain.evidence import DiagnosticObservation
from omega_engine.moscow.operads.skill_operad.infrastructure.adapters.file_diagnostic_trace_store import (
    FileDiagnosticTraceStore,
)
from omega_engine.moscow.operads.skill_operad.infrastructure.adapters.file_lock_adapter import (
    exclusive_file_lock,
)
from omega_engine.moscow.operads.skill_operad.record_trace import record_execution


@pytest.mark.parametrize(
    "name",
    [
        "evidence_trace.json",
        "evidence_trace.control.json",
        "evidence_trace.pending.json",
        "evidence_trace.json.lock",
        "EVIDENCE_TRACE.JSON",
        "evidence_trace.json. ",
        "evidence_trace.json:stream",
        ".evidence_trace.json.oeop-trace-" + "a" * 32 + ".tmp",
    ],
)
def test_all_diagnostic_writers_refuse_reserved_names(tmp_path, name):
    target = tmp_path / name
    store = FileDiagnosticTraceStore(target, tmp_path / "diagnostic.lock", exclusive_file_lock)
    result = store.record(DiagnosticObservation("skill", "run", 2, 1, -1))
    assert result.is_err and isinstance(result.error, DiagnosticTraceError)
    assert result.error.code == "TRACE_NAMESPACE_RESERVED"
    result = DdcOperadParser([]).export_evidence_receipt(target)
    assert result.is_err and result.error.code == "TRACE_NAMESPACE_RESERVED"
    assert record_execution("skill", "run", 2, 1, trace_path=target).is_err
    assert list(tmp_path.iterdir()) == []


def test_hard_link_alias_cannot_overwrite_mirrored_report(tmp_path):
    report = tmp_path / "evidence_trace.json"
    original = b'{"historical":"report"}'
    report.write_bytes(original)
    alias = tmp_path / "diagnostic.json"
    os.link(report, alias)
    store = FileDiagnosticTraceStore(alias, tmp_path / "diagnostic.lock", exclusive_file_lock)
    assert store.record(DiagnosticObservation("skill", "run", 2, 1, -1)).is_err
    assert DdcOperadParser([]).export_evidence_receipt(alias).is_err
    assert record_execution("skill", "run", 2, 1, trace_path=alias).is_err
    assert report.read_bytes() == alias.read_bytes() == original

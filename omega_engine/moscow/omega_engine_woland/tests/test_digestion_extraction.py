"""Intake uses the actual host and digestion receipt shapes without archival."""
import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
    read_run_findings,
)


def _inspect(path):
    return read_run_findings(path, native_support=DefaultNativeOperationPort())


def _bundle(path, summary):
    path.mkdir()
    payloads = {
        "novella.md": b"Actual host work\n",
        "dda_actions.jsonl": b'{"action":"review"}\n',
        "ddc.jsonl": b'{"action":"review"}\n',
        "summary.json": json.dumps(summary).encode(),
    }
    receipt = {"schema": "omega.woland.skill-run-receipt.v1"}
    for name, raw in payloads.items():
        (path / name).write_bytes(raw)
        receipt[name.replace(".md", "").replace(".jsonl", "").replace(".json", "") + "_sha256"] = hashlib.sha256(raw).hexdigest()
    (path / "receipt.json").write_text(json.dumps(receipt), encoding="utf-8")
    return path


def test_open_obligations_in_a_sealed_run_are_not_digested_as_clean(tmp_path):
    run = _bundle(tmp_path / "run", {"open_obligations": ["Repair the lost finding"]})
    extracted = _inspect(run)
    assert extracted.findings == ["summary:open_obligation:Repair the lost finding"]
    assert extracted.coverage_gaps == extracted.parse_residuals == []


@pytest.mark.parametrize("retired", ["dda_actions.jsonl", "ddc.jsonl"])
def test_pre_uns_single_tape_bundles_remain_readable_without_rewriting(tmp_path, retired):
    run = _bundle(tmp_path / "retained", {"open_obligations": ["Retained original finding"]})
    (run / retired).unlink()
    receipt_path = run / "receipt.json"
    receipt = json.loads(receipt_path.read_bytes())
    del receipt[retired.split('.')[0] + "_sha256"]
    receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
    before = {path.name: path.read_bytes() for path in run.iterdir()}
    extracted = _inspect(run)
    assert extracted.findings == ["summary:open_obligation:Retained original finding"]
    assert extracted.coverage_gaps == extracted.parse_residuals == []
    assert {path.name: path.read_bytes() for path in run.iterdir()} == before


def test_nested_review_and_blocked_observation_survive_intake(tmp_path):
    run = _bundle(tmp_path / "run", {"teamwork": {"observations": [
        {"blocked": False, "findings": ["Fix the checker"]},
        {"blocked": True, "summary": "Required tool unavailable", "findings": []},
    ]}})
    extracted = _inspect(run)
    assert extracted.findings == [
        "summary.teamwork.observations[0]:finding:Fix the checker",
        "summary.teamwork.observations[1]:blocked:Required tool unavailable",
    ]
    assert extracted.coverage_gaps == extracted.parse_residuals == []


def test_reported_run_keeps_original_findings_and_verifies_uts(tmp_path, monkeypatch):
    summary = {"schema_version": "omega.woland.teamwork-report-summary.v1",
               "bundle_schema_version": "omega.woland.reported-run-bundle.v1",
               "source_history": {"schema_version": "omega.woland.teamwork.v4", "observations": [
                   {"blocked": True, "summary": "Malformed reply", "findings": ["Unresolved requirement"]}]}}
    directory = _bundle(tmp_path / "reported", summary)
    receipt_path = directory / "receipt.json"
    receipt = json.loads(receipt_path.read_text())
    receipt["bundle_schema_version"] = "omega.woland.reported-run-bundle.v1"
    receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
    (directory / "uts.jsonl").write_text("retained trace\n", encoding="utf-8")
    calls = []
    monkeypatch.setattr("omega_engine_woland.domain.native.value", lambda native_port, operation, **payload: calls.append((operation, payload)))
    extracted = _inspect(directory)
    assert any("Unresolved requirement" in item for item in extracted.findings)
    assert any("Malformed reply" in item for item in extracted.findings)
    assert calls == [("verify_reported_bundle", {"run_dir": str(directory)})]

    def corrupt(*args, **kwargs):
        raise ValueError("bundle digest mismatch: uts.jsonl")

    monkeypatch.setattr("omega_engine_woland.domain.native.value", corrupt)
    assert any("REPORTED_BUNDLE_CUSTODY_REFUSED" in item for item in _inspect(directory).parse_residuals)


def test_fresh_bundle_schema_and_single_tape_are_read_without_legacy_aliases(tmp_path, monkeypatch):
    directory = tmp_path / "single-ddc"
    directory.mkdir()
    summary = {"bundle_schema": "omega.woland.run-bundle.v3", "open_obligations": ["Retain current finding"]}
    files = {"uns.md": b"Captured UNS\n", "ddc.jsonl": b'{}\n', "uts.jsonl": b'{}\n',
             "summary.json": json.dumps(summary).encode()}
    receipt = {"schema": "omega.woland.skill-run-receipt.v1", "bundle_schema_version": "omega.woland.reported-run-bundle.v2"}
    for name, raw in files.items():
        (directory / name).write_bytes(raw)
        receipt[name.split('.')[0] + "_sha256"] = hashlib.sha256(raw).hexdigest()
    (directory / "receipt.json").write_text(json.dumps(receipt), encoding="utf-8")
    calls = []
    monkeypatch.setattr("omega_engine_woland.domain.native.value", lambda native_port, operation, **payload: calls.append(operation))
    extracted = _inspect(directory)
    assert extracted.findings == ["summary:open_obligation:Retain current finding"]
    assert extracted.coverage_gaps == extracted.parse_residuals == []
    assert calls == ["verify_reported_bundle"]
    (directory / "uns.md").unlink()
    missing = _inspect(directory)
    assert "RUN_BUNDLE_FILE_MISSING:uns.md" in missing.parse_residuals
    assert not list(directory.glob("dda*"))


def _digestion_receipt():
    return {
        "receipt_id": "digest-first", "timestamp_utc": "2026-10-11T12:00:00Z",
        "authority_effect": "None", "total_runs_examined": 1,
        "total_runs_archived": 0, "records": [], "blocked": [],
        "errors": [], "warnings": [],
    }


def _json_file(path, value):
    path.write_text(json.dumps(value), encoding="utf-8")
    return path


def test_digestion_errors_and_blocked_residuals_are_second_generation_findings(tmp_path):
    receipt = _digestion_receipt()
    receipt["errors"] = ["Wrong lesson erased an original obligation"]
    receipt["blocked"] = [{"run_id": "source", "source_queue": "woland",
        "source_id": None, "state": "BLOCKED", "residuals": ["Incomplete coverage"]}]
    extracted = _inspect(_json_file(tmp_path / "digestion.json", receipt))
    assert "digestion:error:Wrong lesson erased an original obligation" in extracted.findings
    assert "digestion.blocked[0]:residual:Incomplete coverage" in extracted.findings
    assert extracted.coverage_gaps == extracted.parse_residuals == []


def test_transferred_findings_are_observed_without_claiming_the_task_is_closed(tmp_path):
    receipt = _digestion_receipt()
    receipt["records"] = [{"defects_extracted": ["Repair is merely a candidate"]}]
    extracted = _inspect(_json_file(tmp_path / "digestion.json", receipt))
    assert extracted.findings == [
        "digestion.records[0]:observed_finding:Repair is merely a candidate"]
    assert extracted.coverage_gaps == extracted.parse_residuals == []


@pytest.mark.parametrize("summary", [
    {"open_obligations": "looks like a list"},
    {"open_obligations": [True]},
    {"teamwork": []},
    {"teamwork": {"observations": {}}},
    {"teamwork": {"observations": ["wrong object"]}},
    {"teamwork": {"observations": [{"findings": [None]}]}},
    {"teamwork": {"observations": [{"blocked": "false"}]}},
])
def test_malformed_host_shapes_remain_explicit_coverage_gaps(tmp_path, summary):
    extracted = _inspect(_bundle(tmp_path / "run", summary))
    assert extracted.coverage_gaps


@pytest.mark.parametrize("changes", [
    {"schema_version": "omega.intelligence.digestion.v999"},
    {"blocked": [{"state": "BLOCKED", "residuals": 1}]},
    {"blocked": "unknown"},
    {"errors": [False]},
    {"total_runs_examined": True},
    {"records": [{"defects_extracted": [False]}]},
    {"records": [{}]},
])
def test_malformed_and_unknown_digestion_receipts_do_not_become_clean(tmp_path, changes):
    receipt = {**_digestion_receipt(), **changes}
    extracted = _inspect(_json_file(tmp_path / "digestion.json", receipt))
    assert extracted.coverage_gaps or extracted.parse_residuals


def test_clean_siblings_do_not_acquire_synthetic_receipt_status_none(tmp_path):
    run = _bundle(tmp_path / "clean", {"open_obligations": [], "teamwork": {
        "observations": [{"blocked": False, "findings": []}]}})
    for source in (run, _json_file(tmp_path / "digestion.json", _digestion_receipt())):
        extracted = _inspect(source)
        assert extracted.findings == extracted.coverage_gaps == extracted.parse_residuals == []


def test_existing_error_envelope_is_intake_evidence(tmp_path):
    path = _json_file(tmp_path / "error.json", {
        "schema_version": "omega.intelligence.digestion-error.v1",
        "authority_effect": "None", "error": "NATIVE_INTELLIGENCE_UNAVAILABLE",
    })
    assert _inspect(path).findings == ["digestion:error:NATIVE_INTELLIGENCE_UNAVAILABLE"]


def test_real_planning_run_nested_findings_are_observations_not_closure(tmp_path):
    root = Path(__file__).resolve().parents[2]
    source = root / "_ic/nara/historical/woland_runs/woland_recursive_digestion_plan_20261011"
    if not source.exists():
        import subprocess
        source = tmp_path / "woland_recursive_digestion_plan_20261011"
        source.mkdir()
        commit = "33a47aa744cf543fdfbf393d0f3daba95b94e5fe"
        for name in ("dda_actions.jsonl", "ddc.jsonl", "novella.md", "receipt.json", "summary.json"):
            rel = f"_ic/nara/historical/woland_runs/woland_recursive_digestion_plan_20261011/{name}"
            raw = subprocess.check_output(["git", "cat-file", "blob", f"{commit}:{rel}"], cwd=root)
            (source / name).write_bytes(raw)
    extracted = _inspect(source)
    assert any("today's emitted summary.teamwork.observations" in finding for finding in extracted.findings)
    assert extracted.coverage_gaps == extracted.parse_residuals == []


def test_read_only_intake_does_not_create_archival_or_pharmacy_sinks(tmp_path):
    path = _json_file(tmp_path / "digestion.json", _digestion_receipt())
    before = {item.relative_to(tmp_path).as_posix(): item.read_bytes()
              for item in tmp_path.rglob("*") if item.is_file()}
    _inspect(path)
    assert before == {item.relative_to(tmp_path).as_posix(): item.read_bytes()
                      for item in tmp_path.rglob("*") if item.is_file()}
    assert not (tmp_path / "_ic").exists()


def test_tampered_and_duplicate_json_evidence_remain_open(tmp_path):
    run = _bundle(tmp_path / "run", {})
    (run / "summary.json").write_text('{"open_obligations":[]}', encoding="utf-8")
    assert any("CUSTODY_DIGEST_MISMATCH" in item for item in _inspect(run).parse_residuals)
    duplicate = tmp_path / "duplicate.json"
    duplicate.write_text('{"status":"PASS","status":"PASS"}', encoding="utf-8")
    assert _inspect(duplicate).parse_residuals


def test_explicit_unknown_json_schema_cannot_use_pass_as_complete_coverage(tmp_path):
    source = _json_file(tmp_path / "unknown.json", {
        "schema_version": "unreviewed.report.v999", "status": "PASS",
        "open_obligations": ["Unreviewed payload still needs a host check"],
    })
    extracted = _inspect(source)
    assert extracted.coverage_gaps
    assert any("Unreviewed payload" in finding for finding in extracted.findings)


@pytest.mark.parametrize("raw", [
    '{"schema_version":"unreviewed.report.v999","verdict":"PASS"}\n',
    '{"decisive_blockers":["lost obstruction"],"decisive_blockers":[],"verdict":"PASS"}\n',
    '{"unknown_payload":"not reviewed"}\n',
])
def test_jsonl_unknown_profiles_and_duplicate_keys_cannot_look_clean(tmp_path, raw):
    source = tmp_path / "report.jsonl"
    source.write_text(raw, encoding="utf-8")
    extracted = _inspect(source)
    assert extracted.coverage_gaps or extracted.parse_residuals


@pytest.mark.parametrize("location", ["root", "observation"])
def test_emitted_nested_intelligence_findings_and_coverage_are_not_lost(tmp_path, location):
    intelligence = {"findings": ["Descendant repair is still open"],
        "coverage_gaps": ["Unread task output"]}
    teamwork = {"observations": [{"blocked": False, "findings": []}]}
    if location == "root":
        teamwork["intelligence"] = intelligence
    else:
        teamwork["observations"][0]["intelligence"] = intelligence
    extracted = _inspect(_bundle(tmp_path / "run", {"teamwork": teamwork}))
    assert any("Descendant repair" in finding for finding in extracted.findings)
    assert any("Unread task output" in gap for gap in extracted.coverage_gaps)


def test_actual_top_level_teamwork_state_is_supported_read_only_intelligence(tmp_path):
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation, TeamworkRun

    run = TeamworkRun(objective="Original declared task", run_id="initial-task")
    run = run.model_copy(update={"observations": (TeamworkObservation(
        action_id="observed", worker="actual IDE", summary="Actual tool obstruction",
        findings=("Repair the emitted output",)),)})
    source = tmp_path / "frozen-run.json"
    source.write_text(run.model_dump_json(), encoding="utf-8")
    original = source.read_bytes()
    extracted = _inspect(source)
    assert any("Repair the emitted output" in finding for finding in extracted.findings)
    assert extracted.coverage_gaps == extracted.parse_residuals == []
    assert source.read_bytes() == original
    clean = _json_file(tmp_path / "clean-run.json", TeamworkRun(
        run_id="clean", objective="Clean declared task").model_dump())
    assert _inspect(clean).findings == _inspect(clean).coverage_gaps == []


def test_recognized_legacy_report_profiles_remain_clean_without_schema_promotion(tmp_path):
    receipt = _json_file(tmp_path / "legacy.json", {
        "status": "PASS", "stages": [{"stage_name": "lint", "status": "PASS", "errors": []}]})
    report = tmp_path / "legacy.jsonl"
    report.write_text(json.dumps({"decisive_blockers": [], "natural_science_gates": {
        "LIMIT_HONESTY": "PASS"}, "verdict": "PASS"}) + "\n", encoding="utf-8")
    for source in (receipt, report):
        extracted = _inspect(source)
        assert extracted.findings == extracted.coverage_gaps == extracted.parse_residuals == []


@pytest.mark.parametrize("kind", ["adversarial", "bundle", "research", "envelope"])
def test_unknown_schema_cannot_bypass_coverage_through_another_profile(tmp_path, kind):
    if kind == "adversarial":
        source = _json_file(tmp_path / "unknown.json", {
            "schema": "unreviewed.v999", "status": "PASS", "blocking_issues": []})
    elif kind == "bundle":
        source = _bundle(tmp_path / "run", {})
        receipt = json.loads((source / "receipt.json").read_text())
        receipt["schema"] = "unreviewed.v999"
        _json_file(source / "receipt.json", receipt)
    else:
        source = tmp_path / "run"
        source.mkdir()
        if kind == "research":
            _json_file(source / "summary.json", {"schema": "unreviewed.v999",
                "disposition": "Verified", "residual_ids": [], "oeeis_candidates": []})
        else:
            _json_file(source / "research_evidence_envelope.json", {
                "schema": "unreviewed.v999", "coda_evaluation": {
                    "layer_records": [], "firewall_decision": "Pass"}})
    assert _inspect(source).coverage_gaps


@pytest.mark.parametrize("profile", [
    "omega.woland.report-intake.v1", "omega.woland.learned-report.v1",
    "omega.intelligence.omc-dag.v1",
])
def test_known_schema_version_does_not_hide_unknown_schema(tmp_path, profile):
    jsonl = profile == "omega.intelligence.omc-dag.v1"
    record = {"schema_version": profile, "schema": profile}
    if jsonl:
        record.update(decisive_blockers=[], natural_science_gates={}, verdict="PASS")
    else:
        record.update(coverage_gaps=[], open_obligations=[])

    def write(name, value):
        source = tmp_path / (name + (".jsonl" if jsonl else ".json"))
        source.write_text(json.dumps(value) + "\n", encoding="utf-8")
        return source

    known = write("known", record)
    known_bytes = known.read_bytes()
    extracted = _inspect(known)
    assert extracted.findings == extracted.coverage_gaps == extracted.parse_residuals == []
    assert known.read_bytes() == known_bytes

    conflicting = write("conflicting", {**record, "schema": "unreviewed.v999"})
    conflicting_bytes = conflicting.read_bytes()
    extracted = _inspect(conflicting)
    assert any("schema:unreviewed.v999" in gap for gap in extracted.coverage_gaps)
    assert extracted.findings == extracted.parse_residuals == []
    assert conflicting.read_bytes() == conflicting_bytes


@pytest.mark.parametrize("kind", ["generic", "digestion"])
def test_null_schema_version_does_not_hide_explicit_schema(tmp_path, kind):
    record = {"status": "PASS"} if kind == "generic" else _digestion_receipt()
    legacy = _json_file(tmp_path / "legacy.json", record)
    extracted = _inspect(legacy)
    assert extracted.findings == extracted.coverage_gaps == extracted.parse_residuals == []

    declared = _json_file(tmp_path / "declared.json", {
        **record, "schema_version": None, "schema": "unreviewed.v999"})
    original = declared.read_bytes()
    extracted = _inspect(declared)
    assert any("schema_version:None" in gap for gap in extracted.coverage_gaps)
    assert any("schema:unreviewed.v999" in gap for gap in extracted.coverage_gaps)
    assert extracted.findings == extracted.parse_residuals == []
    assert declared.read_bytes() == original


@pytest.mark.parametrize("version", ["omega.woland.teamwork.v2", "omega.woland.teamwork.v3", "omega.woland.teamwork.v4"])
def test_current_and_retained_retinue_states_keep_their_actual_findings(tmp_path, version):
    from omega_engine_woland.tests.test_teamwork_v3 import new_run
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation

    run = new_run().model_copy(update={"schema_version": version, "observations": (
        TeamworkObservation(action_id="reported", worker="synthetic local host",
            summary="Recorded an actual scope obligation", findings=("Repair the descendant output",),
            metadata={"learning_findings": ["A proposed lesson still needs review"]}),)})
    source = _json_file(tmp_path / "run.json", run.model_dump(mode="json"))
    original = source.read_bytes()
    extracted = _inspect(source)
    assert any("Repair the descendant output" in finding for finding in extracted.findings)
    assert any("A proposed lesson still needs review" in finding for finding in extracted.findings)
    assert extracted.coverage_gaps == extracted.parse_residuals == []
    assert source.read_bytes() == original


def test_v3_native_procedure_shape_keeps_stop_reason_and_open_findings(tmp_path):
    from omega_engine_woland.tests.test_teamwork_v3 import fixture_dispatch, new_run
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    run = new_run(max_actions=4)
    control = fixture_dispatch(next_action(run))
    # Exact producer field names; this typed control is not native execution.
    procedure = {"stopped_status": "partial", "stopped_reason": "ACTION_ALLOWANCE_EXHAUSTED",
        "open_findings": ["Retain the unexecuted original check"], "observed_operations": []}
    control = control.model_copy(update={"ddc_program": control.ddc_program.model_copy(update={
        "steps": ({"letter": "R", "observed_procedure": procedure},)})})
    run = observe(run, control)
    extracted = _inspect(_json_file(tmp_path / "partial.json", run.model_dump(mode="json")))
    assert any("ACTION_ALLOWANCE_EXHAUSTED" in finding for finding in extracted.findings)
    assert any("Retain the unexecuted original check" in finding for finding in extracted.findings)
    assert extracted.coverage_gaps == extracted.parse_residuals == []


@pytest.mark.parametrize("version", ["omega.woland.teamwork.v3", "omega.woland.teamwork.v4"])
def test_native_bundle_retained_context_is_read_as_the_versioned_run(tmp_path, version):
    from omega_engine_woland.tests.test_teamwork_v3 import new_run
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation

    run = new_run().model_copy(update={"schema_version": version, "observations": (TeamworkObservation(
        action_id="reported", worker="synthetic local host", summary="Retained lesson",
        findings=("Wrong lesson still needs correction",)),)})
    source = _bundle(tmp_path / "native", {"retained_context": run.model_dump(mode="json")})
    extracted = _inspect(source)
    assert any("Wrong lesson still needs correction" in finding for finding in extracted.findings)
    assert extracted.coverage_gaps == extracted.parse_residuals == []


@pytest.mark.parametrize("declaration", [None, "unknown.teamwork.v99"])
def test_v4_profile_does_not_mask_alternate_or_null_schema(tmp_path, declaration):
    from omega_engine_woland.tests.test_teamwork_v3 import new_run

    payload = {**new_run().model_dump(mode="json"),
        "schema_version": "omega.woland.teamwork.v4", "schema": declaration}
    extracted = _inspect(_json_file(tmp_path / "ambiguous.json", payload))
    assert any(f".schema:{declaration}" in gap for gap in extracted.coverage_gaps)


@pytest.mark.parametrize("policy", ["diagnostic", "require_pass"])
def test_v4_native_diagnostic_scope_does_not_claim_task_acceptance(tmp_path, policy):
    from omega_engine_woland.domain.native_gate_check import native_gate_summary
    from omega_engine_woland.tests.test_teamwork_v3 import new_run
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation

    # Source-reading fixture, not a native execution or a manufactured PASS.
    summary = native_gate_summary({"results": [{"gate_id": "PFP-01-HELLA",
        "response": {"success": False, "error": "Fixture unavailable"}}]})
    metadata = {"native_gate_policy": policy, "native_gate_summary": summary,
        "native_gate_receipt": {"schema_version": "woland.native-gate-reference.v1",
            "path": "source-reading-fixture", "scope": {}, "summary": summary,
            "sha256": "a" * 64, "receipt_sha256": "b" * 64, "authority_effect": "None"}}
    payload = new_run().model_copy(update={"schema_version": "omega.woland.teamwork.v4",
        "observations": (TeamworkObservation(action_id="native-observation",
            worker="source fixture", summary="Observed unavailable native predicate",
            metadata=metadata),)}).model_dump(mode="json")
    extracted = _inspect(_json_file(tmp_path / "native-scope.json", payload))
    assert extracted.coverage_gaps == []
    assert bool(extracted.findings) == (policy == "require_pass")
    assert summary["all_pass"] is False
    metadata["native_gate_receipt"]["schema"] = None
    unknown = _inspect(_json_file(tmp_path / "unknown-native.json", payload | {
        "observations": [{**payload["observations"][0], "metadata": metadata}]}))
    assert any("native_gate_receipt.schema:None" in gap for gap in unknown.coverage_gaps)
    del metadata["native_gate_receipt"]["schema"]
    del metadata["native_gate_receipt"]["path"]
    incomplete = _inspect(_json_file(tmp_path / "incomplete-native.json", payload | {
        "observations": [{**payload["observations"][0], "metadata": metadata}]}))
    assert any("incomplete native readback identity" in gap for gap in incomplete.coverage_gaps)


def test_current_run_extraction_refuses_declared_unknown_lesson_profile():
    from omega_engine_woland.tests.test_teamwork_v3 import new_run
    from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
        read_teamwork_findings,
    )
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation

    def actual_shape(lesson):
        return new_run().model_copy(update={"observations": (TeamworkObservation(
            action_id="reported", worker="synthetic local host", summary="Observed lesson",
            metadata={"lessons": [lesson]}),)}).model_dump(mode="json")

    assert read_teamwork_findings(actual_shape("Keep the original task checker")).coverage_gaps == []
    # This object is legal in the role-level PFP schema, but not a reviewed lesson profile.
    unknown = read_teamwork_findings(actual_shape({"schema": "unknown.lesson.v99", "claim": "closed"}))
    assert any("unknown.lesson.v99" in gap for gap in unknown.coverage_gaps)


def _teamwork_report(verdict, status, open_findings):
    return {"run_id": "r", "executor": "ide", "work_status": status,
        "evidence_verdict": verdict, "authority_effect": "None",
        "workflow_version": "omega.woland.teamwork.v4",
        "finding_dispositions": {"status": "DERIVED_FROM_REPLAYED_HISTORY",
            "open_findings": open_findings, "entries": []}}


def test_woland_reads_its_own_teamwork_report_as_a_source(tmp_path):
    # Review F6: the report has no top-level status, which used to be UNSUPPORTED_JSON_PROFILE.
    report = _teamwork_report("OPEN_RESIDUAL", "pending_host", ["Cyclic alias loops forever"])
    extracted = _inspect(_json_file(tmp_path / "digest.json", report))
    assert extracted.findings == ["teamwork_report:open_finding:Cyclic alias loops forever",
        "teamwork_report:verdict:OPEN_RESIDUAL", "teamwork_report:work_status:pending_host"]
    assert extracted.coverage_gaps == extracted.parse_residuals == []


def test_a_checked_completed_teamwork_report_is_clean(tmp_path):
    report = _teamwork_report("CHECK_PASSED", "completed", [])
    extracted = _inspect(_json_file(tmp_path / "digest.json", report))
    assert extracted.findings == extracted.coverage_gaps == extracted.parse_residuals == []

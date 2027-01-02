"""Real report shapes survive intake and reach the next shared worker."""
import json
import sys

import pytest

from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import read_run_findings


def write(path, value):
    path.write_text(json.dumps(value), encoding="utf-8")
    return path


def lesson(source="report.json", kind="anti_skill"):
    return {
        "source_path": source, "source_revision": "revision", "failed_claim": "The route is ready",
        "counterexample": "Missing corner coverage", "cause": "Only centers checked",
        "correction": "Check every assigned corner before accepting coverage",
        "verification": "Proposed; replay corner_probe.py before admission",
        "applicability": "Finite geometric coverage", "exceptions": "Not a global nonexistence proof",
        "evidence_excerpt": "Missing corner coverage", "kind": kind,
        "target_path": "omega_engine_epistemic_immune_system/antiskills/corner-coverage.json",
        "artifact_content": '{"status":"CANDIDATE","invariant":"check all corners"}',
    }


def test_falser_and_gate_details_are_not_collapsed_to_status_none(tmp_path):
    falser = write(tmp_path / "falser.json", {
        "verdict": "needs_repair", "top_blocking_objections": [{
            "claim_or_issue": "Missing corner coverage", "severity": "high",
            "cheap_test": "Run corner_probe.py", "how_it_could_fail": "Corners escape the ball"}],
        "must_not_silently_inherit": ["Do not inherit full coverage"],
        "unresolved_objections": ["Need a checked enclosure"],
    })
    gate = write(tmp_path / "gate.json", {"should_decompose": False,
        "feasibility_verdict": "obligation_decomposition_only", "blocking_issues": ["Missing replay"]})
    first, second = read_run_findings(falser, native_support=DefaultNativeOperationPort()), read_run_findings(gate, native_support=DefaultNativeOperationPort())
    assert any("Run corner_probe.py" in item for item in first.findings)
    assert any("Do not inherit full coverage" in item for item in first.findings)
    assert any("Missing replay" in item for item in second.findings)
    assert all("receipt_status:None" not in item for item in first.findings + second.findings)
    assert not first.coverage_gaps and not second.coverage_gaps


def test_markdown_pass_does_not_erase_a_recorded_veto(tmp_path):
    path = tmp_path / "GATE_STATUS.md"
    path.write_text("Verdict: PASS\n| challenger | **REQUEST_CHANGES** | missing bytes |\n"
                    "Gate Result: **FAIL**\n", encoding="utf-8")
    extracted = read_run_findings(path, native_support=DefaultNativeOperationPort())
    assert any("REQUEST_CHANGES" in item for item in extracted.findings)
    assert any("FAIL" in item for item in extracted.findings)


def test_intake_lesson_and_next_worker_share_source_bindings(tmp_path, capsys):
    from omega_engine_woland.infrastructure.report_learning_host import (
        intake_reports,
        learn_from_reports,
    )

    source = write(tmp_path / "report.json", {"verdict": "needs_repair",
        "unresolved_objections": ["Missing corner coverage"]})
    intake = intake_reports(tmp_path, [source], revision="revision")
    learned = learn_from_reports(tmp_path, intake, [lesson()])
    assert learned["status"] == "CANDIDATE"
    assert learned["proposals"][0]["target_path"] == lesson()["target_path"]
    assert learned["episode"]["corrections"] == (lesson()["correction"],)
    assert "Missing corner coverage" in learned["next_worker_brief"]
    assert "Not a global nonexistence proof" in learned["next_worker_brief"]
    packet = write(tmp_path / "learned.json", learned)
    state = tmp_path / "task.json"
    checker = tmp_path / "corner_probe.py"
    checker.write_text("raise SystemExit(1)\n", encoding="utf-8")
    assert main(["teamwork", "start", "--objective", "Repair coverage", "--brief", str(packet),
                 "--repo-root", str(tmp_path), "--state", str(state),
                 "--checker-id", "report.coverage.fixture.v1", "--checker-source", str(checker),
                 "--forge-organization", "off", "--check-command", sys.executable, str(checker)]) == 0
    action = json.loads(capsys.readouterr().out)["next_action"]
    assert "Check every assigned corner" in action["objective"]
    assert "Proposed; replay" in action["objective"]
    source.write_text("changed", encoding="utf-8")
    with pytest.raises(ValueError, match="SOURCE_CHANGED"):
        learn_from_reports(tmp_path, intake, [lesson()])


def test_antibody_requires_a_real_prompt_or_fixture_binding(tmp_path):
    from omega_engine_woland.infrastructure.report_learning_host import (
        intake_reports,
        learn_from_reports,
    )

    source = write(tmp_path / "report.json", {"verdict": "needs_repair",
        "unresolved_objections": ["Missing corner coverage"]})
    intake = intake_reports(tmp_path, [source], revision="revision")
    candidate = {**lesson(kind="antibody"), "target_path": "omega_engine_epistemic_immune_system/antibodies/corner.json"}
    with pytest.raises(ValueError, match="ANTIBODY_BINDING_REQUIRED"):
        learn_from_reports(tmp_path, intake, [candidate])
    prompt = tmp_path / "prompt.md"
    prompt.write_text("Check all assigned corners", encoding="utf-8")
    learned = learn_from_reports(tmp_path, intake, [{**candidate, "binding_path": "prompt.md"}])
    assert learned["lessons"][0]["binding_sha256"]
    assert learned["status"] == "CANDIDATE"
    assert not (tmp_path / ".agents").exists()
    packet = write(tmp_path / "learned.json", learned)
    from omega_engine_woland.infrastructure.report_learning_host import load_worker_brief

    prompt.write_text("Changed prompt", encoding="utf-8")
    with pytest.raises(ValueError, match="ANTIBODY_BINDING_CHANGED"):
        load_worker_brief(tmp_path, packet)


def test_unreadable_source_and_unmatched_excerpt_remain_explicit(tmp_path):
    from omega_engine_woland.infrastructure.report_learning_host import (
        intake_reports,
        learn_from_reports,
    )

    source = tmp_path / "notes.txt"
    source.write_text("A useful note", encoding="utf-8")
    binary = tmp_path / "image.png"
    binary.write_bytes(b"\x89PNG\xff")
    intake = intake_reports(tmp_path, [source, binary], revision="revision")
    assert intake["coverage_gaps"]
    with pytest.raises(ValueError, match="EXCERPT_NOT_IN_SOURCE"):
        learn_from_reports(tmp_path, intake, [lesson("notes.txt")])


def test_next_brief_retains_objections_not_selected_as_lessons(tmp_path):
    from omega_engine_woland.infrastructure.report_learning_host import (
        intake_reports,
        learn_from_reports,
    )

    source = write(tmp_path / "report.json", {"verdict": "needs_repair",
        "unresolved_objections": ["Missing corner coverage", "Missing independent replay"]})
    learned = learn_from_reports(tmp_path, intake_reports(tmp_path, [source], revision="revision"), [lesson()])
    assert "Missing independent replay" in learned["next_worker_brief"]


def test_candidate_cannot_escape_its_kind_directory(tmp_path):
    from omega_engine_woland.infrastructure.report_learning_host import (
        intake_reports,
        learn_from_reports,
    )

    source = write(tmp_path / "report.json", {"unresolved_objections": ["Missing corner coverage"]})
    intake = intake_reports(tmp_path, [source], revision="revision")
    candidate = {**lesson(), "target_path": "omega_engine_epistemic_immune_system/antiskills/../skills/rogue/SKILL.md"}
    with pytest.raises(ValueError, match="CANDIDATE_TARGET_KIND_MISMATCH"):
        learn_from_reports(tmp_path, intake, [candidate])


def test_cli_refuses_non_object_intake_and_brief(tmp_path, capsys):
    invalid = write(tmp_path / "invalid.json", [])
    for arguments in (
        ["learn", "--intake", str(invalid), "--lessons", str(invalid), "--output", str(tmp_path / "out.json")],
        ["start", "--objective", "Repair", "--brief", str(invalid), "--state", str(tmp_path / "state.json")],
    ):
        assert main(["teamwork", *arguments, "--repo-root", str(tmp_path)]) == 2
        assert json.loads(capsys.readouterr().out)["status"] == "REFUSED"


def test_cli_intake_and_learn_preserve_sources_and_write_new_outputs(tmp_path, capsys):
    source = write(tmp_path / "report.json", {"verdict": "needs_repair",
        "unresolved_objections": ["Missing corner coverage"]})
    before = source.read_bytes()
    intake, lessons, learned = (tmp_path / name for name in ("intake.json", "lessons.json", "learned.json"))
    assert main(["teamwork", "intake", "--repo-root", str(tmp_path), "--source", str(source),
                 "--revision", "revision", "--output", str(intake)]) == 0
    capsys.readouterr()
    write(lessons, [lesson()])
    assert main(["teamwork", "learn", "--repo-root", str(tmp_path), "--intake", str(intake),
                 "--lessons", str(lessons), "--output", str(learned)]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "CANDIDATE"
    assert source.read_bytes() == before
    assert main(["teamwork", "learn", "--repo-root", str(tmp_path), "--intake", str(intake),
                 "--lessons", str(lessons), "--output", str(learned)]) == 2
    assert source.read_bytes() == before

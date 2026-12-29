"""CM33(d) regression tests for nested Lean 4 comment stripping and scanning."""

from __future__ import annotations

from pathlib import Path

from omega_engine.moscow.operads.anti_pattern_hunter import run_hunter, scan_file, strip_lean_comments_by_line


REPO_ROOT = Path(__file__).resolve().parents[4]


def _scan_text(tmp_path: Path, name: str, text: str):
    p = tmp_path / name
    p.write_text(text, encoding="utf-8")
    return scan_file(p, tmp_path)


def test_single_line_nested_block_comment_no_false_positive(tmp_path: Path) -> None:
    findings = _scan_text(tmp_path, "nested.lean", "/- /- -/ sorry -/\ntheorem ok : True := trivial\n")
    assert findings == []


def test_multiline_nested_block_comment_no_false_positive(tmp_path: Path) -> None:
    src = (
        "/- outer open\n"
        "  /- inner open\n"
        "  inner close -/\n"
        "  sorry still inside outer comment\n"
        "outer close -/\n"
        "theorem ok : True := trivial\n"
    )
    findings = _scan_text(tmp_path, "multi.lean", src)
    assert findings == []


def test_real_sorry_after_nested_comments_is_detected(tmp_path: Path) -> None:
    src = "/- /- -/ -/\ntheorem bad : True := sorry\n"
    findings = _scan_text(tmp_path, "real.lean", src)
    assert len(findings) == 1
    assert findings[0].pattern_id == "AP_LN_001"
    assert findings[0].line_number == 2


def test_string_literal_markers_do_not_corrupt_comment_depth(tmp_path: Path) -> None:
    src = (
        'def s1 : String := "/-"\n'
        'def s2 : String := "sorry"\n'
        'def s3 : String := "escaped \\" /- quote"\n'
        "theorem bad : True := sorry\n"
    )
    findings = _scan_text(tmp_path, "strings.lean", src)
    assert len(findings) == 1
    assert findings[0].line_number == 4


def test_line_comment_does_not_open_block_comment(tmp_path: Path) -> None:
    src = "-- /-\ntheorem bad : True := sorry\n"
    findings = _scan_text(tmp_path, "line_comment.lean", src)
    assert len(findings) == 1
    assert findings[0].line_number == 2


def test_adjacent_inline_block_comment_separates_tokens(tmp_path: Path) -> None:
    src = "theorem bad : True :=/- note -/sorry\n"
    stripped = strip_lean_comments_by_line(src.splitlines())
    assert "sorry" in stripped[0].split()
    findings = _scan_text(tmp_path, "adjacent.lean", src)
    assert len(findings) == 1
    assert findings[0].line_number == 1


def test_real_anomalon_core_and_acquisition_have_zero_findings() -> None:
    anomalon_dir = (
        REPO_ROOT
        / "experiments"
        / ".0_project_anomalon_codename_woland"
        / "anomalon_v000"
        / "lean"
        / "AnomalonV000"
    )
    receipt = run_hunter([anomalon_dir / "Core.lean", anomalon_dir / "Acquisition.lean"], REPO_ROOT)
    assert receipt.authority_effect == "None"
    assert receipt.scanned_files_count == 2
    assert receipt.findings == []
    assert receipt.status == "PASS"



def test_registered_hunter_reads_same_nested_comments(tmp_path: Path) -> None:
    from importlib import import_module

    hunter = import_module(
        "omega_engine.moscow.operads.skills.auto-code-anti-pattern-hunter.scripts.hunt_antipatterns_support"
    )
    p = tmp_path / "nested.lean"
    p.write_text('/- /- -/ sorry -/\n/- /- -/\nsorry -/ theorem bad : True := by sorry\n')
    findings = hunter.scan_file(p, tmp_path)
    assert [(f.line_number, f.pattern_id) for f in findings] == [(3, "AP_LN_001")]
    assert [f.line_number for f in scan_file(p, tmp_path)] == [3]

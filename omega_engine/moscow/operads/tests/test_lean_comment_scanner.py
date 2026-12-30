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


def test_raw_string_backslash_does_not_hide_later_sorry(tmp_path: Path) -> None:
    """Lean 4.35.0 reports `sorry` on lines 2 and 4 of this file."""
    src = (
        'def s : String := r"\\"\n'
        "theorem bad : False := sorry\n"
        'def u : String := r#"a " /- b"#\n'
        "theorem bad2 : False := sorry\n"
    )
    findings = _scan_text(tmp_path, "raw.lean", src)
    assert [f.line_number for f in findings] == [2, 4]


def test_raw_string_content_and_plain_identifiers_stay_clean(tmp_path: Path) -> None:
    src = (
        'def s : String := r"sorry"\n'
        'def m : String := r#"sorry\n'
        '  "sorry" still raw"#\n'
        "def r (r : Nat) : Nat := r\n"
        "theorem ok : True := trivial\n"
    )
    assert _scan_text(tmp_path, "raw_ok.lean", src) == []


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
        / "atlas"
        / "000-ANOMALON"
        / "lean4"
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


def test_char_literal_double_quote_does_not_hide_sorry(tmp_path: Path) -> None:
    src = "def q : Char := '\"'\ntheorem bad : True := sorry\n"
    findings = _scan_text(tmp_path, "char_lit.lean", src)
    assert [(f.line_number, f.pattern_id) for f in findings] == [(2, "AP_LN_001")]


def test_ident_prime_does_not_start_char_literal(tmp_path: Path) -> None:
    src = "def x' := '\"' -- note\ntheorem bad : True := sorry\n"
    findings = _scan_text(tmp_path, "prime.lean", src)
    assert [(f.line_number, f.pattern_id) for f in findings] == [(2, "AP_LN_001")]


def test_registered_hunter_flags_windows_and_posix_host_paths(tmp_path: Path) -> None:
    from importlib import import_module

    hunter = import_module(
        "omega_engine.moscow.operads.skills.auto-code-anti-pattern-hunter.scripts.hunt_antipatterns_support"
    )
    bad = tmp_path / "paths.py"
    bad.write_text(
        'WIN = "C:/Users/alice/project"\n'
        'MAC = "/Users/alice/project/file.py"\n'
        'LNX = "/home/bob/work/app.py"\n'
        'URL = "https://example.com/home/bob/page"\n'
        'REL = "omega_engine/moscow/operads"\n',
        encoding="utf-8",
    )
    findings = [f for f in hunter.scan_file(bad, tmp_path) if f.pattern_id == "AP_PY_006"]
    assert [f.line_number for f in findings] == [1, 2, 3]


def test_registered_hunter_healthy_certifications_truthful(tmp_path: Path) -> None:
    from importlib import import_module

    hunter = import_module(
        "omega_engine.moscow.operads.skills.auto-code-anti-pattern-hunter.scripts.hunt_antipatterns_support"
    )
    clean_lean = tmp_path / "clean.lean"
    clean_lean.write_text("theorem ok : True := trivial\n", encoding="utf-8")
    clean_receipt = hunter.run_hunter([clean_lean], tmp_path)
    assert clean_receipt.status == "PASS"
    assert clean_receipt.healthy_certifications == [
        {
            "language": "lean4",
            "checked_pattern_id": "AP_LN_001",
            "dual_pattern": "HP_LN_001_zero_sorry_axiom_allowlist",
            "scanned_files_count": 1,
        }
    ]
    dirty_lean = tmp_path / "dirty.lean"
    dirty_lean.write_text("theorem bad : True := sorry\n", encoding="utf-8")
    dirty_receipt = hunter.run_hunter([dirty_lean], tmp_path)
    assert dirty_receipt.status == "FINDINGS"
    assert dirty_receipt.healthy_certifications == []


def test_code_in_interpolation_holes_is_kept() -> None:
    kept = [
        's!"{(show Nat from sorry)}"',
        's!"a } {f {x := 1} sorry} b"',
        's!"{s!"{sorry}"}"',
        's!"{"}"} {sorry}"',
        "s!\"{'}'} {sorry}\"",
        's!"{1 /- } -/ + sorry}"',
        'throwError "x {sorry}"',
        'throwErrorAt stx "x {sorry}"',
        'trace[Meta.debug] "x {sorry}"',
        'dbg_trace "x {sorry}"',
        'println! "x {sorry}"',
        's!"{1}" ++ sorry',
        's!"x {\n  sorry\n}"',
    ]
    for text in kept:
        assert "sorry" in "\n".join(strip_lean_comments_by_line(text.split("\n"))), text


def test_interpolated_string_text_is_blanked() -> None:
    for text in (
        '"{sorry}"',
        's!"sorry {1} sorry"',
        's!"\\{sorry}"',
        's!"{1 /- sorry -/}"',
        's!"{"sorry"}"',
        's!"{1}" ++ "{sorry}"',
        'r"{sorry}"',
        'f "{sorry}"',
    ):
        assert "sorry" not in "".join(strip_lean_comments_by_line([text])), text


def test_hunter_reports_sorry_in_interpolation_hole(tmp_path: Path) -> None:
    findings = _scan_text(tmp_path, "hole.lean", 'def hidden : String := s!"{(show Nat from sorry)}"\n')
    assert [f.pattern_id for f in findings] == ["AP_LN_001"]

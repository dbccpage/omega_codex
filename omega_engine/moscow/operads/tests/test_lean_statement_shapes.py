"""Regression cases for AP_LN_005 to AP_LN_008, each with a benign twin."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[4]
SCRIPTS = REPO / "omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts"
AUDITOR = SCRIPTS / "lean4_anti_pattern_auditor.py"
CENSUS = SCRIPTS / "StatementCensus.lean"

FLAGGED = """
theorem two_proofs_agree (p : Prop) (a b : p) : a = b := rfl
theorem positive_iff (n : Nat) (h : 0 < n) : n ≠ 0 := by omega
theorem nothing_decides (P : Nat → Prop) (h : False) :
    ¬ ∃ d : Nat → Bool, ∀ n, d n = true ↔ P n := h.elim
"""

BENIGN = """
theorem two_numbers_agree (a b : Nat) (h : a = b) : b = a := h.symm
theorem nonzero_iff (n : Nat) : 0 < n ↔ n ≠ 0 := by omega
theorem class_does_not_decide (P : Nat → Prop) (C : (Nat → Bool) → Prop) (h : ∀ d, ¬ C d) :
    ¬ ∃ d : Nat → Bool, C d ∧ ∀ n, d n = true ↔ P n := fun ⟨d, hd, _⟩ => h d hd
"""


def _audit(package: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(AUDITOR), "--path", str(package), "--package", str(package), "--check"],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )


def _package(root: Path) -> Path:
    (root / "lakefile.toml").write_text(
        'name = "p"\n[[lean_lib]]\nname = "Main"\n', encoding="utf-8")
    (root / "Main.lean").write_text("import Used\n", encoding="utf-8")
    (root / "Used.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
    return root


def test_unbuilt_file_is_reported(tmp_path: Path) -> None:
    package = _package(tmp_path)
    assert _audit(package).returncode == 0
    (package / "Main.lean").write_text("import Used\n/- import Orphan -/\n", encoding="utf-8")
    (package / "Orphan.lean").write_text("theorem o : True := trivial\n", encoding="utf-8")
    result = _audit(package)
    assert result.returncode == 1
    assert "AP_LN_005" in result.stdout and "Orphan.lean" in result.stdout


def test_child_package_and_listed_fragment_are_not_reported(tmp_path: Path) -> None:
    package = _package(tmp_path)
    (package / "Orphan.lean").write_text("theorem o : True := trivial\n", encoding="utf-8")
    (package / "Fragment.lean").write_text("theorem lost : True := trivial\n", encoding="utf-8")
    (package / "child").mkdir()
    (package / "child" / "lakefile.toml").write_text(
        'name = "c"\n[[lean_lib]]\nname = "Child"\nsrcDir = ".."\nroots = ["Orphan"]\n', encoding="utf-8")
    (package / "README.md").write_text("# P\n\nFragment.lean is fine.\n", encoding="utf-8")
    assert "Fragment.lean" in _audit(package).stdout
    (package / "README.md").write_text("# P\n\n## Not built\n\nFragment.lean: lost.\n", encoding="utf-8")
    assert _audit(package).returncode == 0


def test_sorry_after_nested_comment_is_reported(tmp_path: Path) -> None:
    source = tmp_path / "A.lean"
    source.write_text('/- a /- b -/ sorry -/\ndef s := "/-"\ntheorem t : 1 = 2 := sorry\n', encoding="utf-8")
    command = [sys.executable, str(AUDITOR), "--path", str(source), "--check"]
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", check=False)
    assert result.returncode == 1 and "findings: 1" in result.stdout


@pytest.mark.skipif(shutil.which("lean") is None, reason="needs a Lean toolchain")
def test_census_flags_each_shape(tmp_path: Path) -> None:
    results = {}
    for name, text in (("Flagged", FLAGGED), ("Benign", BENIGN)):
        source = tmp_path / f"{name}.lean"
        source.write_text(text, encoding="utf-8")
        subprocess.run(["lean", "-R", str(tmp_path), "-o", str(source.with_suffix(".olean")), str(source)],
                       check=True, cwd=tmp_path)
        results[name] = subprocess.run(
            ["lean", "--run", str(CENSUS), name], capture_output=True, text=True, encoding="utf-8",
            check=False, env={**os.environ, "LEAN_PATH": str(tmp_path)})
    assert results["Flagged"].returncode == 1, results["Flagged"].stderr
    for pattern in ("AP_LN_006", "AP_LN_007", "AP_LN_008"):
        assert results["Flagged"].stdout.count(pattern) == 1
    assert results["Benign"].returncode == 0, results["Benign"].stdout + results["Benign"].stderr

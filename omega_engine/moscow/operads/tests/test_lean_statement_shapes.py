"""Regression cases for AP_LN_005 to AP_LN_008, each with a benign twin."""

from __future__ import annotations

import json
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
theorem nothing_decides_a_relation (P : Nat → Nat → Prop) (h : False) :
    ¬ ∃ d : Nat → Nat → Bool, ∀ m n, P m n ↔ d n m = false := h.elim
"""

BENIGN = """
theorem two_numbers_agree (a b : Nat) (h : a = b) : b = a := h.symm
theorem nonzero_iff (n : Nat) : 0 < n ↔ n ≠ 0 := by omega
theorem class_does_not_decide (P : Nat → Prop) (C : (Nat → Bool) → Prop) (h : ∀ d, ¬ C d) :
    ¬ ∃ d : Nat → Bool, C d ∧ ∀ n, d n = true ↔ P n := fun ⟨d, hd, _⟩ => h d hd
theorem fixed_input : ¬ ∃ d : Bool → Bool, ∀ x : Bool, d false = true ↔ x = true := fun ⟨_, h⟩ =>
  absurd ((h false).mp ((h true).mpr rfl)) (by decide)
theorem denies_itself : ¬ ∃ d : Nat → Bool, ∀ n, d n = true ↔ d n = false := fun ⟨d, h⟩ => by
  have := h 0; cases e : d 0 <;> simp [e] at this
theorem unseen_input : ¬ ∃ d : Bool → Bool, ∀ x y : Bool, d x = true ↔ y = true := fun ⟨_, h⟩ =>
  absurd ((h true false).mp ((h true true).mpr rfl)) (by decide)
theorem repeated_input : ¬ ∃ d : Bool → Bool → Bool, ∀ x y : Bool, d x x = true ↔ y = true := fun ⟨_, h⟩ =>
  absurd ((h true false).mp ((h true true).mpr rfl)) (by decide)
theorem merged_input : ¬ ∃ d : Nat → Bool, ∀ x : Bool, d (x.toNat * 0) = true ↔ x = true := fun ⟨_, h⟩ =>
  absurd ((h false).mp ((h true).mpr rfl)) (by decide)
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


LIBRARIES = {
    "": ["Main"],
    'roots = ["Main"]\nglobs = ["Actual"]': ["Actual"],
    'roots = ["Other"]': ["Other"],
    'globs = ["Main.*"]': ["Main", "Main/A", "Main/Deep/B"],
    'globs = "Main.+"': ["Main/A", "Main/Deep/B"],
    'globs = ["Actual", "Main.Deep.+"]': ["Actual", "Main/Deep/B"],
}
MODULES = ["Main", "Actual", "Other", "Main/A", "Main/Deep/B"]


def _library(root: Path, fields: str) -> Path:
    (root / "Main/Deep").mkdir(parents=True)
    for module in MODULES:
        (root / f"{module}.lean").write_text(f"def {module.replace('/', '_')} := 1\n", encoding="utf-8")
    (root / "lakefile.toml").write_text(f'name = "p"\n[[lean_lib]]\nname = "Main"\n{fields}\n', encoding="utf-8")
    return root


@pytest.mark.parametrize("fields", LIBRARIES)
def test_roots_and_globs_follow_lake(tmp_path: Path, fields: str) -> None:
    receipt = tmp_path / "receipt.json"
    package = _library(tmp_path / "p", fields)
    subprocess.run([sys.executable, str(AUDITOR), "--path", str(package), "--package", str(package),
                    "--report-out", str(receipt)], check=True, capture_output=True)
    reported = {Path(f["file"]).stem for f in json.loads(receipt.read_text(encoding="utf-8"))["findings"]}
    assert reported == {"Main", "Actual", "Other"} - set(LIBRARIES[fields])


@pytest.mark.skipif(shutil.which("lake") is None, reason="needs a Lean toolchain")
@pytest.mark.parametrize("fields", LIBRARIES)
def test_expected_modules_are_the_ones_lake_builds(tmp_path: Path, fields: str) -> None:
    subprocess.run(["lake", "build", "Main"], check=True, cwd=_library(tmp_path, fields), capture_output=True)
    built = tmp_path / ".lake/build/lib/lean"
    assert {p.relative_to(built).with_suffix("").as_posix() for p in built.rglob("*.olean")} == set(LIBRARIES[fields])


def test_sorry_in_an_interpolation_hole_is_reported(tmp_path: Path) -> None:
    source = tmp_path / "A.lean"
    source.write_text('def hidden : String := s!"{(show Nat from sorry)}"\n', encoding="utf-8")
    command = [sys.executable, str(AUDITOR), "--path", str(source), "--check"]
    assert subprocess.run(command, capture_output=True, check=False).returncode == 1
    source.write_text('def shown : String := s!"\\{sorry} sorry {1}" ++ "{sorry}"\n', encoding="utf-8")
    assert subprocess.run(command, capture_output=True, check=False).returncode == 0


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
    for pattern, count in (("AP_LN_006", 1), ("AP_LN_007", 1), ("AP_LN_008", 2)):
        assert results["Flagged"].stdout.count(pattern) == count
    assert results["Benign"].returncode == 0, results["Benign"].stdout + results["Benign"].stderr

"""Statement mutations of SignatureCensus that must fail to compile.

Each mutation changes a criterion, a count, a witness table, a predicate together with its
decided reading, or a bound, so that the statement becomes false. A mutation that still
compiles means the theorem did not carry the content it claims. Each mutation also names
the declaration where the first error must appear: for most mutants this is a decided
statement (`retention_witness_check`, `functional_witness_check`, a count), so the failure
is the refutation itself and not a broken proof. Gated like the other real-Lean mutation
tests. The module imports FunctionalClassification; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/SignatureCensus.lean"

RW = "retention_witness_check"
FW = "functional_witness_check"

# label -> (expected declaration of the first error, [(old, new), ...])
MUTATIONS = {
    "M1_singleton_may_be_active": (RW, [
        ("b.V && b.O && !b.T && b.K && !b.A", "b.V && b.O && !b.T && b.K")]),
    "M2_drop_observable_forces_minimal": (RW, [
        ("!(b.O && !b.T && !b.K) && (b.A", "(b.A")]),
    "M3_inactive_minimal_iff_observable_only": (RW, [
        ("(b.K == (b.O && !b.T))", "(b.K == b.O)")]),
    "M4_retention_count_18": ("retention_count", [
        ("(allRSigs.filter rcrit).length = 19", "(allRSigs.filter rcrit).length = 18")]),
    "M5_functional_drop_stability_inheritance": (FW, [
        ("(b.B || b.F) && !(b.F && b.P && !b.S)", "(b.B || b.F)")]),
    "M6_functional_linked_needs_blind_spot": ("fcrit_of_constraints", [
        ("(b.B || b.F) && !(b.F && b.P && !b.S)", "b.B && !(b.F && b.P && !b.S)")]),
    "M7_functional_count_21": ("functional_count", [
        ("(allFSigs.filter fcrit).length = 20", "(allFSigs.filter fcrit).length = 21")]),
    "M8_saturating_step_is_identity": (RW, [
        ("else if K then min (x + 1) (n - 1)", "else if K then min x (n - 1)")]),
    "M9_functional_table_entry_wrong": (FW, [
        ("| true, true, false, true => ([0, 0, 0], [2, 2, 2])",
         "| true, true, false, true => ([0, 0, 1], [2, 2, 2])")]),
    "M10_retention_witness_three_states": (RW, [
        ("(rwit ⟨N, V, O, T, K, A⟩).n ≤ 4 := by", "(rwit ⟨N, V, O, T, K, A⟩).n ≤ 3 := by")]),
    "M11_functional_witness_two_states": (FW, [
        ("(fwit ⟨F, P, S, C, B⟩).n ≤ 3 := by", "(fwit ⟨F, P, S, C, B⟩).n ≤ 2 := by")]),
    "M12_minimal_read_as_immediate_injectivity": (RW, [
        ("∀ x y, BehavioralEq act (fun x => recog (raw x)) x y → x = y",
         "∀ x y, recog (raw x) = recog (raw y) → x = y"),
        ("decide (∀ x y : Fin m.n, x ≠ y → ∃ k : Fin m.n,\n"
         "      m.obs (run m.act (List.replicate k.val ()) x) ≠ "
         "m.obs (run m.act (List.replicate k.val ()) y))",
         "decide (∀ x y : Fin m.n, x ≠ y → m.obs x ≠ m.obs y)")]),
    "M13_tolerance_read_as_state_collision": (RW, [
        ("∃ x y, raw x ≠ raw y ∧ recog (raw x) = recog (raw y)",
         "∃ x y : X, x ≠ y ∧ recog (raw x) = recog (raw y)"),
        ("m.rawF x ≠ m.rawF y ∧ m.obs x = m.obs y", "x ≠ y ∧ m.obs x = m.obs y")]),
    "M14_active_negated": (RW, [
        ("(b.A = true ↔ Active act)", "(b.A = true ↔ ¬ Active act)"),
        ("(b.A == decide (∃ x : Fin m.n, m.act () x ≠ x))",
         "(b.A == !decide (∃ x : Fin m.n, m.act () x ≠ x))")]),
    "M15_trivial_tuple_not_minimal": ("retention_trivial_unique", [
        ("= [⟨false, true, true, false, true, false⟩]",
         "= [⟨false, true, true, false, false, false⟩]")]),
    "M16_witness_drops_acceptance": ("retention_witness_matches", [
        ("theorem retention_witness_matches (b : RSig) (h : rcrit b = true) :",
         "theorem retention_witness_matches (b : RSig) :")]),
    "M16b_witness_check_drops_acceptance": (RW, [
        ("    rcrit ⟨N, V, O, T, K, A⟩ = true →\n      rcheck", "      rcheck")]),
    "M17_functional_witness_drops_acceptance": ("functional_witness_matches", [
        ("theorem functional_witness_matches (b : FSig) (h : fcrit b = true) :",
         "theorem functional_witness_matches (b : FSig) :")]),
    "M17b_functional_check_drops_acceptance": (FW, [
        ("    fcrit ⟨F, P, S, C, B⟩ = true →\n      fcheck", "      fcheck")]),
    "M18_calibration_flag_ignored": (FW, [
        ("(if b.C then r else r + 1)", "r")]),
    "M19_inactive_drops_reversible": (RW, [
        ("(b.V && (b.K == (b.O && !b.T)))", "(b.K == (b.O && !b.T))")]),
    "M20_retention_trivial_count_2": ("retention_count", [
        ("!b.N && rcrit b).length = 1", "!b.N && rcrit b).length = 2")]),
    "M21_retention_inactive_count_5": ("retention_count", [
        ("b.N && !b.A && rcrit b).length = 4", "b.N && !b.A && rcrit b).length = 5")]),
    "M22_retention_active_count_13": ("retention_count", [
        ("b.N && b.A && rcrit b).length = 14", "b.N && b.A && rcrit b).length = 13")]),
    "M23_functional_unlinked_family_7": ("functional_count", [
        ("!b.B && !b.F).length = 8", "!b.B && !b.F).length = 7")]),
    "M24_functional_instability_family_3": ("functional_count", [
        ("b.F && b.P && !b.S).length = 4", "b.F && b.P && !b.S).length = 3")]),
    "M25_exclusions_overlap": ("functional_exclusions_disjoint", [
        ("(b.F && b.P && !b.S)).length = 0", "(b.F && b.P && !b.S)).length = 1")]),
}

DECL = re.compile(r"^(?:theorem|def|structure|abbrev)\s+(\S+)")
ERROR = re.compile(r":(\d+):\d+: error")


def apply_mutation(text, edits):
    for old, new in edits:
        if text.count(old) != 1:
            raise AssertionError("mutation anchor not unique: " + old)
        text = text.replace(old, new, 1)
    return text


def declaration_at(text, line):
    name = None
    for i, row in enumerate(text.split("\n"), start=1):
        if i > line:
            break
        m = DECL.match(row)
        if m:
            name = m.group(1)
    return name


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SignatureCensusMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (expected, edits) in MUTATIONS.items():
            with self.subTest(label=label):
                mutant = apply_mutation(self.original, edits)
                result = self._compile(mutant)
                out = result.stdout + result.stderr
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                lines = [int(m.group(1)) for m in ERROR.finditer(out)]
                self.assertTrue(lines, label + ": no error line in output\n" + out)
                self.assertEqual(declaration_at(mutant, min(lines)), expected,
                                 label + ": first error elsewhere\n" + out[:2000])

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "SignatureCensusMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

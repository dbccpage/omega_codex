"""Statement mutations of FamilyClosureNaturality that must fail to compile.

Each mutation changes one statement, definition or fixture so that a stated fact becomes
false (a dropped hypothesis, a wrong direction, a swapped fixture). A mutation that still
compiles means the module did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports nothing, so plain `lean` compiles the mutants.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FamilyClosureNaturality.lean"

MUTATIONS = {
    "M1_natural_symm_drops_naturality": [
        "theorem natural_symm (E : Family X R) (σ : Sec E) (hσ : IsNatural E σ) (e : E.Arr) :\n",
        "theorem natural_symm (E : Family X R) (σ : Sec E) (e : E.Arr) :\n"
    ],
    "M2_natural_on_path_drops_naturality": [
        "theorem natural_on_path (E : Family X R) (σ : Sec E) (hσ : IsNatural E σ) :\n",
        "theorem natural_on_path (E : Family X R) (σ : Sec E) :\n"
    ],
    "M3_isnatural_target_replaced_by_source": [
        "  ∀ e : E.Arr, (E.iso e).mapPair (σ (E.src e)) = σ (E.tgt e)\n",
        "  ∀ e : E.Arr, (E.iso e).mapPair (σ (E.src e)) = σ (E.src e)\n"
    ],
    "M4_negation_replaced_by_identity_on_carrier": [
        "  car := ⟨not, not, by decide, by decide⟩\n",
        "  car := ⟨id, id, by decide, by decide⟩\n"
    ],
    "M5_identity_family_uses_negation": [
        "  fun _ => PresIso.refl boolEqObs⟩\n",
        "  fun _ => negIso⟩\n"
    ],
    "M6_no_natural_claimed_for_identity_family": [
        "theorem negFam_no_natural : ¬ ∃ σ : Sec negFam, IsNatural negFam σ :=\n",
        "theorem negFam_no_natural : ¬ ∃ σ : Sec idFam, IsNatural idFam σ :=\n"
    ],
    "M7_closure_no_natural_claimed_for_identity": [
        "theorem negFam_closure_no_natural : ¬ ∃ σ : Sec (closure negFam), IsNatural (closure negFam) σ :=\n",
        "theorem negFam_closure_no_natural : ¬ ∃ σ : Sec (closure idFam), IsNatural (closure idFam) σ :=\n"
    ],
    "M8_negation_claimed_to_fix_a_pair": [
        "theorem negIso_moves (u : NonZeroPair boolEqObs) : negIso.mapPair u ≠ u := by\n",
        "theorem negIso_moves (u : NonZeroPair boolEqObs) : negIso.mapPair u = u := by\n"
    ],
    "M9_backward_negation_claimed_to_fix": [
        "    (negIso.symm.mapPair boolPair ≠ boolPair) ∧ ¬ IsNatural negFam (fun _ => boolPair) :=\n",
        "    (negIso.symm.mapPair boolPair = boolPair) ∧ ¬ IsNatural negFam (fun _ => boolPair) :=\n"
    ],
    "M10_word_forward_step_claimed_to_fix": [
        "    (pathIso negFam negWord).mapPair boolPair ≠ boolPair ∧\n",
        "    (pathIso negFam negWord).mapPair boolPair = boolPair ∧\n"
    ],
    "M11_reversal_returns_other_pair": [
        "      = boolPair :=\n  ⟨fun hh => negIso_moves",
        "      ≠ boolPair :=\n  ⟨fun hh => negIso_moves"
    ],
    "M12_zero_predicate_flipped": [
        "  Zero v := v = false\n",
        "  Zero v := v = true\n"
    ],
    "M13_has_natural_claimed_for_negation_family": [
        "theorem idFam_has_natural : ∃ σ : Sec idFam, IsNatural idFam σ :=\n",
        "theorem idFam_has_natural : ∃ σ : Sec negFam, IsNatural negFam σ :=\n"
    ],
    "M14_closure_iff_target_family_unclosed": [
        "    IsNatural E σ ↔ IsNatural (closure E) σ :=\n  ⟨fun hσ t",
        # false on idFam with the constant section: both sides hold, so iff-not fails
        "    IsNatural E σ ↔ ¬ IsNatural (closure E) σ :=\n  ⟨fun hσ t"
    ],
    "M15_comp_law_order_swapped": [
        "      (pathIso E (u.comp v)).mapPair t = (pathIso E v).mapPair ((pathIso E u).mapPair t)\n",
        "      (pathIso E (u.comp v)).mapPair t = (pathIso E u).mapPair ((pathIso E v).mapPair t)\n"
    ],
    "M16_inv_law_without_reversal": [
        "      (pathIso E u.inv).mapPair ((pathIso E u).mapPair t) = t\n",
        "      (pathIso E u).mapPair ((pathIso E u).mapPair t) = t\n"
    ],
    "M17_closureInv_acts_forwards": [
        "    ((closure E).iso (closureInv e)).mapPair k = (E.iso e).symm.mapPair k :=\n",
        "    ((closure E).iso (closureInv e)).mapPair k = (E.iso e).mapPair k :=\n"
    ],
    "M18_closureComp_order_swapped": [
        "    ((closure E).iso (closureComp u v)).mapPair t\n      = (pathIso E v).mapPair ((pathIso E u).mapPair t) :=\n",
        "    ((closure E).iso (closureComp u v)).mapPair t\n      = (pathIso E u).mapPair ((pathIso E v).mapPair t) :=\n"
    ],
    "M19_exists_iff_one_sided_family": [
        "    (∃ σ : Sec E, IsNatural E σ) ↔ (∃ σ : Sec (closure E), IsNatural (closure E) σ) :=\n",
        # false on idFam: it has a natural section and so does its closure
        "    (∃ σ : Sec E, IsNatural E σ) ↔ ¬ (∃ σ : Sec (closure E), IsNatural (closure E) σ) :=\n"
    ],
    "M20_closing_twice_compares_unclosed": [
        "    IsNatural (closure E) σ ↔ IsNatural (closure (closure E)) σ :=\n",
        # false on idFam with the constant section: natural at E and at closure (closure E)
        "    IsNatural E σ ↔ ¬ IsNatural (closure (closure E)) σ :=\n"
    ],
    "M21_inv_definition_uses_forward_step": [
        "  | _, _, .cons e u => u.inv.comp (Path.oneInv e)\n",
        "  | _, _, .cons e u => u.inv.comp (Path.one e)\n"
    ],
    "M22_comp_definition_swaps_operands": [
        "  | _, _, _, .cons e u, v => .cons e (u.comp v)\n",
        "  | _, _, _, .cons e u, v => .cons e (v.comp u)\n"
    ],
    "M23_pathIso_inverse_step_forward": [
        "  | _, _, .consInv e u => (E.iso e).symm.trans (pathIso E u)\n",
        "  | _, _, .consInv e u => (E.iso e).trans (pathIso E u)\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FamilyClosureNaturalityMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "FamilyClosureNaturalityMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

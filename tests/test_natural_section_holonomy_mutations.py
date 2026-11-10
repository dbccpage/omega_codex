"""Statement mutations of NaturalSectionHolonomy that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports WitnessedDifference.FamilyClosureNaturality, so the mutants
compile with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/NaturalSectionHolonomy.lean"

MUTATIONS = {
    "M1_chain_gets_a_passing_edge": [
        "def chainAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (1, 2), (2, 3)]\n",
        "def chainAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (1, 2), (2, 3), (0, 2)]\n"
    ],
    "M2_square_loses_an_edge": [
        "def squareAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (0, 2), (1, 3), (2, 3)]\n",
        "def squareAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (0, 2), (1, 3)]\n"
    ],
    "M3_flip_bit_reversed": [
        "      (fun x => (sortSites x a.2, decide (a.2 < x))) ++\n",
        "      (fun x => (sortSites x a.2, decide (x < a.2))) ++\n"
    ],
    "M4_hole_hop_moves_wrong_particle": [
        "  (occupied h').idxOf (if s == h'.pos then h.pos else s)\n",
        "  (occupied h').idxOf (if s == h'.pos then h.pos else s + 1)\n"
    ],
    "M5_swap_not_an_involution": [
        "def swapLow (i : Fin 4) : Fin 4 := if i.val = 0 then 1 else if i.val = 1 then 0 else i\n",
        "def swapLow (i : Fin 4) : Fin 4 := if i.val = 0 then 1 else if i.val = 1 then 2 else i\n"
    ],
    "M6_cycle_is_a_double_step": [
        "def cyc3 (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩\n",
        "def cyc3 (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩\n"
    ],
    "M7_frozen_pair_not_frozen": [
        "def pair23 : NonZeroPair (eqObs (Fin 4)) := mkPair 2 3 (by decide)\n",
        "def pair23 : NonZeroPair (eqObs (Fin 4)) := mkPair 1 3 (by decide)\n"
    ],
    "M8_square_hypothesis_trivialised": [
        "    (hfree : ∀ q : NonZeroPair O, σ.mapPair q ≠ q) :\n"
        "    ¬ ∃ s : HSec (flipFamily O σ squareAdj), HIsNatural (flipFamily O σ squareAdj) s :=\n",
        "    (hfree : ∀ q : NonZeroPair O, σ.mapPair q = σ.mapPair q) :\n"
        "    ¬ ∃ s : HSec (flipFamily O σ squareAdj), HIsNatural (flipFamily O σ squareAdj) s :=\n"
    ],
    "M9_star_hypothesis_trivialised": [
        "    (hfree : ∀ q : NonZeroPair O, σ.mapPair q ≠ q) :\n"
        "    ¬ ∃ s : HSec (flipFamily O σ starAdj), HIsNatural (flipFamily O σ starAdj) s := by\n",
        "    (hfree : ∀ q : NonZeroPair O, σ.mapPair q = σ.mapPair q) :\n"
        "    ¬ ∃ s : HSec (flipFamily O σ starAdj), HIsNatural (flipFamily O σ starAdj) s := by\n"
    ],
    "M16_natural_transport_drops_naturality": [
        "theorem transport_of_natural {s : HSec D} (hs : HIsNatural D s) :\n",
        "theorem transport_of_natural {s : HSec D} :\n"
    ],
    "M17_generators_only_one_arrow": [
        "      ∃ q : HSec D, ∀ {i j : D.Obj} (e : D.Hom i j),\n",
        "      ∃ q : HSec D, ∃ (i j : D.Obj) (e : D.Hom i j),\n"
    ],
    "M18_represent_iff_negated": [
        "theorem section_iff_represent {D : HFamily} (P : Repres D) :\n"
        "    (∃ s : HSec D, HIsNatural D s) ↔ ∃ s' : HSec P.family, HIsNatural P.family s' := by\n",
        "theorem section_iff_represent {D : HFamily} (P : Repres D) :\n"
        "    (∃ s : HSec D, HIsNatural D s) ↔ ¬ ∃ s' : HSec P.family, HIsNatural P.family s' := by\n"
    ],
    "M19_obstruction_becomes_existence": [
        "    (h : ¬ ∃ s : HSec D, HIsNatural D s) : ¬ ∃ s' : HSec P.family, HIsNatural P.family s' :=\n",
        "    (h : ¬ ∃ s : HSec D, HIsNatural D s) : ∃ s' : HSec P.family, HIsNatural P.family s' :=\n"
    ],
    "M20_holonomy_one_loop_only": [
        "      ∃ p : HSec D, ∀ a : D.Obj, LoopFixed D (T.root a) (p (T.root a)) := by\n",
        "      ∃ p : HSec D, ∀ a : D.Obj, LoopFixed D (T.root a) (p (T.root a)) ∧ False := by\n"
    ],
    "M21_nonInvolutive_star_claims_section": [
        "theorem star_nonInvolutive_no_section :\n    ¬ ∃ s : HSec",
        "theorem star_nonInvolutive_no_section :\n    ∃ s : HSec"
    ],
    "M22_shift_claimed_involution": [
        "    ∃ q : NonZeroPair (eqObs (Fin 3)), cyc3Iso.mapPair (cyc3Iso.mapPair q) ≠ q :=\n",
        "    ∀ q : NonZeroPair (eqObs (Fin 3)), cyc3Iso.mapPair (cyc3Iso.mapPair q) = q :=\n"
    ],
    "M10_one_object_fixed_pair_flipped": [
        "      ∃ p : NonZeroPair O, F.mapPair p = p :=\n"
        "  (section_iff_generators (trivialForest O F)).trans\n",
        "      ∃ p : NonZeroPair O, F.mapPair p ≠ p :=\n"
        "  (section_iff_generators (trivialForest O F)).trans\n"
    ],
    "M11_square_walk_uses_a_non_hop": [
        "  .fwd (hop .c01 .c03) (.fwd (hop .c03 .c02) (.fwd (hop .c02 .c12) (.fwd (hop .c12 .c01) (.nil _))))\n",
        "  .fwd (hop .c01 .c03) (.fwd (hop .c03 .c12) (.fwd (hop .c02 .c12) (.fwd (hop .c12 .c01) (.nil _))))\n"
    ],
    "M13_four_label_holonomy_claimed_trivial": [
        "    ((squareWalk (eqObs (Fin 4)) swapLowIso).transport pair01 ≠ pair01) ∧\n",
        "    ((squareWalk (eqObs (Fin 4)) swapLowIso).transport pair23 ≠ pair23) ∧\n"
    ],
    "M14_parity_claim_wrong_factor": [
        "    (∀ i : Fin 3, cyc3 i = tauA (tauB i)) ∧ ∀ i : Fin 3, cyc3 i ≠ i := by\n",
        "    (∀ i : Fin 3, cyc3 i = tauB (tauA i)) ∧ ∀ i : Fin 3, cyc3 i ≠ i := by\n"
    ],
    "M15_second_mover_flip_bit_reversed": [
        "      (fun y => (sortSites a.1 y, decide (y < a.1)))\n",
        "      (fun y => (sortSites a.1 y, decide (a.1 < y)))\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class NaturalSectionHolonomyMutationTests(unittest.TestCase):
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
            path = tmp / "NaturalSectionHolonomyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

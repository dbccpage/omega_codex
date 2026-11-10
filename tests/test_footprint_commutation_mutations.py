"""Statement mutations of FootprintCommutation that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports GuardedHistoryCoherence, so the mutants compile
with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FootprintCommutation.lean"

MUTATIONS = {
    "M1_pack2_lt_bound_swapped": [
        "theorem pack2_lt {m n a b : Nat} (ha : a < n) (hb : b < m) : pack2 m a b < n * m := by",
        "theorem pack2_lt {m n a b : Nat} (ha : a < n) (hb : b < m) : pack2 m a b < n * m - 1 := by"
    ],
    "M2_unpack3_drops_hypothesis": [
        "    (h2 : s.l2 < n2) (hm : s.m < nm) : unpack3 n2 nm (pack3 n2 nm s) = s := by",
        "    (h2 : s.l2 < n2) : unpack3 n2 nm (pack3 n2 nm s) = s := by"
    ],
    "M3_pack3_bound_wrong_capacity": [
        "    (hm : s.m < nm) : pack3 n2 nm s < n1 * n2 * nm :=",
        "    (hm : s.m < nm) : pack3 n2 nm s < n1 * n2 * n2 :="
    ],
    "M4_disjoint_commutes_drops_disjointness_to_true": [
        "    (h : isDisjoint a b = true) (hf : Respects a f) (hg : Respects b g) (s : State3) :\n    f (g s) = g (f s) := by",
        "    (hf : Respects a f) (hg : Respects b g) (s : State3) :\n    f (g s) = g (f s) := by"
    ],
    "M5_single_disjoint_without_neq": [
        "theorem single_pairwise_disjoint (i j : Locus) (h : i ≠ j) :",
        "theorem single_pairwise_disjoint (i j : Locus) :"
    ],
    "M6_write_write_commute_claimed": [
        "      opW1 (opW2 ⟨0, 0, 0⟩) ≠ opW2 (opW1 ⟨0, 0, 0⟩) :=\n  ⟨by decide, opW1_respects",
        "      opW1 (opW2 ⟨0, 0, 0⟩) = opW2 (opW1 ⟨0, 0, 0⟩) :=\n  ⟨by decide, opW1_respects"
    ],
    "M7_read_write_wrong_flag": [
        "def fpCopyM : Footprint := ⟨fun x => decide (x = .m), fun x => decide (x = .l1)⟩",
        "def fpCopyM : Footprint := ⟨fun x => decide (x = .l2), fun x => decide (x = .l1)⟩"
    ],
    "M8_lying_footprint_respects_claimed": [
        "    isDisjoint fpEmpty fpEmpty = true ∧ ¬ Respects fpEmpty opW1 ∧",
        "    isDisjoint fpEmpty fpEmpty = true ∧ Respects fpEmpty opW1 ∧"
    ],
    "M9_left_right_comm_drops_range": [
        "theorem left_right_comm {m : Nat} (f g : Nat → Nat) (hg : ∀ b, b < m → g b < m) (x : Nat) :",
        "theorem left_right_comm {m : Nat} (f g : Nat → Nat) (x : Nat) :"
    ],
    "M10_coupling_commutes_claimed": [
        "    coupleOp 2 (rightOp 2 flipB 0) ≠ rightOp 2 flipB (coupleOp 2 0) := by decide",
        "    coupleOp 2 (rightOp 2 flipB 0) = rightOp 2 flipB (coupleOp 2 0) := by decide"
    ],
    "M11_alt_tape_wrong_entry": [
        "theorem alt_tape : tapeBy (stepWith alt) 4 0 = [0, 2, 3, 1, 0] := by decide",
        "theorem alt_tape : tapeBy (stepWith alt) 4 0 = [0, 2, 3, 3, 0] := by decide"
    ],
    "M12_tapes_claimed_equal": [
        "    tapeBy (stepWith alt) 2 0 ≠ tapeBy (stepWith altM) 2 0 := by decide",
        "    tapeBy (stepWith alt) 2 0 = tapeBy (stepWith altM) 2 0 := by decide"
    ],
    "M13_outcome_differs_claimed": [
        "    (tapeBy (stepWith alt) 2 0).getLast? = (tapeBy (stepWith altM) 2 0).getLast? := by decide",
        "    (tapeBy (stepWith alt) 2 0).getLast? ≠ (tapeBy (stepWith altM) 2 0).getLast? := by decide"
    ],
    "M14_destutter_without_solo_length": [
        "    destutter (locus1 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 2 0 := by decide",
        "    destutter (locus1 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 3 0 := by decide"
    ],
    "M15_adapter_disjointness_dropped": [
        "    (h : isDisjoint (ev x).fp (ev y).fp = true) (pre post : List E) (s r : State3)",
        "    (pre post : List E) (s r : State3)"
    ],
    "M16_fixture_b_c_disjoint_claimed": [
        "    isDisjoint (evFix .b).fp (evFix .c).fp = false ∧",
        "    isDisjoint (evFix .b).fp (evFix .c).fp = true ∧"
    ],
    "M17_fixture_swap_wrong_result": [
        "    run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.c, Ev.a, Ev.b] = some ⟨1, 2, 2⟩ ∧",
        "    run (stepOf evFix) ⟨0, 0, 1⟩ [Ev.c, Ev.a, Ev.b] = some ⟨1, 1, 2⟩ ∧"
    ],
    "M18_guard_bound_changed": [
        "  | .a => ⟨updAt .l1 (fun v => v + 1), fun s => decide (s.l1 < 2), single .l1,",
        "  | .a => ⟨updAt .l1 (fun v => v + 1), fun s => decide (s.l1 < 3), single .l1,"
    ],
    "M19_locus2_solo_length": [
        "    destutter (locus2 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 2 0 := by decide",
        "    destutter (locus2 2 (tapeBy (stepWith alt) 4 0)) = tapeBy flipB 3 0 := by decide"
    ],
    "M20_mirror_locus_wrong_solo": [
        "    destutter (locus1 2 (tapeBy (stepWith altM) 4 0)) = tapeBy flipB 2 0 ∧",
        "    destutter (locus1 2 (tapeBy (stepWith altM) 4 0)) = tapeBy flipB 3 0 ∧"
    ],
    "M21_mirror_tape_wrong_entry": [
        "= [0, 1, 3, 2, 0] := by decide",
        "= [0, 1, 3, 3, 0] := by decide"
    ],
    "M22_solo_tape_wrong": [
        "theorem solo_tape : tapeBy flipB 2 0 = [0, 1, 0] := by decide",
        "theorem solo_tape : tapeBy flipB 2 0 = [0, 1, 1] := by decide"
    ],
    "M23_escape_stays_in_range": [
        "def escape (_ : Nat) : Nat := 2",
        "def escape (_ : Nat) : Nat := 1"
    ],
    "M24_update_commute_drops_neq": [
        "theorem updAt_commute (i j : Locus) (h : i ≠ j) (f g : Nat → Nat) (s : State3) :",
        "theorem updAt_commute (i j : Locus) (f g : Nat → Nat) (s : State3) :"
    ],
    "M25_leak_guard_made_local": [
        "  | true => (opY, fun s => decide (s.l1 = 0), fpY)",
        "  | true => (opY, fun _ => true, fpY)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FootprintCommutationMutationTests(unittest.TestCase):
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
            path = tmp / "FootprintCommutationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

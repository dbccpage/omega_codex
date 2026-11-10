"""Statement mutations of SimulationCycleCollapse that must fail to compile.

Each mutation changes one definition, one theorem statement or one fixture so that a stated
fact becomes false. A mutation that still compiles means the module did not carry the content
it claims. Gated like the other real-Lean mutation tests. The module imports InternalMetatheory,
so the mutants compile with plain `lean` against the built library
(`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/SimulationCycleCollapse.lean"

MUTATIONS = {
    "M1_occ_measure_constant": [
        "  mu := List.length\n",
        "  mu := fun _ => 0\n"
    ],
    "M2_reg_core_is_register": [
        "  core := Prod.fst\n  mono := fun _ _ => Nat.le_refl _\n",
        "  core := Prod.snd\n  mono := fun _ _ => Nat.le_refl _\n"
    ],
    "M3_rot_is_a_swap": [
        "def rot (p : Int × Int) (_ : Unit) : Int × Int := (-p.2, p.1)\n",
        "def rot (p : Int × Int) (_ : Unit) : Int × Int := (p.2, p.1)\n"
    ],
    "M4_rot_returns_after_two": [
        "    rot (1, 0) () ≠ (1, 0) ∧ rot (rot (1, 0) ()) () ≠ (1, 0) ∧\n",
        "    rot (1, 0) () ≠ (1, 0) ∧ rot (rot (1, 0) ()) () = (1, 0) ∧\n"
    ],
    "M5_toggle_is_identity": [
        "def toggle (b : Bool) (_ : Unit) : Bool := !b\n",
        "def toggle (b : Bool) (_ : Unit) : Bool := b\n"
    ],
    "M6_register_sim_writes_zero": [
        "  enc := fun s => (0, code s)\n",
        "  enc := fun s => (0, 0)\n"
    ],
    "M7_counter_sim_no_events": [
        "  tr := fun _ _ => [0]\n",
        "  tr := fun _ _ => []\n"
    ],
    "M8_counter_core_off_by_one": [
        "    (h : occHost.core (counterSim.enc a) = occHost.core (counterSim.enc b)) : a = b := by\n",
        "    (h : occHost.core (counterSim.enc a) = occHost.core (counterSim.enc b)) : a + 1 = b := by\n"
    ],
    "M9_toggle_encodings_equal": [
        "theorem toggle_counter_encoding :\n"
        "    (regSim toggle (fun b => if b then 1 else 0)).enc true ≠\n",
        "theorem toggle_counter_encoding :\n"
        "    (regSim toggle (fun b => if b then 1 else 0)).enc true =\n"
    ],
    "M10_composite_drops_events": [
        "  tr := fun s e => m₂.trHist (m₁.enc s) (m₁.tr s e)\n",
        "  tr := fun s e => m₂.trHist (m₁.enc s) []\n"
    ],
    "M11_trHist_forgets_threading": [
        "  | s, e :: l => m.tr s e ++ trHist m (g s e) l\n",
        "  | s, e :: l => m.tr s e ++ trHist m s l\n"
    ],
    "M12_strict_weakened_to_weak": [
        "    (hstrict : ∀ s e, mu s < mu (f s e)) {s t : σ}\n",
        "    (hstrict : ∀ s e, mu s ≤ mu (f s e)) {s t : σ}\n"
    ],
    "M13_obs_const_drops_faithful": [
        "    (hinj : ∀ a b, m.obsMap a = m.obsMap b → a = b) {s t : S}\n",
        "    {s t : S}\n"
    ],
    "M14_toggle_obs_map_not_constant": [
        "  obsMap := fun _ => 0\n  obs_comm := fun _ => rfl\n",
        "  obsMap := fun b => if b then 1 else 0\n  obs_comm := fun _ => rfl\n"
    ],
    "M16_strict_no_return_weakened": [
        "    (hstrict : ∀ s e, mu s < mu (f s e)) (s : σ) (e : ε) (l : List ε) :\n",
        "    (hstrict : ∀ s e, mu s ≤ mu (f s e)) (s : σ) (e : ε) (l : List ε) :\n"
    ],
    "M17_acyclic_conclusion_flipped": [
        "    (hst : Reach g s t) (hts : Reach g t s) : t = s :=\n  hinj t s",
        "    (hst : Reach g s t) (hts : Reach g t s) : t ≠ s :=\n  hinj t s"
    ],
    "M18_comp_collapse_flipped": [
        "    H.core (m₂.enc (m₁.enc t)) = H.core (m₂.enc (m₁.enc s)) :=\n",
        "    H.core (m₂.enc (m₁.enc t)) ≠ H.core (m₂.enc (m₁.enc s)) :=\n"
    ],
    "M19_rot_collapse_flipped": [
        "    H.core (m.enc (rot p ())) = H.core (m.enc p) :=\n",
        "    H.core (m.enc (rot p ())) ≠ H.core (m.enc p) :=\n"
    ],
    "M20_rot_faithful_counter_claimed": [
        "theorem rot_no_faithful_counter (m : Sim rot occStep) :\n    ¬ (∀",
        "theorem rot_no_faithful_counter (m : Sim rot occStep) :\n    (∀"
    ],
    "M21_keep_fixture_keep_holds": [
        "      ¬ (∀ s e, (fun _ : Bool => 0) (toggle s e) = (fun _ : Bool => 0) s →\n",
        "      (∀ s e, (fun _ : Bool => 0) (toggle s e) = (fun _ : Bool => 0) s →\n"
    ],
    "M22_swap_core_flipped": [
        "    (hback : f (f s e) e = s) : H.core (f s e) = H.core s :=\n",
        "    (hback : f (f s e) e = s) : H.core (f s e) ≠ H.core s :=\n"
    ],
    "M23_rot_period_three": [
        "      run rot [(), (), ()] (1, 0) ≠ (1, 0) ∧\n",
        "      run rot [(), (), ()] (1, 0) = (1, 0) ∧\n"
    ],
    "M15_cycle_core_drops_return_path": [
        "    (hst : Reach f s t) (hts : Reach f t s) : H.core t = H.core s := by\n",
        "    (hst : Reach f s t) : H.core t = H.core s := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SimulationCycleCollapseMutationTests(unittest.TestCase):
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
            path = tmp / "SimulationCycleCollapseMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

"""Statement mutations of CircuitCounting that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false or loses the content it claims. A mutation that still
compiles means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports nothing beyond core Lean.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/CircuitCounting.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_counting_hypothesis_non_strict": [
        "theorem shannon_counting (n s : Nat) (hcount : circuitCount n s < 2 ^ 2 ^ n) :",
        "theorem shannon_counting (n s : Nat) (hcount : circuitCount n s ≤ 2 ^ 2 ^ n) :"
    ],
    "M2_bound_exponent_drops_output_choice": [
        "theorem circuitCount_le (n s : Nat) : circuitCount n s ≤ (n + s) ^ (2 * s + 1) := by",
        "theorem circuitCount_le (n s : Nat) : circuitCount n s ≤ (n + s) ^ (2 * s) := by"
    ],
    "M3_gate_bound_halved_exponent": [
        "theorem gateCount_le (k s : Nat) : gateCount k s ≤ (k + s) ^ (2 * s) := by",
        "theorem gateCount_le (k s : Nat) : gateCount k s ≤ (k + s) ^ s := by"
    ],
    "M4_output_wire_off_by_one": [
        "  gatesOK n c.gates ∧ c.gates.length = s ∧ c.out < n + s",
        "  gatesOK n c.gates ∧ c.gates.length = s ∧ c.out ≤ n + s"
    ],
    "M5_gate_reads_own_wire": [
        "  | k, (a, b) :: g => a < k ∧ b < k ∧ gatesOK (k + 1) g",
        "  | k, (a, b) :: g => a ≤ k ∧ b < k ∧ gatesOK (k + 1) g"
    ],
    "M6_count_4_2_literal": [
        "theorem count_4_2 : circuitCount 4 2 = 2400 ∧",
        "theorem count_4_2 : circuitCount 4 2 = 2401 ∧"
    ],
    "M7_count_4_3_claimed_below": [
        "theorem count_4_3 : ¬ circuitCount 4 3 < 2 ^ 2 ^ 4 := by decide",
        "theorem count_4_3 : circuitCount 4 3 < 2 ^ 2 ^ 4 := by decide"
    ],
    "M8_xor_replaced_by_nand_table": [
        "tableOf 2 c ≠ [false, true, true, false] := by",
        "tableOf 2 c ≠ [true, true, true, false] := by"
    ],
    "M9_countermodel_two_gates": [
        "∃ c, c ∈ circuits 1 3 ∧ tableOf 1 c = t := by",
        "∃ c, c ∈ circuits 1 2 ∧ tableOf 1 c = t := by"
    ],
    "M10_pad_drops_input_length": [
        "theorem pad_preserves_eval (n s' m : Nat) (c : Circuit) (h : WF n s' c) (x : List Bool)\n    (hx : x.length = n) :",
        "theorem pad_preserves_eval (n s' m : Nat) (c : Circuit) (h : WF n s' c) (x : List Bool) :"
    ],
    "M11_n5_bound_claimed_at_s5": [
        "¬ (5 + 5) ^ (2 * 5 + 1) < 2 ^ 2 ^ 5 :=",
        "(5 + 5) ^ (2 * 5 + 1) < 2 ^ 2 ^ 5 :="
    ],
    "M12_bitLists_length_shifted": [
        "theorem mem_bitLists : ∀ (k : Nat) (l : List Bool), l ∈ bitLists k ↔ l.length = k\n",
        "theorem mem_bitLists : ∀ (k : Nat) (l : List Bool), l ∈ bitLists k ↔ l.length = k + 1\n"
    ],
    "M13_pad_to_exact_reversed_bound": [
        "theorem pad_to_exact (n s s' : Nat) (c : Circuit) (hs : s' ≤ s) (h : WF n s' c) :",
        "theorem pad_to_exact (n s s' : Nat) (c : Circuit) (hs : s ≤ s') (h : WF n s' c) :"
    ]
,
    "M14_output_range_short": [
        "  (gateLists n s).flatMap (fun g => (List.range (n + s)).map (fun o => ⟨g, o⟩))",
        "  (gateLists n s).flatMap (fun g => (List.range (n + s - 1)).map (fun o => ⟨g, o⟩))"
    ],
    "M15_bitLists_duplicate_branch": [
        "  | k + 1 => (bitLists k).map (false :: ·) ++ (bitLists k).map (true :: ·)",
        "  | k + 1 => (bitLists k).map (false :: ·) ++ (bitLists k).map (false :: ·)"
    ],
    "M16_main_drops_gate_budget": [
        "theorem shannon_counting (n s : Nat) (hcount : circuitCount n s < 2 ^ 2 ^ n) :\n    ∃ t, t ∈ tables n ∧ ∀ s' c, s' ≤ s → WF n s' c → tableOf n c ≠ t := by",
        "theorem shannon_counting (n s : Nat) (hcount : circuitCount n s < 2 ^ 2 ^ n) :\n    ∃ t, t ∈ tables n ∧ ∀ s' c, WF n s' c → tableOf n c ≠ t := by"
    ],
    "M17_fn_differs_everywhere": [
        "      ∃ x : Fin n → Bool, eval c x ≠ f x := by",
        "      ∀ x : Fin n → Bool, eval c x ≠ f x := by"
    ],
    "M18_countermodel_negation_at_s2": [
        "    ¬ ∃ t, t ∈ tables 1 ∧ ∀ s' c, s' ≤ 3 → WF 1 s' c → tableOf 1 c ≠ t := by",
        "    ¬ ∃ t, t ∈ tables 1 ∧ ∀ s' c, s' ≤ 2 → WF 1 s' c → tableOf 1 c ≠ t := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CircuitCountingMutationTests(unittest.TestCase):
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
            path = tmp / "CircuitCountingMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

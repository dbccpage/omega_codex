"""Statement mutations of SortingNetworkObstructions that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module has no imports; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/SortingNetworkObstructions.lean"

MUTATIONS = {
    "M1_adjacent_drops_oriented": [
        "(ho : Oriented net)\n    (hs : SortsB n net) (i : Nat) (hi : i + 1 < n) : (i, i + 1) ∈ net",
        "\n    (hs : SortsB n net) (i : Nat) (hi : i + 1 < n) : (i, i + 1) ∈ net"
    ],
    "M2_adjacent_skips_a_channel": [
        "(hs : SortsB n net) (i : Nat) (hi : i + 1 < n) : (i, i + 1) ∈ net",
        "(hs : SortsB n net) (i : Nat) (hi : i + 1 < n) : (i, i + 2) ∈ net"
    ],
    "M3_lower_bound_five": [
        "(hl : net.length ≤ 4)",
        "(hl : net.length ≤ 5)"
    ],
    "M4_minimum_four": [
        "opt4.length = 5",
        "opt4.length = 4"
    ],
    "M5_opt4_last_comparator_wrong": [
        "def opt4 : List (Nat × Nat) := [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]",
        "def opt4 : List (Nat × Nat) := [(0, 2), (1, 3), (0, 1), (2, 3), (0, 3)]"
    ],
    "M6_mirror_keeps_order": [
        "(n - 1 - c.2, n - 1 - c.1)",
        "(n - 1 - c.1, n - 1 - c.2)"
    ],
    "M7_mirror_drops_inRange": [
        "(hr : InRange n net)\n    (hs : SortsB n net) : SortsB n (mirror n net)",
        "\n    (hs : SortsB n net) : SortsB n (mirror n net)"
    ],
    "M8_nat_sorted_strict": [
        "def SortedN (n : Nat) (y : Nat → Nat) : Prop := ∀ k, k + 1 < n → y k ≤ y (k + 1)",
        "def SortedN (n : Nat) (y : Nat → Nat) : Prop := ∀ k, k + 1 < n → y k < y (k + 1)"
    ],
    "M9_drop_last_fixture_is_opt4": [
        "¬ SortsB 4 [(0, 2), (1, 3), (0, 1), (2, 3)]",
        "¬ SortsB 4 [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]"
    ],
    "M10_comps4_missing_adjacent": [
        "(1, 2), (1, 3), (2, 3)]",
        "(1, 3), (2, 3)]"
    ],
    "M11_checker_drops_channel_bound": [
        "(hr : InRange m net) (hn : n ≤ m)",
        "(hr : InRange m net)"
    ],
    "M12_monotone_min_is_or": [
        "f (min u v) = (f u && f v)",
        "f (min u v) = (f u || f v)"
    ],
    "M13_oriented_countermodel_flipped": [
        "SortsB 3 [(1, 0), (0, 2), (0, 1)]",
        "SortsB 3 [(0, 1), (0, 2), (0, 1)]"
    ],
    "M14_ex05_without_adjacent": [
        "def ex05 : List (Nat × Nat) := [(0, 3), (1, 2), (0, 1), (2, 3), (1, 2)]",
        "def ex05 : List (Nat × Nat) := [(0, 3), (1, 2), (0, 2), (2, 3), (1, 2)]"
    ],
    "M15_complete_one_more_channel": [
        "    checkOn m n net = true :=\n  List.all_eq_true.2",
        "    checkOn m (n + 1) net = true :=\n  List.all_eq_true.2"
    ],
    "M16_mirror_mirror_drops_inRange": [
        "theorem mirror_mirror (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net) :",
        "theorem mirror_mirror (n : Nat) (net : List (Nat × Nat)) :"
    ],
    "M17_adjInput_fixed_drops_ne": [
        "(ho : c.1 < c.2) (hne : c ≠ (i, i + 1))",
        "(ho : c.1 < c.2)"
    ],
    "M18_mirror_oriented_drops_inRange": [
        "theorem mirror_oriented (n : Nat) (net : List (Nat × Nat)) (ho : Oriented net)\n    (hr : InRange n net) :",
        "theorem mirror_oriented (n : Nat) (net : List (Nat × Nat)) (ho : Oriented net) :"
    ],
    "M19_mirror_inRange_drops_inRange": [
        "theorem mirror_inRange (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net) :",
        "theorem mirror_inRange (n : Nat) (net : List (Nat × Nat)) :"
    ],
    "M20_run_map_drops_hi": [
        "(hlo : ∀ u v, f (lo u v) = lo' (f u) (f v)) (hhi : ∀ u v, f (hi u v) = hi' (f u) (f v))",
        "(hlo : ∀ u v, f (lo u v) = lo' (f u) (f v))"
    ],
    "M21_none_of_length_five": [
        "(seqs comps4 4).all (fun net => !checkOn 4 4 net)",
        "(seqs comps4 5).all (fun net => !checkOn 4 4 net)"
    ],
    "M22_zero_one_shifted_channels": [
        "(net : List (Nat × Nat)) : SortsB n net ↔ SortsN n net := by",
        "(net : List (Nat × Nat)) : SortsB n net ↔ SortsN (n + 1) net := by"
    ],
    "M23_monotone_max_is_and": [
        "f (max u v) = (f u || f v)",
        "f (max u v) = (f u && f v)"
    ],
    "M24_mirror_opt4_fixed": [
        "mirror 4 opt4 ≠ opt4",
        "mirror 4 opt4 = opt4"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SortingNetworkObstructionsMutationTests(unittest.TestCase):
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
            path = tmp / "SortingNetworkObstructionsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

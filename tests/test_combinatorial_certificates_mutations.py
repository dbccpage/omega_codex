"""Statement mutations of DualWitness.CombinatorialCertificates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports DualWitness.LinearCertificates; LEAN_PATH points at the library build.
If OMEGA_WAVE_OLEAN names a directory of extra .olean files (a build of
LinearCertificates made outside the library), it is overlaid on the library build:
Lean resolves a package root such as ProjectionObstruction to the first LEAN_PATH entry
that contains it, so the two trees are merged by symlinks into one temporary root.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/DualWitness/CombinatorialCertificates.lean"

MUTATIONS = {
    "M1_cut_capacity_counts_backward_arcs": [
        "if SourceSide N S (tail k) ∧ ¬ SourceSide N S (head k) then cap k else 0)",
        "if ¬ SourceSide N S (tail k) ∧ SourceSide N S (head k) then cap k else 0)"
    ],
    "M2_flow_drops_nonnegativity": [
        "(∀ k, k < E → 0 ≤ f k ∧ f k ≤ cap k)",
        "(∀ k, k < E → f k ≤ cap k)"
    ],
    "M3_cut_drops_sink_out": [
        "s < N ∧ S s = true ∧ S t = false",
        "s < N ∧ S s = true"
    ],
    "M4_perfect_assignment_drops_injectivity": [
        "∀ i, i < n → ∀ i', i' < n → σ i = σ i' → i = i'",
        "True"
    ],
    "M5_potentials_inequality_flipped": [
        "allowed i j = true → u i + v j ≤ c i j",
        "allowed i j = true → c i j ≤ u i + v j"
    ],
    "M6_assignment_fixture_bound_six": [
        "∀ τ, PerfectAssignment 3 as3A τ → 5 ≤ assignCost 3 as3C τ",
        "∀ τ, PerfectAssignment 3 as3A τ → 6 ≤ assignCost 3 as3C τ"
    ],
    "M7_diamond_max_flow_four": [
        "netOut 5 dmTail dmHead g 0 ≤ 5",
        "netOut 5 dmTail dmHead g 0 ≤ 4"
    ],
    "M8_hall_violator_non_strict": [
        "(hlt : (nbr n allowed S).length < S.length)",
        "(hlt : (nbr n allowed S).length ≤ S.length)"
    ],
    "M9_perm_reindex_range_widened": [
        "(∀ i, i < n → τ i < n) →",
        "(∀ i, i < n → τ i < n + 1) →"
    ],
    "M10_hall_fixture_neighbourhood_wrong": [
        "nbr 3 hall4A [0, 1] = [0]",
        "nbr 3 hall4A [0, 1] = [0, 2]"
    ],
    "M11_assignment_potential_entry_wrong": [
        "def as3V : Nat → Int := vec [0, -2, 0]",
        "def as3V : Nat → Int := vec [0, -1, 0]"
    ],
    "M12_backward_arc_flow_one": [
        "(¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by",
        "(¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 1) := by"
    ],
    "M13_potentials_bound_drops_dual": [
        "(u v : Nat → Int) (hp : PotentialsFeasible n allowed c u v) (τ : Nat → Nat)",
        "(u v : Nat → Int) (τ : Nat → Nat)"
    ],
    "M14_diamond_cut_capacity_four": [
        "IsCut 4 0 3 dmCut ∧ cutCap 4 5 dmTail dmHead dmCap dmCut = 5",
        "IsCut 4 0 3 dmCut ∧ cutCap 4 5 dmTail dmHead dmCap dmCut = 4"
    ],
    "M15_slackness_converse_drops_conservation": [
        "    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0)\n    (hsl",
        "    (hsl"
    ],
    "M16_forward_cut_arc_empty": [
        "(SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = cap k) ∧\n      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by\n  intro k hk\n  rw",
        "(SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = 0) ∧\n      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by\n  intro k hk\n  rw"
    ],
    "M17_pigeonhole_drops_nodup": [
        "∀ (S T : List Nat), S.Nodup → (∀ x, x ∈ S → g x ∈ T)",
        "∀ (S T : List Nat), (∀ x, x ∈ S → g x ∈ T)"
    ],
    "M18_zero_gap_strict": [
        "PerfectAssignment n allowed τ → assignCost n c σ ≤ assignCost n c τ := by",
        "PerfectAssignment n allowed τ → assignCost n c σ < assignCost n c τ := by"
    ],
    "M19_hall_cover_drops_cover": [
        "    (hcover : ∀ i, i ∈ S → ∀ j, j < n → allowed i j = true → j ∈ T)\n",
        ""
    ],
    "M20_cross_flow_drops_conservation": [
        "    (S : Nat → Bool) (hcut : IsCut N s t S)\n    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0) :\n    netOut E tail head f s = crossFlow",
        "    (S : Nat → Bool) (hcut : IsCut N s t S) :\n    netOut E tail head f s = crossFlow"
    ],
    "M21_min_cut_reversed": [
        "IsCut N s t S' → cutCap N E tail head cap S ≤ cutCap N E tail head cap S')",
        "IsCut N s t S' → cutCap N E tail head cap S' ≤ cutCap N E tail head cap S)"
    ],
    "M22_source_side_drops_node_range": [
        "def SourceSide (N : Nat) (S : Nat → Bool) (v : Nat) : Prop := v < N ∧ S v = true",
        "def SourceSide (N : Nat) (S : Nat → Bool) (v : Nat) : Prop := S v = true"
    ],
    "M23_hall_cover_non_strict": [
        "(hlt : T.length < S.length)",
        "(hlt : T.length ≤ S.length)"
    ],
    "M24_termwise_drops_le": [
        "(h : ∀ k, k < n → a k ≤ b k)\n    (he",
        "(he"
    ],
    "M25_cut_optimal_drops_equal_value": [
        "    (heq : cutCap N E tail head cap S = netOut E tail head f s) :\n    (∀ g,",
        "    :\n    (∀ g,"
    ],
    "M26_minimiser_value_off_by_one": [
        "(∃ τ, PerfectAssignment n allowed τ ∧ assignCost n c τ = sum n u + sum n v)",
        "(∃ τ, PerfectAssignment n allowed τ ∧ assignCost n c τ = sum n u + sum n v + 1)"
    ]
}


def _overlay(base, extra, dest):
    """Merge two .olean trees into one root by symlinks; `extra` wins on clashes."""
    for tree in (base, extra):
        for dirpath, _, filenames in os.walk(tree):
            rel = Path(dirpath).relative_to(tree)
            (dest / rel).mkdir(parents=True, exist_ok=True)
            for name in filenames:
                link = dest / rel / name
                if link.is_symlink() or link.exists():
                    link.unlink()
                link.symlink_to(Path(dirpath) / name)


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CombinatorialCertificatesMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.overlay = None
        lib = ROOT / ".lake/build/lib/lean"
        extra = os.environ.get("OMEGA_WAVE_OLEAN")
        if extra:
            cls.overlay = Path(tempfile.mkdtemp())
            _overlay(lib, Path(extra), cls.overlay)
            cls.env["LEAN_PATH"] = str(cls.overlay)
        else:
            cls.env["LEAN_PATH"] = str(lib)

    @classmethod
    def tearDownClass(cls):
        if cls.overlay is not None:
            shutil.rmtree(cls.overlay, ignore_errors=True)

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
            path = tmp / "CombinatorialCertificatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

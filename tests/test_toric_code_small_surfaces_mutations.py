"""Statement mutations of ToricCodeSmallSurfaces that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ToricSyndromeCorrespondence, WdpBatch2, TseitinParity and
TorsionPairingCertificate; LEAN_PATH points at the library build. If OMEGA_WAVE_OLEAN
names a directory of extra built modules, its files are merged with the library build
into one temporary search root (Lean resolves a package directory from a single root);
library files are linked first, so a stale extra olean never shadows the library.
Mutants compile in parallel on WORKERS threads.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ToricCodeSmallSurfaces.lean"
WORKERS = 4

MUTATIONS = {
    "M1_rp2_star_rank_six": [
        "rankStar rp2SixVertex = 5 ∧",
        "rankStar rp2SixVertex = 6 ∧"
    ],
    "M2_rp2_plaquette_rank_ten": [
        "rankPlaq rp2SixVertex = 9 ∧",
        "rankPlaq rp2SixVertex = 10 ∧"
    ],
    "M3_klein_count_one": [
        "logicalCount klein3x3 = 2 := by",
        "logicalCount klein3x3 = 1 := by"
    ],
    "M4_torus_one_vertex_count_four": [
        "logicalCount torusOneVertex = 2 := by",
        "logicalCount torusOneVertex = 4 := by"
    ],
    "M5_sector_empty_drops_wellformed": [
        "(hw : WF n es) (ho : chargeSum n ch % 2 = 1) : sectorCount n es ch = 0 := by",
        "(ho : chargeSum n ch % 2 = 1) : sectorCount n es ch = 0 := by"
    ],
    "M6_sector_exponent_drops_one": [
        "2 ^ (es.length + 1 - n)",
        "2 ^ (es.length - n)"
    ],
    "M7_plaquette_multiplicity_not_mod_two": [
        "(List.range s.edges.length).map (fun e => w.count e % 2 == 1)",
        "(List.range s.edges.length).map (fun e => w.count e != 0)"
    ],
    "M8_star_multiplicity_not_mod_two": [
        "(incAux v 0 s.edges).count e % 2 == 1)",
        "(incAux v 0 s.edges).count e != 0)"
    ],
    "M9_klein_face_edge_changed": [
        "[14, 16, 0, 17]]",
        "[14, 16, 0, 1]]"
    ],
    "M10_rp2_z_logical_not_a_cycle": [
        "[support 15 [12, 13, 14]]",
        "[support 15 [12, 13, 4]]"
    ],
    "M11_klein_x_logicals_swapped": [
        "[support 18 [4, 6, 13], support 18 [15, 16, 17]]",
        "[support 18 [15, 16, 17], support 18 [4, 6, 13]]"
    ],
    "M12_disconnected_made_connected": [
        "connected 4 twoEdges = false",
        "connected 4 twoEdges = true"
    ],
    "M13_flux_even_pattern": [
        "(ho : (flux.map (fun p => if p.2 then 1 else 0)).sum % 2 = 1) :",
        "(ho : (flux.map (fun p => if p.2 then 1 else 0)).sum % 2 = 0) :"
    ],
    "M14_k4_star_rank_four": [
        "rankStar (graphComplex 4 k4) = 3",
        "rankStar (graphComplex 4 k4) = 4"
    ],
    "M15_rp2_euler_off_by_one": [
        "logicalCount rp2SixVertex + 6 + 10 = 15 + 2",
        "logicalCount rp2SixVertex + 6 + 10 = 15 + 1"
    ],
    "M16_rp2_rows_wrong_transpose": [
        "transposeBool 6 (modTwo rp2Delta0Table)",
        "transposeBool 5 (modTwo rp2Delta0Table)"
    ],
    "M17_flux_drops_even_use": [
        "    (he : AllEven (flux.map Prod.fst))\n",
        ""
    ],
    "M18_star_column_drops_wellformed": [
        "(es : List (Nat × Nat)) (hw : WF n es) (e : Nat) :",
        "(es : List (Nat × Nat)) (e : Nat) :"
    ],
    "M19_plaq_column_drops_even_use": [
        "(e : Nat)\n    (heven : faces.flatten.count e % 2 = 0) :",
        "(e : Nat) :"
    ],
    "M20_rp2_flux_index_out_of_range": [
        "∀ t0, t0 < 10 →\n",
        "∀ t0, t0 < 11 →\n"
    ],
    "M21_tetrahedron_count_one": [
        "logicalCount tetrahedron = 0 := by",
        "logicalCount tetrahedron = 1 := by"
    ],
    "M22_disconnected_count_one": [
        "sectorCount 4 twoEdges (chargeOf [1, 0, 1, 0]) = 0 := by",
        "sectorCount 4 twoEdges (chargeOf [1, 0, 1, 0]) = 1 := by"
    ],
    "M23_klein_count_called_odd": [
        "2 * g ≠ logicalCount rp2SixVertex ∧",
        "2 * g ≠ logicalCount klein3x3 ∧"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ToricCodeSmallSurfacesMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.merged = None
        lib = ROOT / ".lake/build/lib/lean"
        extra = os.environ.get("OMEGA_WAVE_OLEAN")
        if extra:
            cls.merged = Path(tempfile.mkdtemp())
            for base in (lib, Path(extra)):
                for dirpath, _, files in os.walk(base):
                    rel = Path(dirpath).relative_to(base)
                    (cls.merged / rel).mkdir(parents=True, exist_ok=True)
                    for name in files:
                        target = cls.merged / rel / name
                        if not target.exists():
                            target.symlink_to(Path(dirpath) / name)
            cls.env["LEAN_PATH"] = str(cls.merged)
        else:
            cls.env["LEAN_PATH"] = str(lib)

    @classmethod
    def tearDownClass(cls):
        if cls.merged is not None:
            shutil.rmtree(cls.merged, ignore_errors=True)

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, _) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            results = dict(zip(MUTATIONS, pool.map(
                lambda pair: self._compile(self.original.replace(pair[0], pair[1], 1)),
                MUTATIONS.values())))
        for label, result in results.items():
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "ToricCodeSmallSurfacesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

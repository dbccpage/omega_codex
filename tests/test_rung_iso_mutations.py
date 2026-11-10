"""Statement mutations of RungIso that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports WdpBatch9, WdpBatch10 and WdpBatch11, so the mutants compile
with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RungIso.lean"

MUTATIONS = {
    "M1_iso_data_off_by_one": [
        "theorem iso_data {r s : RungRegime} (σ : Iso r s) : r.data = s.data :=\n",
        "theorem iso_data {r s : RungRegime} (σ : Iso r s) : r.data + 1 = s.data :=\n"
    ],
    "M2_size_iso_off_by_one": [
        "    rungElems r = rungElems s :=\n"
        "  WitnessedDifference.WdpBatch11.size_iso (components_iso hr hs σ)\n",
        "    rungElems r + 1 = rungElems s :=\n"
        "  WitnessedDifference.WdpBatch11.size_iso (components_iso hr hs σ)\n"
    ],
    "M3_inst_fixture_listed_once": [
        "def instTwice : RungRegime := ⟨1, [1], [(0, [0]), (0, [0])], [], []⟩\n",
        "def instTwice : RungRegime := ⟨1, [1], [(0, [0])], [], []⟩\n"
    ],
    "M4_iso_reqs_unsorted": [
        "  reqs_fwd : ∀ q ∈ r.reqs, sortPair (dmap q.1, dmap q.2) ∈ s.reqs\n",
        "  reqs_fwd : ∀ q ∈ r.reqs, (dmap q.1, dmap q.2) ∈ s.reqs\n"
    ],
    "M5_wf_arity_floor_two": [
        "  (∀ a ∈ r.forms, 1 ≤ a)\n",
        "  (∀ a ∈ r.forms, 2 ≤ a)\n"
    ],
    "M6_uniform_fixture_bool_flipped": [
        "    hasDemandBool indexReader12Stake swapB = false ∧\n",
        "    hasDemandBool indexReader12Stake swapB = true ∧\n"
    ],
    "M7_fixture_with_admitted_datum": [
        "    ¬ separable twoPoint (foldOutside.dmap 0) (foldOutside.dmap 5) ∧\n",
        "    ¬ separable twoPoint (foldOutside.dmap 0) (foldOutside.dmap 1) ∧\n"
    ],
    "M8_swap_table_not_bijective": [
        "  if d = 0 then 2 else if d = 2 then 0 else d\n",
        "  if d = 0 then 1 else if d = 2 then 0 else d\n"
    ],
    "M9_first_count_three": [
        "    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 2 ∧\n",
        "    IsFirstDemandIndex (DemandAt allApartStake genesisRegime isoHistoryA) 5 3 ∧\n"
    ],
    "M10_separable_iso_wrong_image": [
        "    separable r d d' ↔ separable s (σ.dmap d) (σ.dmap d') := by\n",
        "    separable r d d' ↔ separable s (σ.dmap d) (σ.dmap d) := by\n"
    ],
    "M11_reqs_need_wf_reversed_inequality": [
        "    reqOnce.reqs.length < reqReversed.reqs.length :=\n",
        "    reqReversed.reqs.length < reqOnce.reqs.length :=\n"
    ],
    "M12_unary_reading_flipped": [
        "    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = false ∧\n",
        "    wf binaryForm ∧ separable binaryForm 0 1 ∧ unarySeparatedBool binaryForm 0 1 = true ∧\n"
    ],
    "M13_matched_first_counts_equal_without_uniform": [
        "    firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 5 ∧\n",
        "    firstDemandIndexOpt same12Stake genesisRegime lateHistoryB = some 6 ∧\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RungIsoMutationTests(unittest.TestCase):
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
            path = tmp / "RungIsoMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

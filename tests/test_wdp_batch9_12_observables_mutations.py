"""Statement mutations of the corrected stake-rule observable tables that must fail to compile.

Legacy integration wave 2, slice S25. `WdpBatch9.primaryObservable` had `E7` and `E9`
on the wrong observables and `WdpBatch12.ruleObsCount` gave `E8` and `E9` two observables.
Each mutation below puts one of the old entries back, or changes one of the counts the
corrected tables give, and the consistency theorems must then fail. A mutation that still
compiles means the theorems do not pin the tables. Gated like the other real-Lean
mutation tests. `WdpBatch12` imports `WdpBatch11`, so run `lake build WitnessedDifference`
first; the mutants are compiled with plain `lean` against that build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BATCH9 = ROOT / "lean4/WitnessedDifference/WdpBatch9.lean"
BATCH12 = ROOT / "lean4/WitnessedDifference/WdpBatch12.lean"

MUTATIONS = {
    "M1_primary_e7_back_to_class_count": [
        BATCH9,
        "  | .E7 => .profileEmptiness\n",
        "  | .E7 => .classCount\n"
    ],
    "M2_primary_e9_back_to_profile_equality": [
        BATCH9,
        "  | .E9 => .classCount\n",
        "  | .E9 => .profileEquality\n"
    ],
    "M3_e8_reads_two": [
        BATCH9,
        "  | .E8 => [.requirementPattern]\n",
        "  | .E8 => [.requirementPattern, .profileEquality]\n"
    ],
    "M4_e7_reads_class_count": [
        BATCH9,
        "  | .E7 => [.profileEmptiness]\n",
        "  | .E7 => [.classCount]\n"
    ],
    "M5_e6_reads_one": [
        BATCH9,
        "  | .E6 => [.profileSize, .pairOrbitMembership]\n",
        "  | .E6 => [.profileSize]\n"
    ],
    "M6_e9_reads_requirement_pattern": [
        BATCH9,
        "  | .E9 => [.classCount]\n",
        "  | .E9 => [.requirementPattern]\n"
    ],
    "M7_count_six_back_to_twelve": [
        BATCH12,
        "    (allEngines.filter (fun e => engineCapCount1 e == 6)).length = 16 ∧\n",
        "    (allEngines.filter (fun e => engineCapCount1 e == 6)).length = 12 ∧\n"
    ],
    "M8_literal_count_seven_back_to_twenty_four": [
        BATCH12,
        "    (seedLiteralEngines.filter (fun e => engineCapCount1 e == 7)).length = 32 ∧\n",
        "    (seedLiteralEngines.filter (fun e => engineCapCount1 e == 7)).length = 24 ∧\n"
    ],
    "M9_rule_obs_count_inflated": [
        BATCH12,
        "  (ruleObservables r).length\n",
        "  (ruleObservables r).length + 1\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class WdpBatch912ObservableMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.originals = {path: path.read_text(encoding="utf-8") for path in (BATCH9, BATCH12)}
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_originals_compile(self):
        for path, text in self.originals.items():
            with self.subTest(path=path.name):
                result = self._compile(text)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (path, old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                original = self.originals[path]
                self.assertEqual(original.count(old), 1, label)
                result = self._compile(original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "WdpBatchObservableMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

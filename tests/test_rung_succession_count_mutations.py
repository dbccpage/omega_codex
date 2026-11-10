"""Statement mutations of RungSuccessionCount that must fail to compile.

Each mutation changes one theorem statement, one hypothesis or one fixture so that a stated
fact becomes false. Gated like the other real-Lean mutation tests. The module imports
RungRoundCounts (and through it RungIso and the WdpBatch modules), so the mutants compile
with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RungSuccessionCount.lean"

MUTATIONS = {
    "M1_size_sub_off_by_one": [
        "changes b h = rungElems r - rungElems b := by",
        "changes b h = rungElems r - rungElems b + 1 := by"
    ],
    "M2_genesis_count_off_by_one": [
        "changes genesisRegime h = rungElems r := by",
        "changes genesisRegime h = rungElems r + 1 := by"
    ],
    "M3_option_form_drops_base": [
        "some (rungElems r - rungElems b) := by",
        "some (rungElems r) := by"
    ],
    "M4_path_free_second_history_from_other_base": [
        "(hr' : replayRung h' b = some r) :\n    changes b h = changes b h'",
        "(hr' : replayRung h' genesisRegime = some r) :\n    changes b h = changes b h'"
    ],
    "M5_order_reversed": [
        "changes b h \u2264 admittingCount h \u2227 admittingCount h \u2264 everyCount h :=",
        "admittingCount h \u2264 changes b h \u2227 admittingCount h \u2264 everyCount h :="
    ],
    "M6_every_readout_trivialised": [
        "F b r = everyCount h := by",
        "F b r = everyCount h - everyCount h := by"
    ],
    "M7_admitting_readout_trivialised": [
        "F b r = admittingCount h := by",
        "F b r = admittingCount h - admittingCount h := by"
    ],
    "M8_changing_restricted_to_genesis": [
        "replayRung h b = some r \u2192 changes b h = F r := by",
        "replayRung h b = some r \u2192 b = genesisRegime \u2192 changes b h = F r := by"
    ],
    "M9_no_return_drops_changing_hypothesis": [
        "(hs : stepRung b e = some b') (hch : b' \u2260 b) (hr : replayRung h b' = some r) :",
        "(hs : stepRung b e = some b') (hr : replayRung h b' = some r) :"
    ],
    "M10_law_fixture_count_three": [
        "changes genesisRegime [.admitDatum, .admitForm 1, .supply 0] = 2 \u2227",
        "changes genesisRegime [.admitDatum, .admitForm 1, .supply 0] = 3 \u2227"
    ],
    "M11_order_fixture_not_strict": [
        "admittingCount [.admitDatum, .supply 0] < everyCount [.admitDatum, .supply 0]",
        "admittingCount [.admitDatum] < everyCount [.admitDatum]"
    ],
    "M13_changes_le_admitting_strict": [
        "changes b h \u2264 admittingCount h := by",
        "changes b h < admittingCount h := by"
    ],
    "M14_no_return_rise_reversed": [
        "rungElems b < rungElems r \u2227 r \u2260 b := by",
        "rungElems r < rungElems b \u2227 r \u2260 b := by"
    ],
    "M15_instance_rise_reversed": [
        "rungElems genesisRegime < rungElems \u27e81, [1], [], [], []\u27e9 \u2227",
        "rungElems \u27e81, [1], [], [], []\u27e9 < rungElems genesisRegime \u2227"
    ],
    "M12_stutter_returns_elsewhere": [
        "replayRung [] baseR2L = some baseR2L := by",
        "replayRung [] baseR2L = some genesisRegime := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RungSuccessionCountMutationTests(unittest.TestCase):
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
            path = tmp / "RungSuccessionCountMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

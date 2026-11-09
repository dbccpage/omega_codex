"""Statement mutations of RequirementChannel that must fail to compile.

Each mutation flips a guard, drops the success condition, or negates a
fixture. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/RequirementChannel.lean"

MUTATIONS = {
    "M1_append_iff_guard_false": [
        "    (step w (.require i j)).reqs = w.reqs ++ [(i, j)] ↔ reqOkB w i j = true := by\n",
        "    (step w (.require i j)).reqs = w.reqs ++ [(i, j)] ↔ reqOkB w i j = false := by\n"
    ],
    "M2_replay_iff_bare_occurrence": [
        "    p ∈ (replay h genesis).reqs ↔ SuccessfulRequire h p := by\n",
        "    p ∈ (replay h genesis).reqs ↔ Event.require p.1 p.2 ∈ h := by\n"
    ],
    "M3_successful_drops_guard": [
        "    h = pre ++ Event.require p.1 p.2 :: post ∧\n      reqOkB (replay pre genesis) p.1 p.2 = true\n",
        "    h = pre ++ Event.require p.1 p.2 :: post\n"
    ],
    "M4_duplicate_guard_passes": [
        "    reqOkB fixtureWorld 0 1 = false ∧\n",
        "    reqOkB fixtureWorld 0 1 = true ∧\n"
    ],
    "M5_failed_occurrence_required": [
        "    (0, 1) ∉ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs ∧\n",
        "    (0, 1) ∈ (replay [Event.require 0 1, .admitTok 10, .admitTok 20] genesis).reqs ∧\n"
    ],
    "M6_growth_with_failed_guard": [
        "    e = Event.require p.1 p.2 ∧ reqOkB (replay h genesis) p.1 p.2 = true := by\n",
        "    e = Event.require p.1 p.2 ∧ reqOkB (replay h genesis) p.1 p.2 = false := by\n"
    ],
    "M7_failed_guard_hyp_flipped": [
        "    (hg : reqOkB w i j = false) : (step w (.require i j)).reqs = w.reqs := by\n",
        "    (hg : reqOkB w i j = true) : (step w (.require i j)).reqs = w.reqs := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RequirementChannelMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "InternalMetatheory"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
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
            path = tmp / "RequirementChannelMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()

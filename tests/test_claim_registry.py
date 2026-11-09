"""Claim registry: the committed artifact is reproduced, and bad inputs are refused without replacing it."""
import hashlib
import importlib.util
import json
import shutil
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT / "research/integration/legacy_2026-11-09"
spec = importlib.util.spec_from_file_location("build_registry", DIR / "build_registry.py")
br = importlib.util.module_from_spec(spec)
spec.loader.exec_module(br)

PIN = "217130a61a1c591d42f746f7508ffa27b6f7b03b"


def _sha(b):
    return hashlib.sha256(b).hexdigest()


class Fixture:
    """A one-unit synthetic input set with a pre-existing output."""

    def __init__(self, tmp, commit="217130a", corrections=None, verified=True):
        self.units = Path(tmp) / "units"
        self.units.mkdir()
        self.wave = Path(tmp) / "wave.json"
        self.wave.write_text("[]")
        self.out = Path(tmp) / "out.json"
        self.out.write_bytes(b"PREVIOUS REGISTRY\n")
        m = {"unit": "U", "repo": "19L57G1", "commit": commit,
             "results": [{"id": "U/a", "statement": "s", "kind": "theorem", "status": "lean_proved",
                          "source": "f.lean:t", "verdict": "REFERENCE"}]}
        v = {"unit": "U", "corrections": corrections if corrections is not None else
             [{"id": "U/a", "field": "status", "old": "lean_proved", "new": "open", "evidence": "e"}]}
        self.write("U.map.json", m)
        entry = {"unit": "U", "status": "verified" if verified else "mapped",
                 "map_sha256": _sha((self.units / "U.map.json").read_bytes())}
        if verified:
            self.write("U.verify.json", v)
            entry["verify_sha256"] = _sha((self.units / "U.verify.json").read_bytes())
        self.manifest = {"sources": {"19L57G1": PIN}, "units": [entry]}
        self.write_manifest()

    def write(self, name, obj):
        (self.units / name).write_text(json.dumps(obj))

    def write_manifest(self):
        self.write("MANIFEST.json", self.manifest)

    def run(self, *extra):
        return br.main(["--units", str(self.units), "--wave", str(self.wave), "--out", str(self.out), *extra])

    def untouched(self):
        return self.out.read_bytes() == b"PREVIOUS REGISTRY\n"


class ClaimRegistryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def test_committed_registry_is_reproduced(self):
        self.assertEqual(br.main(["--check"]), 0)

    def test_committed_coverage_names_unmapped_unit(self):
        reg = json.loads((DIR / "claim_registry.json").read_text(encoding="utf-8"))
        self.assertEqual([g["unit"] for g in reg["coverage_gap"]], ["L57-research-01"])
        self.assertEqual(reg["counts"]["units"], 40)

    def test_valid_correction_is_applied(self):
        f = Fixture(self.tmp)
        self.assertEqual(f.run(), 0)
        claim = json.loads(f.out.read_text())["claims"][0]
        self.assertEqual(claim["result"]["status"], "open")
        self.assertEqual(claim["verification"], "verified")

    def test_missing_maps_refused_and_output_kept(self):
        f = Fixture(self.tmp)
        (f.units / "U.map.json").unlink()
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_empty_manifest_refused(self):
        f = Fixture(self.tmp)
        f.manifest["units"] = []
        f.write_manifest()
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_unlisted_map_refused(self):
        f = Fixture(self.tmp)
        f.write("V.map.json", {"unit": "V"})
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_missing_verifier_refused(self):
        f = Fixture(self.tmp)
        (f.units / "U.verify.json").unlink()
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_corrupt_verifier_refused(self):
        f = Fixture(self.tmp)
        (f.units / "U.verify.json").write_text("{not json")
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_verifier_for_other_unit_refused(self):
        f = Fixture(self.tmp)
        f.write("U.verify.json", {"unit": "W", "corrections": []})
        f.manifest["units"][0]["verify_sha256"] = _sha((f.units / "U.verify.json").read_bytes())
        f.write_manifest()
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_unmatched_correction_refused(self):
        f = Fixture(self.tmp, corrections=[{"id": "U/zzz", "field": "status", "new": "open"}])
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_mismatched_pin_refused(self):
        f = Fixture(self.tmp, commit="deadbeef")
        self.assertNotEqual(f.run(), 0)
        self.assertTrue(f.untouched())

    def test_unverified_unit_is_exposed_not_hidden(self):
        f = Fixture(self.tmp, verified=False)
        self.assertEqual(f.run(), 0)
        reg = json.loads(f.out.read_text())
        self.assertEqual(reg["claims"][0]["verification"], "mapped")
        self.assertEqual(reg["claims"][0]["result"]["status"], "lean_proved")
        self.assertEqual(reg["coverage_gap"][0]["status"], "mapped")

    def test_check_mode_detects_drift(self):
        f = Fixture(self.tmp)
        self.assertEqual(f.run("--check"), 1)
        self.assertTrue(f.untouched())


if __name__ == "__main__":
    unittest.main()

"""Controls for the native build and checkpoint transcripts published with the spine."""
import copy
import gzip
import hashlib
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from audit_lean_sources import CHECKPOINT_FORWARDER_MOVES, PACKAGE, check_scoped_build, current_checkpoint_path, inspect


class SpineBuildReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads((PACKAGE / "checkpoint_verification.json").read_bytes())
        cls.manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
        run = cls.original["source_walk_verification"]
        cls.build_bytes = gzip.decompress((PACKAGE / run["compressed_log"]).read_bytes())
        cls.axioms = (PACKAGE / run["axiom_log"]).read_text(encoding="utf-8")
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        root = Path(directory.name)
        cls.package = root / "fm/lean"
        for recorded in run["scoped_source_paths"]:
            relative = current_checkpoint_path(recorded)
            destination = root / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(PACKAGE.parent.parent / relative, destination)
        config_files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        for name in [*config_files, *CHECKPOINT_FORWARDER_MOVES.values()]:
            (cls.package / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(PACKAGE / name, cls.package / name)
        (cls.package / "verification").mkdir()

    def setUp(self):
        self.receipt = copy.deepcopy(self.original)
        self.run = self.receipt["source_walk_verification"]
        (self.package / self.run["compressed_log"]).write_bytes(gzip.compress(self.build_bytes))
        (self.package / self.run["axiom_log"]).write_bytes(self.axioms.encode("utf-8"))

    def check(self):
        check_scoped_build(self.package, self.manifest, self.receipt)

    def replace_build(self, raw):
        self.run["log_sha256"] = hashlib.sha256(raw).hexdigest()
        (self.package / self.run["compressed_log"]).write_bytes(gzip.compress(raw))

    def test_committed_evidence(self):
        self.check()

    def test_checkpoint_uses_the_relocated_bytes_and_recorded_path(self):
        historical = "fm/lean/math/Computation/CircuitCounting.lean"
        current = current_checkpoint_path(historical)
        proof = self.package.parents[1] / current
        original = proof.read_bytes()
        try:
            proof.write_bytes(original + b"\n-- changed source\n")
            with self.assertRaisesRegex(ValueError, "Scoped build source digest differs"):
                self.check()
        finally:
            proof.write_bytes(original)
        paths = self.run["scoped_source_paths"]
        paths[paths.index(current)] = historical
        paths.sort()
        with self.assertRaisesRegex(ValueError, "Scoped source closure differs"):
            self.check()

    def test_checkpoint_binds_the_u1_import_at_its_current_path(self):
        recorded = "fm/lean/LegacyImports/Eschaton.lean"
        active = "fm/lean/U1/Eschaton.lean"
        self.assertIn(active, self.run["scoped_source_paths"])
        self.assertEqual(current_checkpoint_path(recorded), active)
        source = self.package.parents[1] / active
        original = source.read_bytes()
        try:
            source.write_bytes(b"import ContextProgram\n")
            with self.assertRaisesRegex(ValueError, "Scoped build source digest differs"):
                self.check()
        finally:
            source.write_bytes(original)
        self.run["scoped_source_paths"].remove(active)
        self.run["scoped_source_paths"].append(recorded)
        self.run["scoped_source_paths"].sort()
        with self.assertRaisesRegex(ValueError, "Build configuration changed: lakefile.toml"):
            self.check()

    def test_relocated_dyadic_proof_and_published_import_are_bound(self):
        old = "WitnessedDifference/F2/DyadicSchedules.lean"
        new = "WitnessedDifference/DyadicSchedules.lean"
        self.assertIn("fm/lean/" + new, self.run["scoped_source_paths"])
        self.assertIn("fm/lean/ImportAliases/" + old, self.run["scoped_source_paths"])
        self.assertEqual(current_checkpoint_path("fm/lean/" + old), "fm/lean/" + new)
        self.assertEqual(current_checkpoint_path("fm/lean/ImportAliases/" + old), "fm/lean/Compatibility/" + old)
        self.assertFalse((self.package / "ImportAliases").exists())
        self.assertFalse((self.package / old).exists())
        for path, error in (
            (self.package / new, "Scoped build source digest differs"),
            (self.package / "Compatibility" / old, "compatibility import differs"),
        ):
            with self.subTest(path=path):
                original = path.read_bytes()
                try:
                    path.write_bytes(original + b"\n-- edited import or proof\n")
                    with self.assertRaisesRegex(ValueError, error):
                        self.check()
                finally:
                    path.write_bytes(original)

    def test_only_the_recorded_checkpoint_math_root_may_move(self):
        lakefile = self.package / "lakefile.toml"
        original = lakefile.read_bytes()
        try:
            for changed in (original.replace(b'srcDir = "Math"', b'srcDir = "math"'), original + b"\n# other edit\n"):
                lakefile.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, "Build configuration changed: lakefile.toml"):
                    self.check()
        finally:
            lakefile.write_bytes(original)

    def test_build_digest_and_job_count(self):
        self.run["log_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "transcript digest"):
            self.check()
        self.run["log_sha256"] = hashlib.sha256(self.build_bytes).hexdigest()
        self.run["jobs"] += 1
        with self.assertRaisesRegex(ValueError, "successful job count"):
            self.check()

    def test_rehashed_failed_build(self):
        lines = self.build_bytes.splitlines()
        lines[-1] = b"Build failed."
        self.replace_build(b"\n".join(lines) + b"\n")
        with self.assertRaisesRegex(ValueError, "successful job count"):
            self.check()
        self.replace_build(b"\n".join([*lines, self.build_bytes.splitlines()[-1]]))
        with self.assertRaisesRegex(ValueError, "failed or additional build"):
            self.check()

    def test_rehashed_command_still_requires_the_repair_target(self):
        self.run["command"].remove("+InverseMaps")
        with self.assertRaisesRegex(ValueError, "transcript command"):
            self.check()
        # InverseMaps is also imported transitively. Dropping its explicit check
        # can leave the very same source closure and a self-consistent transcript.
        lines = self.build_bytes.splitlines()
        lines[0] = " ".join(self.run["command"]).encode()
        self.replace_build(b"\n".join(lines) + b"\n")
        with self.assertRaisesRegex(ValueError, r"omitted required targets.*\+InverseMaps"):
            self.check()

    def test_rehashed_axiom_substitution(self):
        phrase = "does not depend on any axioms"
        self.assertIn(phrase, self.axioms)
        changed = self.axioms.replace(phrase, "depends on axioms: [propext]", 1).encode()
        (self.package / self.run["axiom_log"]).write_bytes(changed)
        self.run["axiom_log_sha256"] = hashlib.sha256(changed).hexdigest()
        with self.assertRaisesRegex(ValueError, "axiom names, sets, or count"):
            self.check()

    def test_imported_finite_weights_are_in_the_build_receipt(self):
        source = "lean4/Tfqm/LggrFiniteResults.lean"
        self.assertIn(source, self.run["scoped_source_paths"])
        self.run["scoped_source_paths"].remove(source)
        with self.assertRaisesRegex(ValueError, "Scoped source closure differs"):
            self.check()

    def test_false_census_disagrees_with_actual_corpus(self):
        self.run["flat_audit"]["source_files"] -= 1
        original_read = Path.read_bytes

        def read(path):
            if path == PACKAGE / "checkpoint_verification.json":
                return json.dumps(self.receipt).encode()
            return original_read(path)

        with patch.object(Path, "read_bytes", read), self.assertRaisesRegex(ValueError, "receipt census differs"):
            inspect(PACKAGE)


if __name__ == "__main__":
    unittest.main()

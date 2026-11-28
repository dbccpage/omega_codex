"""Regression for PR604's documented ID-preserving move workflow.

Run as a scoped unittest module from the repository root.
The test asserts desired behavior and fails on efb2a7c2280e9a4.
"""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from governance.rust.math_ownership import census as c


class IdentityRegressions(unittest.TestCase):
    def test_carried_id_does_not_collide_when_former_path_is_reused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            out = root / "governance/rust/math_ownership"
            out.mkdir(parents=True)
            names = ["census.py", "requirements.txt", "file_record.schema.json", "exclusions.json"]
            names.extend(p.relative_to(c.HERE).as_posix() for p in (c.HERE / "tests").glob("test*.py"))
            for name in names:
                target = out / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(c.HERE / name, target)
            source = root / "code/rust/a.rs"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"pub fn original() {}\n")
            c.run(root, "git", "init", "-q")
            # Cargo is unrelated to ID allocation; use empty declared targets.
            # HERE points to the actual fixture copy of the scanner/tool inputs.
            with patch.object(c, "HERE", out), patch.object(c, "cargo_targets", return_value=[]):
                baseline = c.collect(root, out, "fixture", "fixture")
                original = json.loads(baseline["files.jsonl"])
                for name, data in baseline.items():
                    (out / name).write_bytes(data)
                moved = root / "code/rust/math/a.rs"
                moved.parent.mkdir(parents=True)
                source.rename(moved)
                original["path"] = "code/rust/math/a.rs"
                (out / "files.jsonl").write_bytes(c.encode(original))
                source.write_bytes(b"pub fn unrelated_new_file() {}\n")
                try:
                    regenerated = c.collect(root, out, "fixture", "fixture")
                except c.CensusError as error:
                    self.fail(f"A valid move and path reuse must refresh successfully: {error}")
                records = [json.loads(line) for line in regenerated["files.jsonl"].splitlines()]
                ids = {record["path"]: record["file_id"] for record in records}
                self.assertEqual(ids["code/rust/math/a.rs"], original["file_id"])
                self.assertNotEqual(ids["code/rust/a.rs"], ids["code/rust/math/a.rs"])
                (out / "files.jsonl").write_bytes(regenerated["files.jsonl"])
                again = c.collect(root, out, "fixture", "fixture")
                self.assertEqual(again["files.jsonl"], regenerated["files.jsonl"])


if __name__ == "__main__":
    unittest.main()

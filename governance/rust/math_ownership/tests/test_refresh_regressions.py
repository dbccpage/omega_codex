"""Bounds and refresh-integrity checks for the review repairs."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from governance.rust.math_ownership import census as c


class RefreshRegressions(unittest.TestCase):
    def test_identity_allocation_reserves_all_carried_ids(self):
        a = "code/rust/a.rs"
        inputs = {a: b"new", "code/rust/math/a.rs": b"moved", "code/rust/other.rs": b"other"}
        previous = {
            "code/rust/math/a.rs": "rust:" + str(c.uuid.uuid5(c.NAMESPACE, a)),
            "code/rust/other.rs": "rust:" + str(c.uuid.uuid5(c.NAMESPACE, a + "\0" + "1")),
        }
        rows = c.make_records(inputs, [], {}, previous)
        ids = {r["path"]: r["file_id"] for r in rows}
        self.assertEqual(len(set(ids.values())), 3)
        self.assertEqual(ids["code/rust/math/a.rs"], previous["code/rust/math/a.rs"])
        self.assertEqual(ids["code/rust/other.rs"], previous["code/rust/other.rs"])
        self.assertEqual(rows, c.make_records(dict(reversed(list(inputs.items()))), [], {}, previous))

    def test_recursive_source_routes_are_bounded_separately_from_contexts(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            inputs = {"code/rust/lib.rs": b"mod a;",
                      "code/rust/a.rs": b'#[path="a.rs"] mod again;'}
            refs = c.References(root, inputs)
            targets = [{"path": "code/rust/lib.rs", "package": "fixture",
                        "manifest": "code/rust/Cargo.toml", "target": "lib:fixture"}]
            members = refs.memberships(targets)
            self.assertEqual(set(members), set(inputs))
            self.assertIn("recursive_source_reference", {i["reason"] for i in refs.records()[1]})
            self.assertLessEqual(len(refs.cache), 2)

    def test_other_checkout_root_is_rejected_before_enumeration(self):
        with tempfile.TemporaryDirectory() as name:
            result = subprocess.run([sys.executable, str(c.HERE / "census.py"), "--root", name],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("--root must match that checkout", result.stderr)

    def test_concurrent_ledger_edit_aborts_collection(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            out = root / "governance/rust/math_ownership"
            out.mkdir(parents=True)
            names = ["census.py", "requirements.txt", "file_record.schema.json", "exclusions.json"]
            names.extend(p.relative_to(c.HERE).as_posix() for p in (c.HERE / "tests").glob("test*.py"))
            for filename in names:
                target = out / filename
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(c.HERE / filename, target)
            source = root / "code/rust/a.rs"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"pub fn original() {}")
            c.run(root, "git", "init", "-q")
            with patch.object(c, "HERE", out), patch.object(c, "cargo_targets", return_value=[]):
                baseline = c.collect(root, out, "fixture", "fixture")
                c.publish(out, baseline, None)
                original_snapshot = c.snapshot
                calls = 0
                edited = b'{"review":"completed by another reviewer"}\n'
                def snapshot(root, paths):
                    nonlocal calls
                    calls += 1
                    if calls == 2:
                        (out / "files.jsonl").write_bytes(edited)
                    return original_snapshot(root, paths)
                with patch.object(c, "snapshot", snapshot):
                    with self.assertRaisesRegex(c.CensusError, "Input ledger changed during census"):
                        c.collect(root, out, "fixture", "fixture")
                self.assertEqual((out / "files.jsonl").read_bytes(), edited)

    def test_concurrent_ledger_edit_aborts_publication(self):
        with tempfile.TemporaryDirectory() as name:
            out = Path(name)
            old, edited = b"unreviewed", b"reviewed concurrently"
            (out / "files.jsonl").write_bytes(edited)
            with self.assertRaisesRegex(c.CensusError, "Input ledger changed before publication"):
                c.publish(out, {"files.jsonl": b"replacement", "census_manifest.json": b"complete"}, old)
            self.assertEqual((out / "files.jsonl").read_bytes(), edited)
            self.assertFalse((out / "census_manifest.json").exists())
            self.assertEqual([p.name for p in out.iterdir()], ["files.jsonl"])


if __name__ == "__main__":
    unittest.main()

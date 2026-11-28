"""Adversarial census checks on isolated repositories and Rust source graphs."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from governance.rust.math_ownership import census as c


class CensusTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        (self.root / "code/rust").mkdir(parents=True)
        self.policy = json.loads((c.HERE / "exclusions.json").read_bytes())
        self.schema = json.loads((c.HERE / "file_record.schema.json").read_bytes())

    def put(self, name, data=b"pub fn f() {}\n"):
        path = self.root / "code/rust" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return "code/rust/" + name

    def git(self, *args):
        return c.run(self.root, "git", *args)

    def test_hidden_ignored_loose_and_cache_reconciliation(self):
        self.git("init", "-q")
        (self.root / ".gitignore").write_text("*.rs\n", encoding="utf-8")
        authored = {self.put(".hidden/space name.rs"), self.put("loose.rs"),
                    self.put("tests/fixture.rs"), self.put("Cargo.toml", b"[workspace]\n")}
        self.put("target/debug/deps/generated.rs")
        self.put("nested/.lake/packages/dependency.rs")
        paths, roots, links = c.discover(self.root, self.policy)
        self.assertEqual(paths, authored)
        self.assertEqual({r["path"] for r in roots}, {"code/rust/target", "code/rust/nested/.lake"})
        self.assertEqual(links, [])
        rows, ignored_cache = c.reconcile(self.root, paths, self.policy)
        self.assertEqual(sum(r["git_status"] == "ignored" for r in rows), 3)
        self.assertEqual(len(ignored_cache), 2)

    def test_missing_tracked_source_fails_independent_census(self):
        self.git("init", "-q")
        path = self.put("lost.rs")
        self.git("add", path)
        (self.root / path).unlink()
        with self.assertRaisesRegex(c.CensusError, "Independent census differs"):
            c.reconcile(self.root, set(), self.policy)

    def test_unreadable_file_is_fatal(self):
        name = self.put("denied.rs")
        original = Path.read_bytes
        def read(path):
            if path == self.root / name:
                raise PermissionError("denied")
            return original(path)
        with patch.object(Path, "read_bytes", read):
            with self.assertRaises(PermissionError):
                c.snapshot(self.root, {name})

    def test_changed_during_read_is_fatal(self):
        name = self.put("changing.rs")
        original = Path.read_bytes
        def read(path):
            data = original(path)
            path.write_bytes(data + b"// changed\n")
            return data
        with patch.object(Path, "read_bytes", read):
            with self.assertRaisesRegex(c.CensusError, "Changed while reading"):
                c.snapshot(self.root, {name})

    def test_directory_links_and_broken_links_fail(self):
        self.put("real/ok.rs")
        link = self.root / "code/rust/alias"
        try:
            link.symlink_to(self.root / "code/rust/real", target_is_directory=True)
        except OSError:
            # Windows junction exercises the same reparse-point rejection.
            result = subprocess.run(["cmd", "/c", "mklink", "/J", str(link),
                                     str(self.root / "code/rust/real")], capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
        with self.assertRaisesRegex(c.CensusError, "Directory or out-of-scope link"):
            c.discover(self.root, self.policy)
        link.rmdir() if not link.is_symlink() else link.unlink()

    def target(self, path, package="a", kind="lib"):
        return {"package": package, "manifest": f"code/rust/{package}/Cargo.toml",
                "target": kind + ":" + package, "kind": [kind], "path": path,
                "required_features": []}

    def test_shared_roots_path_inline_cfg_and_literal_include(self):
        root = self.put("shared/entry.rs", b'''
// mod phantom;
const S: &str = "mod phantom;";
#[path = "../common.rs"] mod common;
#[cfg(test)] mod tests;
mod nested { mod leaf; }
include!("body.rs");
''')
        common = self.put("common.rs")
        tests = self.put("shared/tests.rs")
        leaf = self.put("shared/nested/leaf.rs")
        body = self.put("shared/body.rs")
        inputs = c.snapshot(self.root, {root, common, tests, leaf, body})
        refs = c.References(self.root, inputs)
        members = refs.memberships([self.target(root), self.target(root, "b")])
        self.assertEqual(set(members), set(inputs))
        self.assertEqual({m["package"] for m in members[common]}, {"a", "b"})
        self.assertTrue(all(m["status"] == "unresolved" for m in members[tests]))
        self.assertTrue(all(m["status"] == "resolved" for m in members[root]))
        edges, issues = refs.records()
        self.assertEqual(len(edges), 4)
        self.assertEqual(issues, [])

    def test_nested_module_directory_and_raw_path(self):
        root = self.put("lib.rs", b'mod a;\n')
        a = self.put("a.rs", b'mod b;\n#[path = r"special.rs"] mod special;\n')
        b = self.put("a/b.rs")
        special = self.put("special.rs")
        inputs = c.snapshot(self.root, {root, a, b, special})
        refs = c.References(self.root, inputs)
        self.assertEqual(set(refs.memberships([self.target(root)])), set(inputs))

    def test_macro_include_missing_module_and_syntax_gaps_are_explicit(self):
        root = self.put("lib.rs", b'''
#[cfg_attr(feature = "alternate", path = "alternate.rs")] mod absent;
include!(concat!(env!("OUT_DIR"), "/generated.rs"));
macro_rules! make_mod { () => { mod hidden; } }
fn invalid(
''')
        refs = c.References(self.root, c.snapshot(self.root, {root}))
        refs.memberships([self.target(root)])
        reasons = {r["reason"] for r in refs.records()[1]}
        self.assertTrue({"cfg_attr_requires_review", "module_missing",
                         "include_expression_unresolved", "macro_expansion_not_evaluated",
                         "syntax_error_or_parser_gap"} <= reasons)

    def test_ambiguous_modules_never_imply_resolved_membership(self):
        root = self.put("lib.rs", b"mod x;")
        x = self.put("x.rs")
        xmod = self.put("x/mod.rs")
        refs = c.References(self.root, c.snapshot(self.root, {root, x, xmod}))
        members = refs.memberships([self.target(root)])
        self.assertEqual(members[x][0]["status"], "unresolved")
        self.assertIn("module_ambiguous", {r["reason"] for r in refs.records()[1]})

    def test_ids_distinguish_identical_copies_and_survive_content_edits(self):
        a, b = self.put("a.rs"), self.put("b.rs")
        inputs = c.snapshot(self.root, {b, a})
        records = c.make_records(inputs, [], {}, {})
        c.validate_records(records, self.schema)
        self.assertNotEqual(records[0]["file_id"], records[1]["file_id"])
        ids = {r["path"]: r["file_id"] for r in records}
        inputs[a] = b"changed"
        rerun = c.make_records(inputs, [], {}, ids)
        self.assertEqual([r["file_id"] for r in records], [r["file_id"] for r in rerun])
        self.assertNotEqual(records[0]["sha256"], rerun[0]["sha256"])
        self.assertEqual(c.encode(records), c.encode(copy.deepcopy(records)))

    def test_unaudited_rows_reject_review_coverage_and_duplicate_corruption(self):
        path = self.put("loose.rs")
        row = c.make_records(c.snapshot(self.root, {path}), [], {}, {})[0]
        for mutate in (
            lambda r: r.update(classification="pure_math"),
            lambda r: r.update(dirty=False),
            lambda r: r["review"].update(actual_behavior="looks good"),
            lambda r: r["coverage"].update(eligible=False),
            lambda r: r.update(name="wrong.rs"),
        ):
            bad = copy.deepcopy(row)
            mutate(bad)
            with self.assertRaises(c.CensusError):
                c.validate_records([bad], self.schema)
        with self.assertRaises(c.CensusError):
            c.validate_records([row, row], self.schema)

    def test_cargo_metadata_shared_root_and_automatic_target_discovery(self):
        (self.root / "code/rust/Cargo.toml").write_text(
            '[workspace]\nmembers=["a"]\nresolver="2"\n', encoding="utf-8")
        (self.root / "code/rust/a").mkdir()
        (self.root / "code/rust/a/Cargo.toml").write_text(
            '[package]\nname="census_fixture"\nversion="0.1.0"\nedition="2021"\n'
            '[lib]\npath="../shared.rs"\n', encoding="utf-8")
        shared = self.put("shared.rs")
        test = self.put("a/tests/external.rs")
        self.git("init", "-q")
        # No dependencies: metadata --locked still needs an initial lockfile.
        self.git("status", "--porcelain")
        c.run(self.root, "cargo", "generate-lockfile", "--offline",
              "--manifest-path", "code/rust/Cargo.toml")
        inputs = c.snapshot(self.root, c.discover(self.root, self.policy)[0])
        targets = c.cargo_targets(self.root, inputs)
        self.assertEqual({t["path"] for t in targets}, {shared, test})
        self.assertEqual(c.role_for(test, targets, []), "integration_test")

    def test_persistent_change_between_snapshots_fails_without_publication(self):
        self.git("init", "-q")
        name = self.put("a.rs")
        out = self.root / "governance/rust/math_ownership"
        out.mkdir(parents=True)
        for file in ("exclusions.json", "file_record.schema.json"):
            (out / file).write_bytes((c.HERE / file).read_bytes())
        original = c.snapshot
        calls = 0
        def snapshot(root, paths):
            nonlocal calls
            calls += 1
            if calls == 2:
                (root / name).write_bytes(b"changed between snapshots")
            return original(root, paths)
        with patch.object(c, "cargo_targets", return_value=[]), patch.object(c, "snapshot", snapshot):
            with self.assertRaisesRegex(c.CensusError, "Sources changed during census"):
                c.collect(self.root, out, "fixture", "fixture")
        self.assertFalse((out / "census_manifest.json").exists())


if __name__ == "__main__":
    unittest.main()

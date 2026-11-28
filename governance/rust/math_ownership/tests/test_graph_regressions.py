"""Compiler-backed regressions adapted from the PR604 review bundle.

Every case compiles as a tiny standalone Rust library when RUSTC_FOR_REVIEW
names a compiler. Compilation requires no Cargo, dependencies, or downloads.
The graph assertions are the desired behavior and fail on efb2a7c2280e9a4.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


from governance.rust.math_ownership import census as c


class GraphRegressions(unittest.TestCase):
    def scan(self, files):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name).resolve()
            inputs = {}
            for path, source in files.items():
                name = "code/rust/" + path
                destination = root / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_text(source, encoding="utf-8")
                inputs[name] = destination.read_bytes()
            compiler = os.environ.get("RUSTC_FOR_REVIEW")
            if compiler:
                result = subprocess.run(
                    [compiler, "--edition=2021", "--crate-type=lib",
                     str(root / "code/rust/lib.rs"), "-o", str(root / "fixture.rlib")],
                    capture_output=True, text=True,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
            refs = c.References(root, inputs)
            target = {"path": "code/rust/lib.rs", "package": "fixture",
                      "manifest": "code/rust/Cargo.toml", "target": "lib:fixture",
                      "kind": ["lib"], "required_features": []}
            memberships = refs.memberships([target])
            edges, issues = refs.records()
            return set(memberships), edges, issues

    def test_comments_preserve_path_attribute(self):
        for comment in ("// ordinary comment", "/* ordinary comment */", "/// Documentation"):
            with self.subTest(comment=comment):
                members, edges, issues = self.scan({
                    "lib.rs": '#[path="actual.rs"]\n' + comment + '\nmod child;\npub fn f()->u8{child::VALUE}',
                    "actual.rs": "pub const VALUE:u8=1;",
                    "child.rs": 'compile_error!("scanner-only wrong route");',
                })
                self.assertIn("code/rust/actual.rs", members)
                self.assertNotIn("code/rust/child.rs", members)

    def test_explicit_path_module_uses_parent_for_children(self):
        members, edges, issues = self.scan({
            "lib.rs": '#[path="actual/outer.rs"] mod m;\npub fn f()->u8{m::VALUE}',
            "actual/outer.rs": "mod child; pub const VALUE:u8=child::VALUE;",
            "actual/child.rs": "pub const VALUE:u8=1;",
            "actual/outer/child.rs": 'compile_error!("scanner-only wrong route");',
        })
        self.assertIn("code/rust/actual/child.rs", members)
        self.assertNotIn("code/rust/actual/outer/child.rs", members)

    def test_inline_path_starts_at_physical_file_parent(self):
        members, edges, issues = self.scan({
            "lib.rs": "mod outer; pub fn f()->u8{outer::VALUE}",
            "outer.rs": '#[path="actual"] mod inner { mod child; pub const VALUE:u8=child::VALUE; }\npub const VALUE:u8=inner::VALUE;',
            "actual/child.rs": "pub const VALUE:u8=1;",
            "outer/actual/child.rs": 'compile_error!("scanner-only wrong route");',
        })
        self.assertIn("code/rust/actual/child.rs", members)
        self.assertNotIn("code/rust/outer/actual/child.rs", members)

    def test_include_updates_child_module_directory(self):
        members, edges, issues = self.scan({
            "lib.rs": 'include!("pieces/body.rs"); pub fn f()->u8{child::VALUE}',
            "pieces/body.rs": "mod child;",
            "pieces/child.rs": "pub const VALUE:u8=1;",
            "child.rs": 'compile_error!("scanner-only wrong route");',
        })
        self.assertIn("code/rust/pieces/child.rs", members)
        self.assertNotIn("code/rust/child.rs", members)

    def test_shared_file_is_scanned_in_each_directory_context(self):
        members, edges, issues = self.scan({
            "lib.rs": 'mod outer; #[path="outer.rs"] mod alias;\npub const A:[();1]=[();outer::VALUE];\npub const B:[();2]=[();alias::VALUE];',
            "outer.rs": "mod child; pub const VALUE:usize=child::VALUE;",
            "outer/child.rs": "pub const VALUE:usize=1;",
            "child.rs": "pub const VALUE:usize=2;",
        })
        self.assertIn("code/rust/outer/child.rs", members)
        self.assertIn("code/rust/child.rs", members)


if __name__ == "__main__":
    unittest.main()

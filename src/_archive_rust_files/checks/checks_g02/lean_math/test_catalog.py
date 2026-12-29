"""Public directory catalog acceptance tests. Pass a built lean_math executable."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from test_scan import BASE, FERMAT, PREFIX, commit, run

CLI = None
PIN = b"leanprover/lean4:v4.33.0\n"
TARGET = "code/rust/math/number_theory/"


class CatalogTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        run("git", "init", "-q", cwd=self.repo)
        run("git", "config", "core.autocrlf", "false", cwd=self.repo)
        self.put("lean-toolchain", PIN)
        self.saved = self.repo / ".git/saved.jsonl"
        self.summary = self.repo / ".git/summary.json"

    def put(self, path, data):
        dest = self.repo / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)

    def scan(self, root, *flags, cwd=None, env=None, success=True):
        cmd = [CLI, "scan", "--revision", "HEAD", "--root", root, *flags]
        result = subprocess.run(cmd, cwd=cwd or self.repo, env=env, capture_output=True)
        if success:
            self.assertEqual(result.returncode, 0, result.stderr.decode())
            return result.stdout
        self.assertNotEqual(result.returncode, 0)
        return result.stderr

    def test_tree_and_replay(self):
        content = "import Missing.Extension\r\nnamespace N\r\nprivate def α := 3\r\nend N\r\n".encode()
        self.put("Math/One.lean", content)
        self.put("Math/nested/É.lean", content)
        self.put("Math/nested/lean-toolchain", b"package-test\n")
        self.put("Math/bad.lean", b"def early := 1\n???\ndef later := 2\n")
        self.put("Math/lakefile.lean", b"")
        self.put("Math/extra.txt", b"unrelated\n")
        self.put("outside.lean", content)
        commit(self.repo, "tree fixture")
        data = self.scan("Math", "--summary", self.summary)
        self.saved.write_bytes(data)
        records = list(map(json.loads, data.splitlines()))
        self.assertEqual([r["source"]["path"] for r in records],
                         ["Math/One.lean", "Math/bad.lean", "Math/lakefile.lean", "Math/nested/É.lean"])
        one, partial, package, duplicate = records
        self.assertEqual(one["source"]["git_blob"], duplicate["source"]["git_blob"])
        self.assertEqual(one["source"]["package_toolchain"]["pin"], PIN.decode().strip())
        self.assertEqual(duplicate["source"]["package_toolchain"], {"path": "Math/nested/lean-toolchain", "pin": "package-test"})
        self.assertEqual(one["source"]["imports"], ["Missing.Extension"])
        self.assertTrue(one["source"]["implicit_init"])
        self.assertEqual(one["placement"]["status"], "unresolved")
        self.assertEqual(duplicate["placement"]["physical_directory"], "nested")
        self.assertEqual(one["declarations"], duplicate["declarations"])
        decl, = one["declarations"]
        self.assertEqual((decl["line"], decl["name"], decl["disposition"]), (3, "N.α", "pending_definitions"))
        self.assertEqual(content[decl["start_byte"]:decl["end_byte"]].decode(), "private def α := 3")
        self.assertEqual(partial["parse"]["status"], "partial")
        self.assertTrue(partial["parse"]["diagnostics"])
        self.assertEqual([r["name"] for r in partial["declarations"]], ["early", "later"])
        self.assertEqual(package["source"]["role"], "package")
        self.assertEqual(package["declarations"], [])
        summary = json.loads(self.summary.read_bytes())
        self.assertEqual(summary["catalog_sha256"], hashlib.sha256(data).hexdigest())
        self.assertEqual(summary["source"]["unique_lean_blobs"], 3)
        self.assertEqual([summary["totals"][k] for k in ("files", "partial_files", "zero_declaration_files",
                                                        "package_files", "pending_definitions")], [4, 1, 1, 1, 4])
        self.put("Math/One.lean", b"def dirty := 42\n")
        self.assertEqual(self.scan("Math", "--check", self.saved, cwd=self.repo / "Math"), data)
        self.assertEqual(json.loads(self.scan("Math/nested")), duplicate | {
            "placement": duplicate["placement"] | {"subject": ".", "physical_directory": "."}})
        self.assertEqual(len(self.scan(".").splitlines()), 5)
        self.assertEqual(self.scan("Math", "--path", "outside.lean", success=False).count(b"--root"), 1)
        self.assertIn(b"directory", self.scan("outside.lean", success=False))
        self.assertIn(b"trailing", self.check_bad_bytes(data + b"\n"))
        self.assertIn(b"differs", self.check_bad_bytes(data[:-2]))
        self.saved.write_bytes(data)
        self.assertIn(b"different paths", self.scan("Math", "--check", self.saved, "--summary", self.saved, success=False))
        commit(self.repo, "change tracked definition")
        for change in ("changed", "added", "deleted"):
            if change == "added":
                self.put("Math/add.lean", b"def a := 0\n")
                commit(self.repo, change)
            if change == "deleted":
                (self.repo / "Math/add.lean").unlink()
                commit(self.repo, change)
            self.assertIn(b"differs", self.scan("Math", "--check", self.saved, "--summary", self.summary, success=False))
            self.assertEqual(json.loads(self.summary.read_bytes()), summary)
            current = self.scan("Math")
            self.assertNotEqual(data, current)
            self.saved.write_bytes(current)
            data = current

    def check_bad_bytes(self, value):
        self.saved.write_bytes(value)
        return self.scan("Math", "--check", self.saved, success=False)

    def test_large_and_small_directory_modes_agree(self):
        root = "fm/lean/Math"
        content = "namespace N\r\nnoncomputable def α := 3\r\nend N\r\n".encode()
        self.put(root + "/a/one.lean", content)
        for i in range(255):
            self.put(f"{root}/b/{i:03}.lean", content)
        self.put(root + "/empty/notes.md", b"no Lean sources\n")
        commit(self.repo, "same syntax across native and interpreted catalogs")
        small = self.scan(root + "/a")
        bulk = self.scan(root, "--summary", self.summary)
        self.assertEqual(bulk.splitlines(keepends=True)[0], small)
        self.assertEqual(json.loads(small)["declarations"][0]["disposition"], "noncomputable_definitions")
        self.saved.write_bytes(bulk)
        result = run(sys.executable, Path(__file__).with_name("check_catalog.py").resolve(),
                     self.saved, self.summary, cwd=self.repo)
        self.assertIn(b"Verified 256 Git paths, 256 declaration spans", result)
        self.assertEqual(self.scan(root + "/empty", "--summary", self.summary), b"")
        summary = json.loads(self.summary.read_bytes())
        self.assertEqual(summary["catalog_sha256"], hashlib.sha256(b"").hexdigest())
        self.assertEqual(summary["source"]["tracked_lean_paths"], 0)

    def review_fixture(self):
        for path in (FERMAT, TARGET + "fermat.rs", TARGET + "fermat_values.tsv",
                     TARGET + "fermat_translation.json", TARGET + "fermat_translation_v2.json"):
            self.put(path, run("git", "show", f"{BASE}:{path}"))
        commit(self.repo, "reviewed group with its shipped output")

    def test_registry_eligibility_and_artifacts(self):
        self.review_fixture()
        root = "fm/lean/Math"
        rows = json.loads(self.scan(root, "--summary", self.summary))["declarations"]
        summary = json.loads(self.summary.read_bytes())
        self.assertEqual(summary["totals"]["checked_mappings"], 2)
        self.assertEqual(summary["totals"]["exporter_rejections"], 13)
        self.assertEqual(summary["totals"]["equations_without_mapping"], 1)
        self.assertEqual(summary["accepted_without_mapping"][0]["name"], PREFIX + "fact")
        for name, fn in [("fermatNum", "fermat_num"), ("fermatProd", "fermat_product")]:
            mapping, = [r["translation"] for r in rows if r["name"] == PREFIX + name]
            self.assertEqual(mapping["rust_symbol"], "engine_number_theory::fermat::" + fn)
            self.assertEqual(mapping["export"]["axioms"], [])
            self.assertEqual(len(mapping["evidence"]["receipts"]), 2)
            self.assertEqual(mapping["evidence"]["samples"]["count"], 12)
        rust = self.repo / (TARGET + "fermat.rs")
        rust.write_bytes(rust.read_bytes() + b"\n")
        commit(self.repo, "changed mapping artifact")
        self.assertIn(b"regenerated bytes differ", self.scan(root, success=False))
        # A registered alias outside --root must still disqualify this source.
        alias = "fm/lean/math/number_theory/FermatPrimes.lean"
        self.put(alias, (self.repo / FERMAT).read_bytes())
        commit(self.repo, "second registry path")
        result = json.loads(self.scan(root))
        self.assertEqual(result["source"]["review"], "ambiguous_paths")
        self.assertFalse(any(r["disposition"] == "checked_mappings" for r in result["declarations"]))
        (self.repo / alias).unlink()
        self.put(FERMAT, (self.repo / FERMAT).read_bytes() + b"\n")
        commit(self.repo, "different source digest")
        result = json.loads(self.scan(root))
        self.assertEqual(result["source"]["review"], "digest_mismatch")
        self.assertFalse(any(r["disposition"] == "checked_mappings" for r in result["declarations"]))

    def test_placement_evidence_at_a_real_commit(self):
        project = Path(run("git", "rev-parse", "--show-toplevel").decode().strip())
        records = run(CLI, "scan", "--revision", BASE, "--root", "fm/lean/Math/ComparatorChallenges", cwd=project / "code")
        mub, = [json.loads(r) for r in records.splitlines() if json.loads(r)["source"]["path"].endswith("/MUBSix.lean")]
        place = mub["placement"]
        self.assertEqual((place["decision"], place["subject"], place["status"]), ("place", "Analysis", "confirmed"))
        self.assertEqual(place["physical_directory"], "ComparatorChallenges")
        self.assertIn("MutuallyUnbiased", place["evidence"])
        self.assertEqual(place["required_path"], "ComparatorChallenges/MUBSix.lean")

    @unittest.skipIf(os.name == "nt", "POSIX executable fault injection")
    def test_interrupted_and_partial_parser(self):
        self.review_fixture()
        scripts = self.repo / ".git/bin"
        scripts.mkdir()
        wrapper = scripts / "lean"
        real = shutil.which("lean")
        wrapper.write_text(f"""#!{sys.executable}
import json, os, sys
if 'index-stdin' in sys.argv:
    if os.environ.get('PARTIAL') != '1':
        sys.exit(18)
    for line in sys.stdin:
        print(json.dumps({{'path':'Source.lean','imports':[], 'implicit_init':True,'diagnostics':[],
              'stock_parser_errors':1,'unindexed':[],'declarations':[]}}), flush=True)
else:
    os.execv({real!r}, [{real!r}, *sys.argv[1:]])
""")
        wrapper.chmod(0o755)
        env = dict(os.environ, PATH=str(scripts) + os.pathsep + os.environ["PATH"])
        self.assertIn(b"Lean index worker", self.scan("fm/lean/Math", "--summary", self.summary, env=env, success=False))
        self.assertFalse(self.summary.exists())
        record = json.loads(self.scan("fm/lean/Math", env=dict(env, PARTIAL="1")))
        self.assertEqual(record["source"]["review"], "reviewed")
        self.assertEqual(record["parse"]["status"], "partial")
        self.assertEqual(record["declarations"], [])


if __name__ == "__main__":
    CLI = str(Path(sys.argv.pop(1)).resolve(strict=True))
    unittest.main()

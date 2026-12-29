"""Exercise the built public CLI. Run from the repository with lean on PATH."""

import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path


BASE = "30f151150780ac0669f06fff0af41d65627da3ae"
FERMAT = "fm/lean/Math/NumberTheory/FermatPrimes.lean"
PREFIX = "OmegaCodex.NumberTheory.FermatPrimes."
CLI = None


def run(*args, cwd=None):
    result = subprocess.run(args, cwd=cwd, capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}: {result.stderr.decode()}")
    return result.stdout


def commit(repo, message):
    run("git", "add", ".", cwd=repo)
    run("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "commit", "-qm", message, cwd=repo)


def scan_args(revision, path, *extra):
    return [CLI, "scan", "--revision", revision, "--path", path, *extra]


class ScanTest(unittest.TestCase):
    def test_fermat_at_work_order_revision(self):
        root = Path(run("git", "rev-parse", "--show-toplevel").decode().strip())
        args = scan_args(BASE, FERMAT)
        data = run(*args, cwd=root)
        with tempfile.TemporaryDirectory() as tmp:
            index = Path(tmp) / "index.json"
            index.write_bytes(data)
            self.assertEqual(run(*args, "--check", index, cwd=root / "code"), data)
        result = json.loads(data)
        self.assertEqual(result["schema"], "lean_math.declaration_index.v1")
        self.assertEqual(result["parse"], {
            "status": "complete", "error_count": 0, "diagnostics": [], "unindexed_commands": []
        })
        source = result["source"]
        content = run("git", "show", f"{BASE}:{FERMAT}", cwd=root)
        self.assertEqual(source["git_blob"], run("git", "rev-parse", f"{BASE}:{FERMAT}", cwd=root).decode().strip())
        self.assertEqual(source["sha256"], hashlib.sha256(content).hexdigest())
        self.assertEqual((source["revision"], source["path"], source["review"]), (BASE, FERMAT, "reviewed"))
        self.assertEqual(source["package_toolchain"]["pin"], "leanprover/lean4:v4.34.1")
        self.assertEqual(source["package_toolchain"]["path"], "fm/lean/Math/lean-toolchain")
        self.assertEqual(source["imports"], [])
        self.assertTrue(source["implicit_init"])
        self.assertEqual(result["compiler"]["version"], "4.33.0")
        self.assertEqual(result["compiler"]["git_commit"], run("lean", "--githash", cwd=root).decode().strip())
        rows = result["declarations"]
        self.assertEqual(Counter(row["kind"].split(".")[-1] for row in rows),
                         {"definition": 16, "theorem": 86, "instance": 1})
        names = {row["name"]: row for row in rows}
        self.assertEqual(len(names), 103)
        previous_end = 0
        for row in rows:
            self.assertLessEqual(previous_end, row["start_byte"])
            span = content[row["start_byte"]:row["end_byte"]].decode()
            self.assertIn(row["name"].removeprefix(PREFIX), span)
            self.assertEqual(content[:row["start_byte"]].count(b"\n") + 1, row["line"])
            previous_end = row["end_byte"]
        supported = {row["name"]: row["translation"]["rust_function"] for row in rows
                     if row["translation"]["status"] == "supported"}
        self.assertEqual(supported, {PREFIX + "fermatNum": "fermat_num", PREFIX + "fermatProd": "fermat_product"})
        self.assertIn("safe Nat → Nat", names[PREFIX + "isPrime"]["translation"]["reason"])
        self.assertEqual(names[PREFIX + "fact"]["translation"]["status"], "unreviewed")
        self.assertEqual(names[PREFIX + "instDecidableIsPrime"]["translation"]["status"], "unsupported")

    def test_both_commands_in_a_scoped_declaration(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            run("git", "init", "-q", cwd=repo)
            run("git", "config", "core.autocrlf", "false", cwd=repo)
            (repo / "lean-toolchain").write_bytes(run("git", "show", f"{BASE}:lean-toolchain"))
            scoped = repo / "Scoped.lean"
            scoped.write_bytes(b"namespace N\ndef first := 7 in\ndef second := first + 1\n"
                               b"example : second = 8 := rfl\nend N\n")
            missing = repo / "Anonymous.lean"
            missing.write_text(
                "local instance : Inhabited Nat := ⟨23⟩ in\n"
                "def fromDefault : Nat := default\nexample : fromDefault = 23 := rfl\n",
                encoding="utf-8",
            )
            section = repo / "Section.lean"
            section.write_text(
                "noncomputable section in\n"
                "def choice := Classical.choice (inferInstance : Nonempty Nat)\n"
                "def ordinary := 2\n",
                encoding="utf-8",
            )
            commit(repo, "index each operand of in")
            for source in [scoped, missing, section]:
                run("lean", source.name, cwd=repo)
            complete = json.loads(run(*scan_args("HEAD", scoped.name), cwd=repo))
            self.assertEqual(complete["parse"]["status"], "complete")
            rows = complete["declarations"]
            self.assertEqual([r["name"] for r in rows], ["N.first", "N.second"])
            content = scoped.read_bytes()
            self.assertEqual([content[r["start_byte"]:r["end_byte"]] for r in rows],
                             [b"def first := 7", b"def second := first + 1"])
            partial = json.loads(run(*scan_args("HEAD", missing.name), cwd=repo))
            self.assertEqual(partial["parse"]["status"], "partial")
            self.assertEqual(partial["parse"]["error_count"], 0)
            self.assertEqual([r["line"] for r in partial["parse"]["unindexed_commands"]], [1])
            self.assertEqual([r["name"] for r in partial["declarations"]], ["fromDefault"])
            nested = json.loads(run(*scan_args("HEAD", section.name), cwd=repo))
            self.assertEqual(nested["parse"]["status"], "complete")
            self.assertEqual([(r["name"], r["section_modifiers"]) for r in nested["declarations"]],
                             [("choice", ["noncomputable"]), ("ordinary", [])])

    def test_single_byte_change_to_reviewed_fermat(self):
        content = run("git", "show", f"{BASE}:{FERMAT}")
        original = b"def fermatNum (n : Nat) : Nat := 2 ^ (2 ^ n) + 1"
        self.assertEqual(content.count(original), 1)
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            run("git", "init", "-q", cwd=repo)
            (repo / "lean-toolchain").write_bytes(run("git", "show", f"{BASE}:lean-toolchain"))
            path = repo / FERMAT
            path.parent.mkdir(parents=True)
            path.write_bytes(content.replace(original, original[:-1] + b"3"))
            commit(repo, "change one numeral in the reviewed formula")
            result = json.loads(run(*scan_args("HEAD", FERMAT), cwd=repo))
            self.assertEqual(result["source"]["review"], "digest_mismatch")
            self.assertEqual(result["parse"]["status"], "complete")
            self.assertEqual(len(result["declarations"]), 103)
            self.assertFalse(any(r["translation"]["status"] == "supported" for r in result["declarations"]))
            refused = subprocess.run([CLI, "generate", "--revision", "HEAD", "--decl", PREFIX + "fermatNum",
                                      "--out", repo / "generated"], cwd=repo, capture_output=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn(b"source digest", refused.stderr)
            self.assertFalse((repo / "generated").exists())
            # Simulate a relocation commit with two registered paths in the tree.
            # Insert the case-only alias directly into Git, independent of filesystem casing.
            run("git", "config", "core.ignorecase", "false", cwd=repo)
            path.write_bytes(content)
            alias = "fm/lean/math/number_theory/FermatPrimes.lean"
            run("git", "add", FERMAT, cwd=repo)
            oid = run("git", "rev-parse", f":{FERMAT}", cwd=repo).decode().strip()
            run("git", "update-index", "--add", "--cacheinfo", f"100644,{oid},{alias}", cwd=repo)
            run("git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                "commit", "-qm", "duplicate a reviewed path", cwd=repo)
            ambiguous = json.loads(run(*scan_args("HEAD", FERMAT), cwd=repo))
            self.assertEqual(ambiguous["source"]["review"], "ambiguous_paths")
            self.assertEqual(len(ambiguous["declarations"]), 103)
            self.assertFalse(any(r["translation"]["status"] == "supported" for r in ambiguous["declarations"]))

    def test_committed_bytes_partial_parses_and_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            run("git", "init", "-q", cwd=repo)
            run("git", "config", "core.autocrlf", "false", cwd=repo)
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.33.0\n")
            source = repo / FERMAT
            source.parent.mkdir(parents=True)
            fixture = ("module\r\nprelude\r\npublic import Init\r\nmeta import Absent.Extension\r\n"
                       "namespace N.Inner\r\nnoncomputable section\r\n"
                       "private def α (x : Nat) : Nat := x\r\nend\r\n"
                       "end Inner\r\nnoncomputable def choice := 3\r\ndef ordinary := 5\r\nend N\r\n")
            source.write_bytes(fixture.encode())
            (repo / "Broken.lean").write_text("! ! !\n")
            (repo / "Recovered.lean").write_text("def early := 1\n???\ndef later := 2\n")
            (repo / "Unindexed.lean").write_text("instance : Inhabited Nat := ⟨0⟩\n", encoding="utf8")
            commit(repo, "fixture")
            args = scan_args("HEAD", FERMAT)
            data = run(*args, cwd=repo)
            result = json.loads(data)
            self.assertEqual(result["parse"]["status"], "complete")
            self.assertEqual(result["source"]["review"], "digest_mismatch")
            self.assertEqual(result["source"]["imports"], ["Init", "Absent.Extension"])
            self.assertFalse(result["source"]["implicit_init"])
            self.assertEqual(result["source"]["package_toolchain"]["path"], "lean-toolchain")
            alpha, choice, ordinary = result["declarations"]
            self.assertEqual(alpha["name"], "N.Inner.α")
            self.assertEqual(alpha["modifiers"], ["private"])
            self.assertEqual(alpha["section_modifiers"], ["noncomputable"])
            self.assertEqual(alpha["translation"]["status"], "unreviewed")
            self.assertEqual(choice["translation"], {"status": "unsupported", "reason": "noncomputable"})
            self.assertEqual(ordinary["name"], "N.ordinary")
            self.assertEqual(source.read_bytes()[alpha["start_byte"]:alpha["end_byte"]].decode(),
                             "private def α (x : Nat) : Nat := x")
            self.assertEqual(ordinary["translation"]["status"], "unreviewed")
            saved = repo / ".git" / "saved.json"
            saved.write_bytes(data)
            source.write_bytes(fixture.replace(":= 5", ":= 6").encode())
            self.assertEqual(run(*args, "--check", saved, cwd=source.parent), data)
            commit(repo, "change just the constant")
            mismatch = subprocess.run([*args, "--check", saved], cwd=repo, capture_output=True)
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn(b"index differs", mismatch.stderr)
            self.assertFalse(mismatch.stdout)
            changed = json.loads(run(*args, cwd=repo))
            for field in ("revision", "git_blob", "sha256"):
                self.assertNotEqual(result["source"][field], changed["source"][field])
            for path, names in [("Broken.lean", []), ("Recovered.lean", ["early", "later"]),
                                ("Unindexed.lean", [])]:
                with self.subTest(path=path):
                    report = json.loads(run(*scan_args("HEAD", path), cwd=repo))
                    self.assertEqual(report["parse"]["status"], "partial")
                    self.assertEqual([r["name"] for r in report["declarations"]], names)
                    key = "unindexed_commands" if path == "Unindexed.lean" else "diagnostics"
                    self.assertTrue(report["parse"][key])


if __name__ == "__main__":
    CLI = str(Path(sys.argv.pop(1)).resolve(strict=True))
    unittest.main()

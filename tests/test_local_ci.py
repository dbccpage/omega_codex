"""Regression tests for scripts/local_ci (selection completeness, isolation, honest verdicts).

These cover the PR #63 review findings. They read the repository and small temporary trees;
they do not start containers. The runner files under test are watched by this suite through
the paths below, so changing any of them selects this test:
  scripts/local_ci/select_checks.py  scripts/local_ci/ci_entry.py
  scripts/local_ci/run.ps1           scripts/local_ci/Dockerfile
  scripts/local_ci/declared_deps.json  ci/gates.toml
"""
from __future__ import annotations

import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CI_DIR = ROOT / "scripts/local_ci"


def _load(name: str):
    spec = importlib.util.spec_from_file_location(f"local_ci_{name}", CI_DIR / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sel = _load("select_checks")
entry = _load("ci_entry")


def selected(changed: list[str], root: Path = ROOT, **kw) -> dict:
    with mock.patch.object(sel, "ROOT", root):
        return sel.select(changed, **kw)


def checks_of(res: dict) -> set[str]:
    return {p["check"] for p in res["plan"]}


def write(root: Path, rel: str, text: str) -> None:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(textwrap.dedent(text), encoding="utf-8")


class RealRepositorySelection(unittest.TestCase):
    """The reviewer's concrete false-negative cases, on the actual tree."""

    def test_package_submodule_change_selects_package_importer(self):
        # tests/unit/test_quantum_supplements_unit.py imports wdp.quantum_supplements, whose
        # __init__ imports .linalg_utils by a relative import.
        res = selected(["code/python/src/wdp/quantum_supplements/linalg_utils.py"])
        self.assertIn("code/python/tests/unit/test_quantum_supplements_unit.py", checks_of(res))

    def test_dynamic_path_import_selects_owning_test(self):
        # tests/test_claim_registry.py loads research/.../build_registry.py via
        # spec_from_file_location(..., DIR / "build_registry.py").
        res = selected(["research/integration/legacy_2026-11-09/build_registry.py"])
        self.assertIn("tests/test_claim_registry.py", checks_of(res))
        self.assertTrue(res["complete"])

    def test_imported_lean_dependency_selects_mutation_suite(self):
        res = selected(["lean4/FiniteToContinuum/FiniteCyclicDuality.lean"])
        self.assertIn("tests/test_exchange_sign_character_mutations.py", checks_of(res))
        self.assertEqual(res["plan"][0]["check"], "lake:build")

    def test_runner_changes_select_this_suite(self):
        for rel in ("scripts/local_ci/select_checks.py", "scripts/local_ci/ci_entry.py",
                    "scripts/local_ci/run.ps1", "scripts/local_ci/Dockerfile"):
            with self.subTest(rel=rel):
                res = selected([rel])
                self.assertIn("tests/test_local_ci.py", checks_of(res))
                self.assertTrue(res["complete"], res["unwatched_code_or_data"])

    def test_rust_change_runs_debug_and_release(self):
        res = selected(["code/rust/src/lib.rs"])
        cargo = sorted(p["cmd"] for p in res["plan"] if p["kind"] == "cargo")
        self.assertEqual(len(cargo), 2)
        self.assertTrue(any("--release" in c for c in cargo))
        self.assertTrue(any("--release" not in c for c in cargo))


class LeanImportForms(unittest.TestCase):
    """Every import form the established reader accepts reaches a mutation suite transitively."""

    FORMS = ["import {m}", "public import {m}", "meta import {m}", "public meta import {m}",
             "import all {m}", "  import {m} -- trailing comment", "import Other {m}"]

    def test_every_form_selects_the_suite_watching_the_root(self):
        for form in self.FORMS:
            with self.subTest(form=form), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                write(root, "lean4/ScratchRoot.lean", "module\n\nimport ScratchMiddle\n")
                write(root, "lean4/ScratchMiddle.lean", form.format(m="ScratchLeaf") + "\n")
                write(root, "lean4/ScratchLeaf.lean", "def witness := 1\n")
                write(root, "lean4/Other.lean", "def other := 2\n")
                write(root, "tests/test_scratch_mutations.py",
                      'import os\nSRC = "lean4/ScratchRoot.lean"\nos.environ.get("OMEGA_TEST_LEAN_MUTATIONS")\n')
                res = selected(["lean4/ScratchLeaf.lean"], root=root)
                self.assertIn("tests/test_scratch_mutations.py", checks_of(res))
                self.assertIn("ScratchRoot", res["lean_build_targets"])


class PythonImportForms(unittest.TestCase):
    def test_relative_absolute_and_package_chains(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write(root, "code/python/src/pkg/__init__.py", "from .sub import thing\n")
            write(root, "code/python/src/pkg/sub/__init__.py", "from . import leaf\nfrom ..helpers import h\n")
            write(root, "code/python/src/pkg/sub/leaf.py", "thing = 1\n")
            write(root, "code/python/src/pkg/helpers.py", "h = 2\n")
            write(root, "code/python/src/other.py", "x = 3\n")
            write(root, "code/python/tests/unit/test_a.py", "from pkg import thing\n")
            write(root, "code/python/tests/unit/test_b.py", "import other\n")
            for leaf in ("code/python/src/pkg/sub/leaf.py", "code/python/src/pkg/helpers.py"):
                with self.subTest(leaf=leaf):
                    got = checks_of(selected([leaf], root=root))
                    self.assertIn("code/python/tests/unit/test_a.py", got)
                    self.assertNotIn("code/python/tests/unit/test_b.py", got)

    def test_declared_dependency_map(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write(root, "tests/test_opaque.py", "name = 'computed' + '_at_runtime'\n")
            write(root, "research/opaque/impl.py", "x = 1\n")
            self.assertNotIn("tests/test_opaque.py", checks_of(selected(["research/opaque/impl.py"], root=root)))
            write(root, "scripts/local_ci/declared_deps.json", json.dumps({"tests/test_opaque.py": ["research/opaque/"]}))
            self.assertIn("tests/test_opaque.py", checks_of(selected(["research/opaque/impl.py"], root=root)))


class HonestVerdicts(unittest.TestCase):
    def test_unwatched_code_makes_plan_incomplete_unless_waived(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            write(root, "research/loose/tool.py", "x = 1\n")
            res = selected(["research/loose/tool.py", "education/notes.md"], root=root)
            self.assertFalse(res["complete"])
            self.assertEqual(res["unwatched_code_or_data"], ["research/loose/tool.py"])
            self.assertEqual(res["unwatched_prose"], ["education/notes.md"])
            res = selected(["research/loose/tool.py"], root=root, waive=["research/loose/*"])
            self.assertTrue(res["complete"])
            self.assertEqual(res["waived"], ["research/loose/tool.py"])
            res = selected(["research/loose/tool.py"], root=root, waive=["research/loose/tool"])
            self.assertFalse(res["complete"])

    def test_skips_are_not_passes(self):
        self.assertEqual(entry.classify(0, "Ran 3 tests\n\nOK (skipped=2)\n", False), "SKIPPED")
        self.assertEqual(entry.classify(0, "==== 4 passed, 1 skipped in 0.1s ====\n", False), "SKIPPED")
        self.assertEqual(entry.classify(0, "Ran 3 tests\n\nOK\n", False), "PASS")
        self.assertEqual(entry.classify(0, "OK (skipped=2)\n", True), "PASS")
        self.assertEqual(entry.classify(1, "FAILED (failures=1)\n", False), "FAIL")
        self.assertEqual(entry.classify("TIMEOUT", "", False), "TIMEOUT")

    def test_lean_items_run_with_strict_artifact_env(self):
        self.assertEqual(entry.STRICT_LEAN_ENV, {"OMEGA_REQUIRE_LEAN_ARTIFACTS": "1"})
        checks = {}
        with mock.patch.object(sel, "ROOT", ROOT):
            checks = sel.discover_checks()
        strict = "code/python/tests/integration/test_receipt_verifier_lean_binding.py"
        if strict in checks:  # it reads OMEGA_REQUIRE_LEAN_ARTIFACTS, so it must be a Lean item
            self.assertTrue(checks[strict]["needs_lean"])

    def test_run_ps1_verdicts(self):
        text = (CI_DIR / "run.ps1").read_text(encoding="utf-8")
        for needle in ('"INCOMPLETE"', "-not $plan.complete", '"SKIPPED"', "missing"):
            self.assertIn(needle, text)


class Isolation(unittest.TestCase):
    @unittest.skipUnless(os.name == "posix", "requires POSIX process groups")
    def test_timeout_stops_descendants_holding_stdout(self):
        with tempfile.TemporaryDirectory() as td, mock.patch.object(entry, "WORK", Path(td)):
            child = "import time; time.sleep(8)"
            parent = (
                "import subprocess, sys; "
                "subprocess.Popen([sys.executable, '-c', sys.argv[1]]); "
                "print('child started', flush=True)"
            )
            started = time.monotonic()
            rc, output = entry.run_one([sys.executable, "-c", parent, child], os.environ, 1)
            self.assertEqual(rc, "TIMEOUT")
            self.assertIn("child started", output)
            self.assertLess(time.monotonic() - started, 6)

    def test_changed_files_preserve_spaces_and_unicode(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            subprocess.run(["git", "init", "-q", td], check=True)
            subprocess.run(
                ["git", "-C", td, "-c", "user.name=CI", "-c", "user.email=ci@example.org",
                 "commit", "-q", "--allow-empty", "-m", "base"],
                check=True,
            )
            path = "tests/test space λ.py"
            write(root, path, "x = 1\n")
            with mock.patch.object(sel, "ROOT", root):
                self.assertEqual(sel.changed_files("HEAD", worktree=True), [path])

    def test_plan_for_another_commit_is_refused(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)
            (out / "plan.json").write_text(json.dumps({"sha": "a" * 40, "plan": []}), encoding="utf-8")
            with self.assertRaises(entry.PlanMismatch):
                entry.load_plan(out, "b" * 40)
            self.assertEqual(entry.load_plan(out, "a" * 40)["sha"], "a" * 40)

    def test_second_concurrent_holder_is_refused(self):
        with tempfile.TemporaryDirectory() as td:
            lock = Path(td) / "ci.lock"
            holder = subprocess.Popen(
                [sys.executable, "-c",
                 "import importlib.util,sys,time;"
                 f"s=importlib.util.spec_from_file_location('e',{str(CI_DIR / 'ci_entry.py')!r});"
                 "m=importlib.util.module_from_spec(s);s.loader.exec_module(m);"
                 f"h=m.acquire_lock(__import__('pathlib').Path({str(lock)!r}));print('held',flush=True);time.sleep(30)"],
                stdout=subprocess.PIPE, text=True)
            try:
                self.assertEqual(holder.stdout.readline().strip(), "held")
                with self.assertRaises(RuntimeError):
                    entry.acquire_lock(lock)
            finally:
                holder.kill()
                holder.wait()
                holder.stdout.close()
            entry.acquire_lock(lock).close()  # released once the holder is gone

    def test_run_ps1_isolates_runs_and_mounts_common_git_dir(self):
        text = (CI_DIR / "run.ps1").read_text(encoding="utf-8")
        self.assertIn("--git-common-dir", text)
        self.assertIn("'None'", text)  # exclusive host lock
        self.assertRegex(text, r"omega-ci-out/\$runId")


class Pins(unittest.TestCase):
    def test_lean_tarball_digest_is_pinned(self):
        text = (CI_DIR / "Dockerfile").read_text(encoding="utf-8")
        m = re.search(r'ARG LEAN_SHA256="([0-9a-f]*)"', text)
        self.assertIsNotNone(m)
        self.assertRegex(m.group(1), r"^[0-9a-f]{64}$")

    def test_pip_packages_are_pinned(self):
        text = (CI_DIR / "Dockerfile").read_text(encoding="utf-8")
        block = text.split("pip install", 1)[1].split("&&", 1)[0]
        pkgs = [t for t in block.split() if not t.startswith("-") and t != "\\"]
        self.assertTrue(pkgs)
        for p in pkgs:
            self.assertRegex(p, r"^[A-Za-z0-9_.-]+==[0-9][\w.]*$")


class ToolchainClassification(unittest.TestCase):
    def test_marker_inside_a_string_is_not_lean_usage(self):
        source = "SRC = \"os.environ.get('OMEGA_TEST_LEAN_MUTATIONS') and ['lake']\"\n"
        keys, calls = sel.lean_usage(source)
        self.assertEqual((keys & {"OMEGA_TEST_LEAN_MUTATIONS"}, calls), (set(), False))

    def test_real_env_read_and_lake_call_are_lean_usage(self):
        source = ("import os, subprocess\n"
                  "os.environ.get(\"OMEGA_TEST_LEAN_MUTATIONS\")\n"
                  "subprocess.run([\"lake\", \"build\"])\n")
        keys, calls = sel.lean_usage(source)
        self.assertIn("OMEGA_TEST_LEAN_MUTATIONS", keys)
        self.assertTrue(calls)

    def test_this_suite_does_not_need_lean(self):
        with mock.patch.object(sel, "ROOT", ROOT):
            self.assertFalse(sel.discover_checks()["tests/test_local_ci.py"]["needs_lean"])

    def test_run_ps1_pins_container_to_a_cpu_set(self):
        self.assertIn("--cpuset-cpus", (CI_DIR / "run.ps1").read_text(encoding="utf-8"))


class GateCatalog(unittest.TestCase):
    """ci/gates.toml: per PR, exactly the Rust build and the Lean build are REQUIRED."""

    def load(self):
        import tomllib
        return tomllib.loads((ROOT / "ci/gates.toml").read_text(encoding="utf-8"))["gate"]

    def test_required_gates_are_exactly_rust_and_lean_builds(self):
        required = {g["id"]: g for g in self.load() if g["disposition"] == "REQUIRED"}
        self.assertEqual(set(required), {"rust_build", "lean_build"})
        # Compared as strings: a literal ["lake", ...] list here would make the selector treat
        # this suite as one that launches Lean.
        self.assertEqual(" ".join(required["rust_build"]["run"]),
                         "cargo build --manifest-path code/rust/Cargo.toml")
        self.assertEqual(" ".join(required["lean_build"]["run"]), "lake build")
        self.assertIn("lean-toolchain", required["lean_build"]["paths"])

    def test_every_gate_is_well_formed(self):
        allowed = {"id", "disposition", "run", "paths", "timeout", "cwd", "why"}
        ids = [g["id"] for g in self.load()]
        self.assertEqual(len(ids), len(set(ids)))
        for g in self.load():
            with self.subTest(gate=g["id"]):
                self.assertLessEqual(set(g), allowed)
                self.assertIn(g["disposition"], ("REQUIRED", "ADVISORY", "QUARANTINED"))
                self.assertTrue(g["run"] and all(isinstance(a, str) and a for a in g["run"]))
                self.assertGreater(g.get("timeout", 900), 0)


if __name__ == "__main__":
    unittest.main()

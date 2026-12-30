"""Executable Clean Architecture, DDD, and ROP fitness functions for Aleph IR.

AuthorityEffect: None.

Verifies:
1. Inward dependency law (`domain` imports zero outer layers or infra libs).
2. Use-case purity (`use_cases` imports only `domain`, never `infrastructure` or CLI/DB).
3. Zero top-level re-export shims under `aleph_ir/` (`RULE_CLEAN_ARCH_NO_SHIMS_001`).
4. ROP monad combinator laws (`Ok`, `Err`, `Refusal`, `sequence`) and ROP wrappers.
5. Exact-type Value Object equality (`RULE_VO_EXACT_TYPE_EQUALITY_001`).
6. Dependency Inversion: `omega_compress.compress_under_demand` accepts an in-memory port.
"""
from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT / "aleph_ir"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from aleph_ir.domain import obstruction, refine  # noqa: E402
from aleph_ir.domain.component_boundary import Component  # noqa: E402
from aleph_ir.domain.rop import (  # noqa: E402
    DomainError,
    Err,
    Ok,
    Refusal,
    RefusalRecord,
    sequence,
)
from aleph_ir.domain.value_objects import (  # noqa: E402
    DemandContract,
    FailureClass,
    ModuleIdentity,
    NodeKey,
    ReconstructionLevel,
    Sha256Digest,
    ToolchainVersion,
)
from aleph_ir.infrastructure import engine_client  # noqa: E402
from aleph_ir.use_cases import llr, omega_compress  # noqa: E402


class _FakeDemandChecker:
    def __init__(self) -> None:
        self.calls = 0

    def check_demand(self, carrier, report, demands, transitions=None):
        self.calls += 1
        return {"outcome": "accepted", "source": "in-memory-fake"}


class TestCleanArchitectureFitness(unittest.TestCase):
    FORBIDDEN_DOMAIN_IMPORTS = {
        "sqlite3",
        "subprocess",
        "os",
        "shutil",
        "tempfile",
        "argparse",
        "httpx",
        "psycopg",
        "psycopg2",
    }
    FORBIDDEN_OUTER_SEGMENTS = {
        "use_cases",
        "infrastructure",
        "entrypoints",
        "controllers",
        "frontend",
    }

    def test_zero_top_level_shims(self) -> None:
        top_py = sorted(p.name for p in PKG.glob("*.py"))
        self.assertEqual(top_py, ["__init__.py"])
        init_tree = ast.parse((PKG / "__init__.py").read_text(encoding="utf-8"))
        imports = [
            n for n in ast.walk(init_tree) if isinstance(n, (ast.Import, ast.ImportFrom))
        ]
        self.assertEqual(imports, [])

    def test_domain_layer_is_pure_inward_sink(self) -> None:
        violations: list[str] = []
        for path in sorted((PKG / "domain").glob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        parts = alias.name.split(".")
                        if parts[0] in self.FORBIDDEN_DOMAIN_IMPORTS or any(
                            s in self.FORBIDDEN_OUTER_SEGMENTS for s in parts
                        ):
                            violations.append(f"{path.name}:{node.lineno} import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    parts = mod.split(".")
                    if (node.level == 0 and parts[0] in self.FORBIDDEN_DOMAIN_IMPORTS) or any(
                        s in self.FORBIDDEN_OUTER_SEGMENTS for s in parts
                    ):
                        violations.append(f"{path.name}:{node.lineno} from {mod}")
        self.assertEqual(violations, [])

    def test_use_cases_depend_only_on_domain(self) -> None:
        forbidden = {"sqlite3", "subprocess", "argparse", "httpx"}
        outer = {"infrastructure", "entrypoints", "controllers", "frontend"}
        violations: list[str] = []
        for path in sorted((PKG / "use_cases").glob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        parts = alias.name.split(".")
                        if parts[0] in forbidden or any(s in outer for s in parts):
                            violations.append(f"{path.name}:{node.lineno} import {alias.name}")
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    parts = mod.split(".")
                    if (node.level == 0 and parts[0] in forbidden) or any(
                        s in outer for s in parts
                    ):
                        violations.append(f"{path.name}:{node.lineno} from {mod}")
        self.assertEqual(violations, [])


PURE_LAYERS = ("domain", "use_cases", "distinctions")
# Modules a pure layer may not import at all (I/O, process, clock, env).
PURE_FORBIDDEN_MODULES = {
    "os", "sys", "io", "time", "datetime", "subprocess", "sqlite3", "shutil",
    "tempfile", "glob", "resource", "socket", "argparse", "httpx", "psycopg",
    "psycopg2", "threading", "multiprocessing", "signal", "logging",
    "importlib", "urllib", "requests", "http", "ctypes", "platform", "mmap",
    "fcntl", "msvcrt", "select", "asyncio", "concurrent", "getpass", "pty",
}
# pathlib may be imported only for pure path arithmetic.
PATHLIB_PURE = {"PurePath", "PurePosixPath", "PureWindowsPath"}
# File-system calls of pathlib.Path (and os.path-like names).
FS_METHODS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open", "mkdir",
    "exists", "is_file", "is_dir", "iterdir", "glob", "rglob", "unlink",
    "touch", "rmdir", "stat", "lstat", "resolve", "readlink", "chmod",
    "rename", "samefile", "expanduser", "home", "cwd",
}
IO_BUILTINS = {"open", "print", "input", "exit", "quit", "__import__", "breakpoint"}


def _pure_layer_files():
    for layer in PURE_LAYERS:
        for path in sorted((PKG / layer).glob("*.py")):
            yield layer, path


def _io_violations(path: Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    out: list[str] = []
    where = f"{path.parent.name}/{path.name}"
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in PURE_FORBIDDEN_MODULES or root == "pathlib":
                    out.append(f"{where}:{node.lineno} import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.level == 0:
            root = (node.module or "").split(".")[0]
            if root in PURE_FORBIDDEN_MODULES:
                out.append(f"{where}:{node.lineno} from {node.module}")
            elif root == "pathlib":
                impure = [a.name for a in node.names if a.name not in PATHLIB_PURE]
                if impure:
                    out.append(f"{where}:{node.lineno} from pathlib import {impure}")
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in IO_BUILTINS:
                out.append(f"{where}:{node.lineno} {func.id}()")
            elif isinstance(func, ast.Attribute) and func.attr in FS_METHODS:
                out.append(f"{where}:{node.lineno} .{func.attr}()")
        elif isinstance(node, ast.Assert):
            out.append(f"{where}:{node.lineno} bare assert (vanishes under -O)")
        elif isinstance(node, ast.If) and _is_main_guard(node):
            out.append(f"{where}:{node.lineno} __main__ entry point")
    return out


def _is_main_guard(node: ast.If) -> bool:
    test = node.test
    return (isinstance(test, ast.Compare) and isinstance(test.left, ast.Name)
            and test.left.id == "__name__")


class TestPureLayerIoFitness(unittest.TestCase):
    """ALEPHIR_REFACTOR_006: domain, use_cases and distinctions open no file,
    read no clock, environment or stream, and keep no CLI entry point."""

    def test_pure_layers_do_no_io_clock_or_cli(self) -> None:
        violations = [v for _, path in _pure_layer_files() for v in _io_violations(path)]
        self.assertEqual(violations, [])

    def test_fitness_scan_detects_each_leak(self) -> None:
        # The scanner must fail on each leak class, or the test above is vacuous.
        leaks = {
            "pathlib": "from pathlib import Path\n",
            "open": "def f(p):\n    return open(p).read()\n",
            "read_text": "def f(p):\n    return p.read_text()\n",
            "clock": "import time\nT = time.perf_counter()\n",
            "print": "def f():\n    print('x')\n",
            "assert": "def f(x):\n    assert x\n",
            "main": "if __name__ == '__main__':\n    pass\n",
            "sys": "import sys\n",
            "dynamic": "def f(n):\n    return __import__(n)\n",
            "importlib": "import importlib\n",
            "url": "from urllib.request import urlopen\n",
        }
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in leaks.items():
                path = Path(tmp) / f"{name}.py"
                path.write_text(text, encoding="utf-8")
                self.assertNotEqual(_io_violations(path), [], name)
            clean = Path(tmp) / "clean.py"
            clean.write_text("from pathlib import PurePath\nX = PurePath('a') / 'b'\n",
                             encoding="utf-8")
            self.assertEqual(_io_violations(clean), [])

    def test_distinctions_imports_no_outer_layer(self) -> None:
        outer = {"use_cases", "infrastructure", "entrypoints"}
        bad = []
        for path in sorted((PKG / "distinctions").glob("*.py")):
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                if isinstance(node, ast.ImportFrom) and set((node.module or "").split(".")) & outer:
                    bad.append(f"{path.name}:{node.lineno} from {node.module}")
        self.assertEqual(bad, [])

    def test_checker_independent_of_solver(self) -> None:
        tree = ast.parse((PKG / "distinctions" / "quotient_checker.py").read_text(encoding="utf-8"))
        mods = {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)}
        self.assertFalse({m for m in mods if m and "quotient" in m.split(".")[-1]
                          and m.split(".")[-1] != "quotient_checker"})

    def test_every_dunder_all_names_a_defined_symbol(self) -> None:
        stale = []
        for path in sorted(PKG.rglob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            exported = None
            defined = set()
            for node in tree.body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    defined.add(node.name)
                elif isinstance(node, (ast.Assign, ast.AnnAssign)):
                    targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                    for target in targets:
                        if isinstance(target, ast.Name):
                            defined.add(target.id)
                            if target.id == "__all__":
                                exported = ast.literal_eval(node.value)
                elif isinstance(node, (ast.Import, ast.ImportFrom)):
                    defined.update((a.asname or a.name).split(".")[0] for a in node.names)
            if exported is not None:
                stale += [f"{path.relative_to(PKG)}:{n}" for n in exported if n not in defined]
        self.assertEqual(stale, [])

    def test_registered_bounded_context(self) -> None:
        repo = ROOT.parents[1]
        for host in (".agents", ".claude"):
            roster = (repo / host / "skills" / "governance-clean-arch"
                      / "bounded_contexts.yaml").read_text(encoding="utf-8")
            self.assertIn("canonical_root: omega_engine/alephir", roster, host)


class TestROPAndDDDContracts(unittest.TestCase):
    def test_rop_monad_combinators_and_sequence(self) -> None:
        ok = Ok(3)
        self.assertTrue(ok.is_ok and not ok.is_err and not ok.is_refusal)
        self.assertEqual(ok.map(lambda x: x + 1), Ok(4))
        self.assertEqual(ok.bind(lambda x: Ok(x * 2)), Ok(6))
        self.assertEqual(ok.map_err(lambda e: e), Ok(3))
        self.assertEqual(ok.or_else(lambda _: Ok(99)), Ok(3))

        err = Err(DomainError("bad", "detail", "F04"))
        self.assertTrue(err.is_err and not err.is_ok and not err.is_refusal)
        self.assertEqual(err.map(lambda x: x + 1), err)
        self.assertEqual(err.bind(lambda x: Ok(x)), err)
        self.assertEqual(err.map_err(lambda e: DomainError(e.code.upper(), e.detail)), Err(DomainError("BAD", "detail")))
        self.assertEqual(err.or_else(lambda _: Ok(42)), Ok(42))

        ref = Refusal(RefusalRecord("blocked", "policy"))
        self.assertTrue(ref.is_refusal and not ref.is_ok and not ref.is_err)
        self.assertEqual(ref.map(lambda x: x), ref)
        self.assertEqual(ref.bind(lambda x: Ok(x)), ref)
        self.assertEqual(ref.or_else(lambda _: Ok(1)), ref)

        self.assertEqual(sequence([Ok(1), Ok(2)]), Ok([1, 2]))
        self.assertEqual(sequence([Ok(1), err, Ok(2)]), err)

    def test_exact_type_value_object_equality(self) -> None:
        class SubModuleIdentity(ModuleIdentity):
            pass

        mid = ModuleIdentity("Aleph.Mark")
        self.assertNotEqual(mid, "Aleph.Mark")
        self.assertNotEqual(mid, SubModuleIdentity("Aleph.Mark"))
        self.assertEqual(mid, ModuleIdentity("Aleph.Mark"))

        digest = Sha256Digest("a" * 64)
        self.assertNotEqual(digest, "a" * 64)
        with self.assertRaises(ValueError):
            Sha256Digest("A" * 64)

        self.assertNotEqual(NodeKey("k1"), "k1")
        self.assertNotEqual(ToolchainVersion("4.35.0"), "4.35.0")
        self.assertNotEqual(DemandContract("d", ("t1",)), ("d", ("t1",)))
        self.assertNotEqual(Component.plain("A"), Component.quoted_text("A"))
        self.assertEqual(ReconstructionLevel.R0_INDEXED.value, "R0")
        self.assertEqual(FailureClass.F10_CANDIDATE_MISSING_PRIMITIVE.value, "F10")
        self.assertTrue(llr.OccurrenceSelection.create(2, (0, 1)).is_ok)
        self.assertTrue(llr.OccurrenceSelection.create(2, (0, 2)).is_err)
        self.assertTrue(llr.OccurrenceSelection.create(True, ()).is_err)

    def test_domain_and_infra_rop_wrappers(self) -> None:
        obs_ok = obstruction.find_obstructions_result(
            [0, 1], {0: "A", 1: "A"}, protected={"d": {0: 0, 1: 1}}
        )
        self.assertTrue(obs_ok.is_ok)
        self.assertTrue(obs_ok.value.obstructed)

        ref_ok = refine.refine_partition_result(
            [0, 1], readouts={"r": {0: "A", 1: "A"}}, transitions={}
        )
        self.assertTrue(ref_ok.is_ok)

        fake = _FakeDemandChecker()
        comp_ok = omega_compress.compress_under_demand_result(
            [0, 1], {0: "A", 1: "A"}, {"p": {0: 0, 1: 0}}, demand_checker=fake
        )
        self.assertTrue(comp_ok.is_ok)
        self.assertEqual(comp_ok.value.outcome, "ACCEPTED")
        self.assertEqual(fake.calls, 1)
        self.assertEqual(comp_ok.value.native_lean_cross_check, {"outcome": "accepted", "source": "in-memory-fake"})

        missing = engine_client.run_checked(["component-witness"], binary=ROOT / "does-not-exist.exe")
        self.assertTrue(missing.is_err)


if __name__ == "__main__":
    unittest.main()

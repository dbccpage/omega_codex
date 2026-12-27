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

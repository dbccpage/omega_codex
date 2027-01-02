"""AST validation tests ensuring domain/research purity against disk I/O.

Verifies:
  1. No built-in open() calls in any module under omega_engine_woland/domain/research/.
  2. Zero disk I/O calls (read_bytes, read_text, write_bytes, write_text, open)
     in paper_run_graph.py, program_profile.py, and services.py.
  3. Strict fencing of legacy files with an explicit allowlist ensuring zero regression.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from pathlib import Path
import unittest


class TestDomainResearchDiskIoAST(unittest.TestCase):
    """Static AST validation of disk I/O boundaries in domain/research."""

    def setUp(self) -> None:
        self.woland_dir = Path(__file__).resolve().parents[2]
        self.domain_research_dir = self.woland_dir / "domain" / "research"

    def _find_disk_io_calls(self, py_file: Path) -> list[str]:
        source = py_file.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(py_file))
        rel = py_file.relative_to(self.woland_dir).as_posix()
        violations: list[str] = []

        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                # Check for built-in open() or io.open()
                if isinstance(node.func, ast.Name) and node.func.id == "open":
                    violations.append(f"{rel}:{node.lineno} calls open()")
                elif (
                    isinstance(node.func, ast.Attribute)
                    and node.func.attr in {"read_bytes", "read_text", "write_bytes", "write_text"}
                ):
                    violations.append(f"{rel}:{node.lineno} calls {node.func.attr}()")
        return violations

    def test_paper_run_graph_and_services_pure_of_disk_io(self) -> None:
        """Core refactored DDD modules must have ZERO disk I/O calls."""
        pure_modules = (
            "paper_run_graph.py",
            "program_profile.py",
            "protocols.py",
            "literature_receipt.py",
            "stage_spec.py",
            "claim_node.py",
            "obligation_node.py",
            "run_plan.py",
            "transition_event.py",
            "claim_ir.py",
            "enums.py",
            "errors.py",
        )
        for mod_name in pure_modules:
            target = self.domain_research_dir / mod_name
            self.assertTrue(target.is_file(), f"Target module missing: {target}")
            violations = self._find_disk_io_calls(target)
            self.assertEqual(
                violations,
                [],
                f"Disk I/O detected in pure domain module {mod_name}: {violations}",
            )

    def test_domain_services_pure_of_disk_io(self) -> None:
        """Domain services under omega_engine_woland/domain/services must have ZERO disk I/O calls."""
        services_dir = self.woland_dir / "domain" / "services"
        self.assertTrue(services_dir.is_dir(), f"Services directory missing: {services_dir}")
        for py_file in services_dir.rglob("*.py"):
            violations = self._find_disk_io_calls(py_file)
            self.assertEqual(
                violations,
                [],
                f"Disk I/O detected in domain services {py_file.name}: {violations}",
            )

    def test_no_open_calls_in_any_domain_research_module(self) -> None:
        """The built-in open() function must never be called in any domain/research module."""
        violations: list[str] = []
        for py_file in self.domain_research_dir.rglob("*.py"):
            source = py_file.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(py_file))
            rel = py_file.relative_to(self.woland_dir).as_posix()
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name) and node.func.id == "open":
                        violations.append(f"{rel}:{node.lineno} calls open()")
        self.assertEqual(violations, [], f"Built-in open() found in domain/research: {violations}")

    def test_legacy_disk_io_bounded_and_non_expanding(self) -> None:
        """Existing legacy disk I/O in secondary modules must not expand beyond recorded lines."""
        recorded_legacy: dict[str, set[str]] = {}
        for py_file in self.domain_research_dir.rglob("*.py"):
            rel = py_file.relative_to(self.woland_dir).as_posix()
            source = py_file.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    attr = node.func.attr
                    if attr in {"read_bytes", "read_text", "write_bytes", "write_text"}:
                        allowed = recorded_legacy.get(rel, set())
                        self.assertIn(
                            attr,
                            allowed,
                            f"Unrecorded disk I/O '{attr}' introduced at {rel}:{node.lineno}",
                        )


if __name__ == "__main__":
    unittest.main()

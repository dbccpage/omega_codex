"""Moved CLIs keep their arguments, outputs and exit codes (ALEPHIR_REFACTOR_006).

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

SYSTEM = {
    "schema_version": 1, "kind": "finite_system",
    "states": ["a", "b", "c"],
    "readouts": {"r": {"values": {"a": 0, "b": 0, "c": 1},
                       "equality": "exact_json_scalar"}},
    "operations": [{"name": "f", "applicability": "total",
                    "transitions": {"a": "c", "b": "b", "c": "c"},
                    "refusal_semantics": "none_total"}],
}


def _run(module: str, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-m", module, *args], cwd=ROOT,
                          capture_output=True, text=True, check=False,
                          timeout=120)


class MovedEntrypoints(unittest.TestCase):
    def test_solve_then_independent_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, rec = Path(tmp) / "in.json", Path(tmp) / "receipt.json"
            src.write_text(json.dumps(SYSTEM), encoding="utf-8")
            solved = _run("aleph_ir.entrypoints.distinctions_solve",
                          str(src), str(rec), "--budget", "100000")
            self.assertEqual(solved.returncode, 0, solved.stderr)
            self.assertEqual(json.loads(solved.stdout)["status"], "SUCCESS")
            checked = _run("aleph_ir.entrypoints.distinctions_check",
                           str(src), str(rec))
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            # A tampered receipt must be refused by the checker.
            receipt = json.loads(rec.read_text(encoding="utf-8"))
            receipt["input_digest"] = "0" * 64
            rec.write_text(json.dumps(receipt), encoding="utf-8")
            tampered = _run("aleph_ir.entrypoints.distinctions_check",
                            str(src), str(rec))
            self.assertNotEqual(tampered.returncode, 0)

    def test_solve_usage_and_invalid_input_codes(self):
        self.assertEqual(_run("aleph_ir.entrypoints.distinctions_solve").returncode, 1)
        with tempfile.TemporaryDirectory() as tmp:
            src, rec = Path(tmp) / "in.json", Path(tmp) / "receipt.json"
            src.write_text(json.dumps({**SYSTEM, "kind": "sample"}), encoding="utf-8")
            bad = _run("aleph_ir.entrypoints.distinctions_solve",
                       str(src), str(rec), "--budget", "10")
            self.assertEqual(bad.returncode, 2)
            self.assertEqual(json.loads(bad.stderr)["status"], "INVALID_INPUT")

    def test_domain_reference_checks_run(self):
        for name in ("llr", "cochain"):
            with self.subTest(name=name):
                out = _run("aleph_ir.entrypoints.domain_reference_checks", name)
                self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
                self.assertTrue(out.stdout.strip())

    def test_pure_modules_no_longer_run_a_cli(self):
        for module in ("aleph_ir.distinctions.quotient",
                       "aleph_ir.distinctions.quotient_checker",
                       "aleph_ir.domain.llr_oracle",
                       "aleph_ir.domain.cochain_obstruction"):
            with self.subTest(module=module):
                out = _run(module)
                self.assertEqual(out.returncode, 0)
                self.assertEqual(out.stdout, "")


if __name__ == "__main__":
    unittest.main()

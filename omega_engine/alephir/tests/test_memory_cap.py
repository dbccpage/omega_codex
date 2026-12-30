"""Memory cap for the Python AlephIR commands (aleph_ir.infrastructure.memory_cap).

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import textwrap
import unittest
from pathlib import Path

from aleph_ir.infrastructure import memory_cap as mc

ROOT = Path(__file__).resolve().parents[1]


class ParseTests(unittest.TestCase):
    def test_units_are_exact_binary(self) -> None:
        self.assertEqual(mc.parse_size("2G"), 2 << 30)
        self.assertEqual(mc.parse_size("2gib"), 2 << 30)
        self.assertEqual(mc.parse_size("512MB"), 512 << 20)
        self.assertEqual(mc.parse_size("1.5G"), 3 << 29)
        self.assertEqual(mc.parse_size("1T"), 1 << 40)
        self.assertIsNone(mc.parse_size("unlimited"))

    def test_bad_values_are_refused(self) -> None:
        for v in ("2048", "1M", "2X", "G", "1.2.3G", "-1G"):
            with self.assertRaises(mc.CapError, msg=v):
                mc.parse_size(v)

    def test_resolve_strips_flag_and_ranks_sources(self) -> None:
        argv = ["--db", "x", "--max-memory", "4G", "--out", "y"]
        self.assertEqual(mc.resolve(argv, "1G"), (4 << 30, "flag"))
        self.assertEqual(argv, ["--db", "x", "--out", "y"])
        argv = ["--max-memory=unlimited"]
        self.assertEqual(mc.resolve(argv, None), (None, "flag"))
        self.assertEqual(argv, [])
        self.assertEqual(mc.resolve([], "3G"), (3 << 30, "env"))
        self.assertEqual(mc.resolve([], None), (mc.DEFAULT_MAX_MEMORY_BYTES, "default"))
        with self.assertRaises(mc.CapError):
            mc.resolve(["--max-memory"], None)
        with self.assertRaises(mc.CapError):
            mc.resolve(["--max-memory", "1G", "--max-memory=2G"], None)
        with self.assertRaises(mc.CapError):
            mc.resolve([], "12")


def _run(script: str, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    e = {k: v for k, v in os.environ.items() if k != mc.ENV_VAR}
    e["PYTHONPATH"] = str(ROOT) + os.pathsep + e.get("PYTHONPATH", "")
    e.update(env or {})
    return subprocess.run(
        [sys.executable, "-c", textwrap.dedent(script), *args],
        capture_output=True, text=True, env=e, timeout=120, check=False,
    )


@unittest.skipUnless(mc.current_rss_bytes() is not None, "no RSS reading on this platform")
class RunCappedTests(unittest.TestCase):
    def test_over_cap_is_a_refusal_envelope_exit_11(self) -> None:
        r = _run(
            """
            import sys, time
            from aleph_ir.infrastructure.memory_cap import run_capped
            def main():
                hoard = []
                for _ in range(64):
                    hoard.append(b"x" * (16 << 20))  # touched pages, so RSS grows
                    time.sleep(0.02)
                return 0
            raise SystemExit(run_capped(main))
            """,
            "--max-memory", "128M",
        )
        self.assertEqual(r.returncode, 11, r.stdout + r.stderr)
        env = json.loads(r.stdout.strip().splitlines()[-1])
        self.assertEqual(env["outcome"], "refused")
        self.assertEqual(env["payload"]["code"], "memory-cap-exceeded")

    def test_under_cap_returns_main_rc_and_exports_env(self) -> None:
        r = _run(
            """
            import os, sys
            from aleph_ir.infrastructure.memory_cap import run_capped
            def main():
                print(os.environ["ALEPH_IR_MAX_MEMORY"], sys.argv[1:])
                return 3
            raise SystemExit(run_capped(main))
            """,
            "--x", "--max-memory", "1G",
        )
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("1048576K ['--x']", r.stdout)

    def test_bad_setting_is_usage_exit_2(self) -> None:
        r = _run(
            """
            from aleph_ir.infrastructure.memory_cap import run_capped
            raise SystemExit(run_capped(lambda: 0))
            """,
            env={mc.ENV_VAR: "huge"},
        )
        self.assertEqual(r.returncode, 2)
        self.assertIn("ALEPH_IR_MAX_MEMORY", r.stderr)


if __name__ == "__main__":
    unittest.main()

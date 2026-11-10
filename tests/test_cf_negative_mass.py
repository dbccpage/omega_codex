"""Tests for scripts/check_cf_negative_mass.py (exact CF against N_min on Bell-type tables).

FINITE_COMPUTATION; quantum realisability is not checked. Runs in well under 60 s.
"""
from __future__ import annotations

import ast
import importlib.util
import re
import subprocess
import sys
import tempfile
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_cf_negative_mass.py"
FIXTURE = ROOT / "docs/cf_negative_mass_fixture.json"

spec = importlib.util.spec_from_file_location("cf_negative_mass", SCRIPT)
cf = importlib.util.module_from_spec(spec)
sys.modules["cf_negative_mass"] = cf
spec.loader.exec_module(cf)

F = Fraction


class CfNegativeMassTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.stored = cf.load_stored_five()
        cls.res = cf.run_cases(full=False, stored=cls.stored)
        cls.l1 = cf.l1_cases()

    # -- the script as a whole ------------------------------------------------
    def test_script_exits_zero(self) -> None:
        start = time.monotonic()
        proc = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True, encoding="utf-8",
                              timeout=120, cwd=str(ROOT))
        self.assertLess(time.monotonic() - start, 60.0)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("FINITE_COMPUTATION", proc.stdout)
        self.assertIn("quantum realisability NOT checked", proc.stdout)
        self.assertTrue(proc.stdout.rstrip().endswith("PASS"))

    # -- pinned values --------------------------------------------------------
    def test_isotropic_chsh_family(self) -> None:
        for v in cf.VISIBILITIES:
            r = self.res[cf.chsh_name(v)]
            self.assertEqual(r["CF"], max(F(0), 2 * v - 1))
            self.assertEqual(r["N_min"], max(F(0), v - F(1, 2)))
            self.assertEqual(r["packing"], 1 - r["CF"])

    def test_q58(self) -> None:
        r = self.res["chsh_v=5/8"]
        self.assertEqual((r["packing"], r["CF"], r["N_min"]), (F(3, 4), F(1, 4), F(1, 8)))
        # the three-party Mermin Q_{5/8} has the same figures
        q = self.res["mermin_Q_5/8"]
        self.assertEqual((q["packing"], q["CF"], q["N_min"]), (F(3, 4), F(1, 4), F(1, 8)))

    def test_mermin_pstar_and_order_reversal(self) -> None:
        r = self.res["mermin_pstar"]
        self.assertEqual((r["packing"], r["CF"], r["N_min"]), (F(45, 64), F(19, 64), F(25, 256)))
        self.assertGreater(r["CF"], 2 * r["N_min"])
        q = self.res["chsh_v=5/8"]
        self.assertLess(q["CF"], r["CF"])
        self.assertGreater(q["N_min"], r["N_min"])

    def test_five_setting_from_stored_certificates(self) -> None:
        self.assertIsNotNone(self.stored)
        r = self.res["five_setting"]
        self.assertEqual((r["packing"], r["CF"], r["N_min"]), (F(227, 925), F(698, 925), F(167, 925)))
        self.assertGreater(r["CF"], 4 * r["N_min"])
        self.assertEqual(r["CF"] - 4 * r["N_min"], F(6, 185))
        self.assertEqual((r["contexts"], r["cells"], r["assignments"]), (25, 100, 1024))

    def test_forged_stored_five_certificate_is_rejected(self) -> None:
        import copy
        forged = copy.deepcopy(self.stored)
        dual = forged["nmin"]["dual"]
        k = next(i for i, s in enumerate(dual) if s != "0/1")
        a, b = dual[k].split("/")
        dual[k] = f"{int(a) + 1}/{b}"
        with self.assertRaises(cf.CertificateError):
            cf.five_from_stored(forged)
        forged = copy.deepcopy(self.stored)
        key = next(iter(forged["packing"]["primal_nonzero"]))
        forged["packing"]["primal_nonzero"][key] = "999/1000"
        with self.assertRaises(cf.CertificateError):
            cf.five_from_stored(forged)

    def test_disjoint_pr_boxes(self) -> None:
        self.assertEqual(self.l1["pr_box"]["legacy_measure"], 2)
        self.assertEqual(self.l1["pr_box"]["exact_l1_distance"], 2)
        self.assertEqual(self.l1["pr_pair"]["legacy_measure"], 4)
        self.assertEqual(self.l1["pr_pair"]["exact_l1_distance"], 4)
        self.assertEqual(self.res["pr_box"]["CF"], 1)
        self.assertEqual(self.res["pr_pair"]["CF"], 1)
        self.assertEqual(self.res["pr_pair"]["contexts"], 8)
        # CF is not half of the L1 defect: 1 != 4 / 2
        self.assertNotEqual(self.res["pr_pair"]["CF"], F(self.l1["pr_pair"]["exact_l1_distance"], 2))

    def test_cf_at_most_m_minus_one_times_nmin(self) -> None:
        for name, r in self.res.items():
            self.assertTrue(r["cf_le_m_minus_1_times_nmin"], name)

    # -- certificates ---------------------------------------------------------
    def test_every_case_has_verified_primal_and_dual(self) -> None:
        sc, t = cf.isotropic_chsh(F(5, 8))
        t = cf.check_table(sc, t)
        for lp, key in ((cf.packing_lp, "packing"), (cf.nmin_lp, "nmin")):
            costs, matrix, rhs = lp(sc, t)
            cert = self.res["chsh_v=5/8"]["_certs"][key]
            self.assertTrue(cf.verify_primal(costs, matrix, rhs, cert["primal"], cert["value"]))
            self.assertTrue(cf.verify_dual(costs, matrix, rhs, cert["dual"], cert["value"]))

    # -- negative controls ----------------------------------------------------
    def test_forged_dual_rejected(self) -> None:
        sc, t = cf.isotropic_chsh(F(5, 8))
        t = cf.check_table(sc, t)
        costs, matrix, rhs = cf.nmin_lp(sc, t)
        cert = self.res["chsh_v=5/8"]["_certs"]["nmin"]
        self.assertTrue(cf.verify_dual(costs, matrix, rhs, cert["dual"], cert["value"]))
        forged = list(cert["dual"])
        k = next(i for i, x in enumerate(forged) if x != 0)
        forged[k] += F(1, 3)
        self.assertFalse(cf.verify_dual(costs, matrix, rhs, forged, cert["value"]))

    def test_dual_with_right_value_but_infeasible_rejected(self) -> None:
        # Unlike test_forged_dual_rejected, the forged dual keeps b.y equal to the
        # certified value, so only the feasibility test A^T y <= c can reject it.
        sc, t = cf.isotropic_chsh(F(5, 8))
        t = cf.check_table(sc, t)
        for lp, key in ((cf.packing_lp, "packing"), (cf.nmin_lp, "nmin")):
            costs, matrix, rhs = lp(sc, t)
            cert = self.res["chsh_v=5/8"]["_certs"][key]
            forged, col = cf.same_value_infeasible_dual(costs, matrix, rhs, cert["dual"])
            self.assertNotEqual(forged, list(cert["dual"]))
            self.assertEqual(sum(b * y for b, y in zip(rhs, forged)), cert["value"], key)
            column = sum(matrix[i][col] * forged[i] for i in range(len(matrix)))
            self.assertGreater(column, costs[col], key)
            self.assertFalse(cf.verify_dual(costs, matrix, rhs, forged, cert["value"]), key)

    def test_verify_dual_checks_every_column(self) -> None:
        # b = 0, so every dual has value 0 and only feasibility decides.
        costs = [F(1), F(1), F(1)]
        matrix = [[F(1), F(0), F(1)], [F(0), F(1), F(1)]]
        rhs = [F(0), F(0)]
        self.assertTrue(cf.verify_dual(costs, matrix, rhs, [F(1), F(0)], F(0)))
        self.assertTrue(cf.verify_dual(costs, matrix, rhs, [F(0), F(0)], F(0)))
        for col, y in ((0, [F(2), F(-1)]), (1, [F(-1), F(2)]), (2, [F(1), F(1)])):
            action = [sum(matrix[i][j] * y[i] for i in range(2)) for j in range(3)]
            self.assertEqual([j for j in range(3) if action[j] > costs[j]], [col])
            self.assertFalse(cf.verify_dual(costs, matrix, rhs, y, F(0)), col)
        # wrong length and non-Fraction entries are refused as well
        self.assertFalse(cf.verify_dual(costs, matrix, rhs, [F(1)], F(0)))
        self.assertFalse(cf.verify_dual(costs, matrix, rhs, [1, 0], F(0)))

    def test_malformed_stored_certificate_is_a_certificate_error(self) -> None:
        import copy

        def broken(edit):
            forged = copy.deepcopy(self.stored)
            edit(forged)
            return forged

        def set_dual(value):
            def edit(f):
                f["nmin"]["dual"][0] = value
            return edit

        def set_index(index):
            def edit(f):
                f["packing"]["primal_nonzero"][index] = "1/2"
            return edit

        def drop_dual(f):
            del f["packing"]["dual"]

        cases = [set_dual("1/0"), set_dual("abc"), set_dual("1"), set_dual("1/2/3"), set_dual(7),
                 set_index("-1"), set_index("99999999"), set_index("x"), drop_dual]
        for edit in cases:
            with self.assertRaises(cf.CertificateError):
                cf.five_from_stored(broken(edit))

    def test_forged_fixture_copy_fails_the_run(self) -> None:
        import contextlib
        import io
        import json
        data = json.loads(FIXTURE.read_text(encoding="utf-8"))
        dual = data["cases"]["five_setting"]["certificates"]["nmin"]["dual"]
        k = next(i for i, s in enumerate(dual) if s != "0/1")
        a, b = dual[k].split("/")
        dual[k] = f"{int(a) + 1}/{b}"
        with tempfile.TemporaryDirectory() as d:
            forged = Path(d) / "forged.json"
            forged.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cf.main(["--fixture", str(forged)])
        self.assertEqual(rc, 1)
        self.assertIn("stored dual certificate fails", out.getvalue())

    def test_signalling_table_refused(self) -> None:
        sc, t = cf.mermin_family("pstar")
        t = dict(t)
        t[(0, (0, 0, 0))] += F(1, 64)
        t[(0, (1, 1, 1))] -= F(1, 64)  # still normalised, marginal on variable 0 moved
        with self.assertRaisesRegex(cf.TableError, "signalling"):
            cf.check_table(sc, t)

    def test_non_normalised_table_refused(self) -> None:
        sc, t = cf.isotropic_chsh(F(1, 2))
        t = dict(t)
        t[(3, (0, 1))] += F(1, 100)
        with self.assertRaisesRegex(cf.TableError, "normalised"):
            cf.check_table(sc, t)

    def test_float_input_refused(self) -> None:
        sc, t = cf.isotropic_chsh(F(1, 2))
        t = dict(t)
        t[(0, (0, 0))] = 0.25
        with self.assertRaisesRegex(cf.TableError, "non-exact"):
            cf.check_table(sc, t)

    def test_negative_entry_refused(self) -> None:
        sc, t = cf.isotropic_chsh(F(1, 2))
        t = dict(t)
        shift = t[(0, (0, 0))] + F(1, 8)
        t[(0, (0, 0))] = F(-1, 8)
        t[(0, (1, 1))] += shift  # normalisation kept, one entry negative
        with self.assertRaises(cf.TableError):
            cf.check_table(sc, t)

    def test_all_script_negative_controls_reject(self) -> None:
        controls = cf.negative_controls()
        self.assertGreaterEqual(len(controls), 15)
        names = [name for name, _ in controls]
        self.assertTrue(any("right value but infeasible" in n for n in names))
        self.assertEqual(sum(1 for n in names if "violating only column" in n), 3)
        for name, ok in controls:
            self.assertTrue(ok, name)

    # -- fixture --------------------------------------------------------------
    def test_fixture_regenerates_byte_identically(self) -> None:
        self.assertTrue(FIXTURE.exists())
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "fixture.json"
            rc = cf.main(["--write-fixture", "--fixture", str(out)])
            self.assertEqual(rc, 0)
            fresh = out.read_bytes()
        # The script writes LF; a checkout that converts line endings may hold CRLF.
        self.assertNotIn(b"\r", fresh)
        self.assertTrue(fresh.endswith(b"\n"))
        self.assertEqual(fresh, FIXTURE.read_bytes().replace(b"\r\n", b"\n"))

    # -- source hygiene -------------------------------------------------------
    def test_imports_only_stdlib_and_wdp(self) -> None:
        tree = ast.parse(SCRIPT.read_text(encoding="utf-8"))
        mods = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                mods.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom):
                mods.add((node.module or "").split(".")[0])
        stdlib = set(getattr(sys, "stdlib_module_names", ())) | {"__future__"}
        self.assertTrue(mods <= stdlib | {"wdp"}, mods - stdlib)
        self.assertIn("wdp", mods)

    def test_no_inexact_arithmetic_in_script(self) -> None:
        text = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float", text)
        self.assertNotIn("math.", text)
        self.assertNotIn("import math", text)
        self.assertIsNone(re.search(r"\b(prove|proves|proved)\b", text))
        tree = ast.parse(text)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float)
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                self.fail("true division at line %d" % node.lineno)


if __name__ == "__main__":
    unittest.main()

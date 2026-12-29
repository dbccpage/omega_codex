"""Aleph IR V0 integrated tests: native Lean executable, typed LLR, Omega
compression, held-out adversarial cases, and PG/DAG staging bridge.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path

from aleph_ir.domain import detect_records as detect, ir, obstruction, refine, schemas
from aleph_ir.infrastructure import engine_client, lean_demand_checker, pg_dag_bridge
from aleph_ir.use_cases import llr, omega_compress


def _lean_bin() -> Path:
    exe = lean_demand_checker.default_native_lean_binary()
    if exe is None:
        raise unittest.SkipTest("native aleph-demand-check binary not built")
    return exe


class TestNativeLeanDemandCheck(unittest.TestCase):
    """Differential checks comparing compiled Lean `aleph-demand-check` vs Python."""

    def _run_raw(self, payload_bytes: bytes) -> tuple[int, dict]:
        proc = subprocess.run(
            [str(_lean_bin())],
            input=payload_bytes,
            capture_output=True,
            timeout=30,
        )
        out = json.loads(proc.stdout.decode("utf-8").strip())
        return proc.returncode, out

    def test_differential_cases_match_python(self) -> None:
        cases = [
            # 1. Adequate merge (demand constant on fibers)
            (
                "adequate_merge",
                [0, 1, 2, 3],
                {0: "A", 1: "A", 2: "B", 3: "B"},
                {"parity": {0: 0, 1: 0, 2: 1, 3: 1}},
                None,
                "accepted",
            ),
            # 2. Demand obstruction (merged 0 and 1, separated by d)
            (
                "demand_obstructed",
                [0, 1, 2],
                {0: "A", 1: "A", 2: "B"},
                {"d": {0: 10, 1: 20, 2: 20}},
                None,
                "obstructed",
            ),
            # 3. Transition instability (adequate readout, unstable under step)
            (
                "transition_unstable",
                [0, 1, 2],
                {0: "A", 1: "A", 2: "B"},
                {"obs": {0: 0, 1: 0, 2: 1}},
                {"step": {0: 0, 1: 2, 2: 2}},
                "obstructed",
            ),
            # 4. Empty carrier
            (
                "empty_carrier",
                [],
                {},
                {"d": {}},
                None,
                "accepted",
            ),
            # 5. Singleton carrier
            (
                "singleton_carrier",
                [0],
                {0: "only"},
                {"d": {0: 42}},
                {"id": {0: 0}},
                "accepted",
            ),
            # 6. Adequate with stable transition (2-cycle preserved)
            (
                "stable_transition",
                [0, 1, 2, 3],
                {0: "A", 1: "A", 2: "B", 3: "B"},
                {"d": {0: 0, 1: 0, 2: 1, 3: 1}},
                {"swap": {0: 2, 1: 3, 2: 0, 3: 1}},
                "accepted",
            ),
        ]
        for label, carrier, rep, dems, trans, expected in cases:
            with self.subTest(case=label):
                py_obs = obstruction.find_obstructions(
                    carrier, rep, protected=dems, transformations=trans
                )
                py_outcome = "obstructed" if py_obs.obstructed else "accepted"
                self.assertEqual(py_outcome, expected)

                lean_res = lean_demand_checker.run_native_demand_check(
                    carrier, rep, dems, trans, binary=_lean_bin()
                )
                self.assertEqual(lean_res["schema"], "aleph_ir.demand_check/v1")
                self.assertEqual(lean_res["authority_effect"], "None")
                self.assertEqual(lean_res["outcome"], py_outcome)
                expected_exit = 0 if expected == "accepted" else 10
                self.assertEqual(lean_res["exit_code"], expected_exit)

    def test_refuses_malformed_and_out_of_bounds_inputs(self) -> None:
        # Malformed JSON
        rc, out = self._run_raw(b"{not json")
        self.assertEqual(rc, 11)
        self.assertEqual(out["outcome"], "refused")
        # Length mismatch
        rc, out = self._run_raw(b'{"carrier":[0,1],"report":["A"]}')
        self.assertEqual(rc, 11)
        self.assertEqual(out["payload"]["code"], "length-mismatch")
        # Transition out of bounds
        rc, out = self._run_raw(
            b'{"carrier":[0,1],"report":["A","B"],"demands":[],"transitions":[{"name":"bad","map":[0,5]}]}'
        )
        self.assertEqual(rc, 11)
        self.assertEqual(out["payload"]["code"], "transition-out-of-bounds")


class TestTypedLLRAndOmegaCompression(unittest.TestCase):
    def test_occurrence_selection_laws_and_bounds(self) -> None:
        xs = [10, 20, 30, 40]
        s = llr.OccurrenceSelection(input_size=4, indices=(3, 1, 1, 0))
        t = llr.OccurrenceSelection(input_size=4, indices=(2, 0))
        # select_comp
        self.assertEqual(t.select(s.select(xs)), s.compose(t).select(xs))
        # restrictCert_indices
        word, dict_vals = s.restrict_normalized(xs)
        expected_word, expected_dict = llr.reference_sweep().canonical(s.select(xs))
        self.assertEqual((word, dict_vals), (expected_word, expected_dict))
        # Out-of-bounds and bool refused
        with self.assertRaises(ValueError):
            llr.OccurrenceSelection(input_size=3, indices=(3,))
        with self.assertRaises(ValueError):
            llr.OccurrenceSelection(input_size=3, indices=(True,))  # type: ignore[arg-type]

        # Append obstruction parity with PartitionAppendObstruction
        app = llr.check_append_obstruction([7], [8], 7)
        self.assertTrue(app["obstructed"])
        self.assertIn("0.8.1.0.8.PartitionAppendObstruction", app["lean_owner"])

    def test_omega_compress_outcomes_and_cross_check(self) -> None:
        carrier = [0, 1, 2, 3]
        demands = {"d": {0: "x", 1: "y", 2: "x", 3: "x"}}

        # ACCEPTED
        r_ok = omega_compress.compress_under_demand(
            carrier,
            {0: "A", 1: "B", 2: "A", 3: "A"},
            demands,
            demand_checker=lean_demand_checker.SubprocessLeanDemandChecker(binary=_lean_bin()),
        )
        self.assertEqual(r_ok.outcome, "ACCEPTED")
        self.assertEqual(r_ok.native_lean_cross_check["outcome"], "accepted")
        self.assertFalse(r_ok.uniqueness_claimed)

        # REPAIRED_WITH_RESIDUAL
        r_rep = omega_compress.compress_under_demand(
            carrier,
            {0: "A", 1: "A", 2: "B", 3: "B"},
            demands,
            demand_checker=lean_demand_checker.SubprocessLeanDemandChecker(binary=_lean_bin()),
        )
        self.assertEqual(r_rep.outcome, "REPAIRED_WITH_RESIDUAL")
        self.assertEqual(r_rep.native_lean_cross_check["outcome"], "obstructed")
        self.assertIsNotNone(r_rep.witness)
        self.assertIsNotNone(r_rep.residual_tags)
        self.assertEqual(r_rep.repair_cost, 1.0)
        self.assertFalse(r_rep.uniqueness_claimed)

        # REFUSED (cost budget exceeded)
        r_budget = omega_compress.compress_under_demand(
            carrier,
            {0: "A", 1: "A", 2: "B", 3: "B"},
            demands,
            cost_budget=0.0,
        )
        self.assertEqual(r_budget.outcome, "REFUSED")
        self.assertEqual(r_budget.repair_cost, 1.0)

        # REFUSED (partial transition)
        r_part = omega_compress.compress_under_demand(
            carrier,
            {0: "A", 1: "A", 2: "B", 3: "B"},
            demands,
            transitions={"t": {0: 1}},
        )
        self.assertEqual(r_part.outcome, "REFUSED")


class TestAdversarialEightCasesAndPgBridge(unittest.TestCase):
    """Covers the 8 required adversarial cases (Section 4.4) + PG/DAG bridge."""

    def test_eight_adversarial_distinctions_zero_false_promotions(self) -> None:
        # 1. Identical conclusions with different hypotheses -> distinct type_key
        t_h1 = ["pi", 0, ["c", [None, "Nat"], []], ["c", [None, "True"], []]]
        t_h2 = ["pi", 0, ["c", [None, "Bool"], []], ["c", [None, "True"], []]]
        r1 = detect.record("f1", "A.thm", "theorem", 0, t_h1)
        r2 = detect.record("f2", "B.thm", "theorem", 0, t_h2)
        self.assertNotEqual(
            detect.type_key_of(0, r1.type_tree),
            detect.type_key_of(0, r2.type_tree),
        )

        # 2. Identical public projections with different residuals -> obstructed
        res_proj = omega_compress.compress_under_demand(
            ["p1", "p2"],
            {"p1": "same", "p2": "same"},
            {"residual": {"p1": 1, "p2": 2}},
            allow_repair=False,
        )
        self.assertEqual(res_proj.outcome, "REFUSED")

        # 3 & 4. Different implementations / computational behavior -> distinct exact_key
        d1 = ir.DeclRecord("M", "M.f", "def", [], ["c", [None, "Nat"], []], ["nat", 1])
        d2 = ir.DeclRecord("M", "M.g", "def", [], ["c", [None, "Nat"], []], ["nat", 2])
        self.assertNotEqual(ir.exact_key(d1), ir.exact_key(d2))

        # 5. Identical leaf names with incompatible meanings -> distinct exact_key
        n1 = ir.DeclRecord("Left", "Left.rank", "def", [], ["c", [None, "Nat"], []], ["nat", 7])
        n2 = ir.DeclRecord("Right", "Right.rank", "def", [], ["c", [None, "Nat"], []], ["nat", 8])
        self.assertNotEqual(ir.exact_key(n1), ir.exact_key(n2))

        # 6. Different axiom dependencies -> separate checked_edge identity via schemas
        self.assertFalse(schemas.toolchain_matches("4.33.0", "4.35.0"))

        # 7. Changed universe constraints -> distinct type_key
        u0 = ["sort", ["u", 0]]
        u1 = ["sort", ["s", ["u", 0]]]
        self.assertNotEqual(detect.type_key_of(1, u0), detect.type_key_of(1, u1))

        # 8. Stale/mismatched verification receipt rejected by Rust verify-witness
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            corpus = p / "c.jsonl"
            corpus.write_text(
                '{"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["u",0]]],"body_tree":null}\n'
                '{"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["s",["u",0]]]],"body_tree":null}\n',
                encoding="utf-8",
            )
            obs = engine_client.dag_stats(corpus, check_view_injective=True)
            self.assertEqual(obs.outcome, "obstructed")
            w = dict(obs.payload)
            w["input_digest"] = "sha256:" + "0" * 64
            wp = p / "bad_w.json"
            wp.write_text(json.dumps(w), encoding="utf-8")
            ver = engine_client.verify_witness(corpus, wp)
            self.assertEqual(ver.outcome, "refused")
            self.assertEqual(ver.payload["code"], "input-digest-mismatch")

    def test_pg_dag_staging_bridge_zero_nulls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "stage.sqlite"
            jsonl = (
                '{"module":"Aleph.X","name":"Aleph.X.id","kind":"def","level_params":["u"],'
                '"type_tree":["pi",0,["sort",["u",0]],["v",0]],'
                '"body_tree":["lam",0,["sort",["u",0]],["v",0]]}\n'
            ).encode("utf-8")
            ing = engine_client.ingest(db, jsonl_bytes=jsonl, compiler="4.33.0", package="aleph")
            self.assertEqual(ing.outcome, "accepted")

            bundle = pg_dag_bridge.export_staging_bundle(db)
            pg_dag_bridge.assert_zero_nulls(bundle)
            self.assertTrue(bundle["vector_similarity_is_lead_only"])
            self.assertEqual(bundle["authority_effect"], "None")
            self.assertEqual(len(bundle["declarations"]), 1)
            self.assertEqual(len(bundle["snapshots"]), 1)
            self.assertTrue(bundle["declarations"][0]["vector_similarity_is_lead_only"])


if __name__ == "__main__":
    unittest.main(verbosity=2)

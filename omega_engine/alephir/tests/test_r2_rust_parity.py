"""Differential parity tests: Rust `aleph-ir` (generalize, detect, compress) vs Python references.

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
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from aleph_ir.domain import detect_records as DREC
from aleph_ir.domain import generalize as PY_GEN
from aleph_ir.entrypoints import detect_cli as PY_DETECT_CLI
from aleph_ir.infrastructure import conditions as PY_COND
from aleph_ir.infrastructure import engine_client
from aleph_ir.use_cases import omega_compress as PY_COMPRESS


def _c(name: str):
    return ["c", [None, name], []]


def _app(head, *args):
    for a in args:
        head = ["@", head, a]
    return head


def _pi(dom, body, kind: int = 0):
    return ["pi", kind, dom, body]


def _lam(dom, body, kind: int = 0):
    return ["lam", kind, dom, body]


def _let(dom, val, body, nondep: bool = False):
    return ["let", nondep, dom, val, body]


def _v(i):
    return ["v", i]


def _run_raw(args: list[str]) -> dict:
    exe = engine_client.locate_engine_binary()
    proc = subprocess.run([str(exe), *args], capture_output=True, text=True, check=True)
    return json.loads(proc.stdout)


class TestR2GeneralizeParity(unittest.TestCase):
    def test_anti_unify_proposed_and_refused_match_python(self):
        nat, int_t = _c("Nat"), _c("Int")
        cases = [
            # Context-keyed hole reuse: depth 0 vs under lam -> 2 holes
            (_app(_c("f"), _c("a"), _lam(nat, _c("a"))),
             _app(_c("f"), _c("b"), _lam(nat, _c("b"))),
             False),
            # Same context -> 1 hole
            (_app(_c("f"), _lam(nat, _c("a")), _lam(nat, _c("a"))),
             _app(_c("f"), _lam(nat, _c("b")), _lam(nat, _c("b"))),
             False),
            # Let domain, value, body -> 3 holes
            (_let(_c("a"), _c("a"), _c("a")),
             _let(_c("b"), _c("b"), _c("b")),
             False),
            # Projection preserved
            (["proj", [None, "S"], 0, _app(_c("g"), _c("a"))],
             ["proj", [None, "S"], 0, _app(_c("g"), _c("b"))],
             False),
            # Bijective holes guard
            (_app(_c("f"), _c("a"), _c("a")),
             _app(_c("f"), _c("b"), _c("c")),
             True),
            # Capture refusal
            (_lam(nat, _lam(int_t, _app(_c("f"), _v(0)))),
             _lam(nat, _lam(int_t, _app(_c("f"), _v(1)))),
             False),
            # Out-of-scope refusal
            (_lam(nat, _v(1)), _lam(nat, _v(1)), False),
            # Variable head refusal
            (_lam(nat, _app(_v(0), _c("a"))),
             _lam(nat, _app(_v(0), _c("a"))),
             False),
            # Bool de Bruijn guard
            (_lam(nat, _v(True)), _lam(nat, _v(1)), False),
            # Outside fragment
            (["mvar"], ["mvar"], False),
        ]

        for left, right, bij in cases:
            with self.subTest(left=left, right=right, bij=bij):
                py_res = PY_GEN.anti_unify(left, right, bijective_holes=bij)
                args = [
                    "generalize", "--mode", "anti-unify",
                    "--left-json", json.dumps(left, separators=(",", ":"), ensure_ascii=False),
                    "--right-json", json.dumps(right, separators=(",", ":"), ensure_ascii=False),
                    "--raw",
                ]
                if bij:
                    args.append("--bijective-holes")
                rs_raw = _run_raw(args)
                self.assertEqual(rs_raw["status"], py_res["status"])
                self.assertEqual(rs_raw["refusal"], py_res["refusal"])
                self.assertEqual(rs_raw["template"], py_res["template"])
                self.assertEqual(rs_raw["substitutions"], py_res["substitutions"])
                self.assertEqual(rs_raw["holes"], py_res["holes"])
                self.assertEqual(rs_raw["reconstructs"], py_res["reconstructs"])
                self.assertEqual(rs_raw["certified"], False)
                self.assertEqual(rs_raw["proof_generalization"], False)

                # Also verify enveloped client wrapper
                env = engine_client.generalize(
                    mode="anti-unify", left=left, right=right, bijective_holes=bij
                )
                self.assertEqual(env.authority_effect, "None")
                if py_res["status"] == "proposed":
                    self.assertEqual(env.outcome, "accepted")
                    self.assertEqual(env.exit_code, 0)
                    self.assertEqual(env.payload["holes"], py_res["holes"])
                else:
                    self.assertEqual(env.outcome, "refused")
                    self.assertEqual(env.exit_code, 11)
                    self.assertEqual(env.payload["code"], py_res["refusal"])

    def test_max_holes_budget_returns_exit_13(self):
        left = _app(_c("f"), _c("a"), _c("c"))
        right = _app(_c("f"), _c("b"), _c("d"))
        resp = engine_client.generalize(
            mode="anti-unify", left=left, right=right, max_holes=1
        )
        self.assertEqual(resp.outcome, "budget_exhausted")
        self.assertEqual(resp.exit_code, 13)
        self.assertEqual(resp.payload["budget_kind"], "max_holes")

    def test_conditions_canonical_and_transport_certificate_match_python(self):
        nat, bool_t = _c("Nat"), _c("Bool")
        eq0 = ["c", [None, "Eq"], [["0"]]]
        left = _pi(nat, _pi(bool_t, _app(eq0, bool_t, _v(0), _v(0))))
        right = _pi(bool_t, _pi(_c("True"), _pi(nat, _app(eq0, bool_t, _v(2), _v(2)))))

        py_key_l, py_map_l = PY_COND.canonical(left, 0)
        py_key_r, py_map_r = PY_COND.canonical(right, 0)
        self.assertEqual(py_key_l, py_key_r)
        py_cert = PY_COND.certificate(left, right)

        rs_canon_l = engine_client.generalize(mode="canonical-condition", input_tree=left)
        self.assertEqual(rs_canon_l.outcome, "accepted")
        self.assertEqual(rs_canon_l.payload["key"], py_key_l)
        self.assertEqual(rs_canon_l.payload["mapping"], py_map_l)

        rs_canon_r = engine_client.generalize(mode="canonical-condition", input_tree=right)
        self.assertEqual(rs_canon_r.payload["key"], py_key_r)
        self.assertEqual(rs_canon_r.payload["mapping"], py_map_r)

        rs_cert = engine_client.generalize(mode="transport-cert", left=left, right=right)
        self.assertEqual(rs_cert.outcome, "accepted")
        self.assertEqual(rs_cert.payload["source"], py_cert)


class TestR2DetectParity(unittest.TestCase):
    def _sample_rows(self) -> list[str]:
        eq = lambda a, b, ty=None: _app(DREC.const("Eq"), ty or _c("X"), a, b)
        iff = lambda a, b: _app(DREC.const("Iff"), a, b)
        and_ = lambda a, b: _app(DREC.const("And"), a, b)
        x = _c("X")
        shared_rare = _app(DREC.const("A.rareOp"), DREC.const("A.seed"), DREC.const("A.tag"))
        rows = [
            # Theorems covering all 8 law shapes
            ["out/Aleph/F.lean", "A.N_classifies", "theorem", 0,
             _pi(x, _pi(x, iff(eq(_app(DREC.const("A.N"), _v(1)), _app(DREC.const("A.N"), _v(0))),
                               _app(DREC.const("A.E"), _v(1), _v(0))))), None],
            ["out/Aleph/F.lean", "A.E_N", "theorem", 0,
             _pi(x, _app(DREC.const("A.E"), _v(0), _app(DREC.const("A.N"), _v(0)))), None],
            ["out/Aleph/F.lean", "A.idem", "theorem", 0,
             _pi(x, eq(_app(DREC.const("A.m"), _app(DREC.const("A.m"), _v(0))),
                       _app(DREC.const("A.m"), _v(0)))), None],
            ["out/Aleph/F.lean", "A.readout", "theorem", 0,
             _pi(x, eq(_app(DREC.const("A.lbl"), _app(DREC.const("A.norm"), _v(0))),
                       _app(DREC.const("A.lbl"), _v(0)))), None],
            ["out/Aleph/F.lean", "A.decode", "theorem", 0,
             _pi(x, eq(_app(DREC.const("A.d"), _app(DREC.const("A.N"), _v(0))), _v(0))), None],
            ["out/Aleph/F.lean", "A.bin", "theorem", 0,
             _pi(x, _pi(x, eq(_app(DREC.const("A.comb"), _app(DREC.const("A.N"), _v(1)), _app(DREC.const("A.N"), _v(0))),
                              _app(DREC.const("A.N"), _app(DREC.const("A.star"), _v(1), _v(0)))))), None],
            ["out/Aleph/F.lean", "A.descent", "theorem", 0,
             _pi(x, _pi(x, _pi(eq(_app(DREC.const("A.N"), _v(1)), _app(DREC.const("A.N"), _v(0))),
                               eq(_app(DREC.const("A.N"), _app(DREC.const("A.T"), _v(2))),
                                  _app(DREC.const("A.N"), _app(DREC.const("A.T"), _v(1))))))), None],
            ["out/Aleph/F.lean", "A.cert", "theorem", 0,
             _pi(_c("Packet"), iff(eq(_app(DREC.const("A.check"), _v(0)), DREC.const("Bool.true"), ty=_c("Bool")),
                                   and_(_app(DREC.const("A.hdr"), _v(0)), _app(DREC.const("A.bdy"), _v(0))))), None],
            # Candidate pairs: exact, aliased, and rare-subterm
            ["out/Aleph/F.lean", "Aleph.alpha", "def", 0, _pi(x, x),
             ["lam", 0, x, _app(DREC.const("A.alias"), _v(0))]],
            ["out/Math/G.lean", "Math.alpha", "def", 0, _pi(x, x),
             ["lam", 0, x, _app(DREC.const("A.real"), _v(0))]],
            ["out/Math/G.lean", "Math.beta", "def", 0, _pi(x, x),
             ["lam", 0, x, _app(DREC.const("A.wrap"), shared_rare, _v(0))]],
            ["out/Aleph/F.lean", "Aleph.gamma", "def", 0, _pi(_c("Y"), _c("Y")),
             ["lam", 0, _c("Y"), _app(DREC.const("B.wrap"), shared_rare, _v(0))]],
        ]
        return [json.dumps(r) for r in rows]

    def test_detect_cli_matches_python_exactly(self):
        lines = self._sample_rows()
        jsonl_text = "\n".join(lines) + "\n"
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            in_path = td_path / "sample.jsonl"
            alias_path = td_path / "aliases.txt"
            py_out = td_path / "py_detect.json"
            in_path.write_text(jsonl_text, encoding="utf-8")
            alias_path.write_text("A.alias -> A.real\n", encoding="utf-8")

            rc = PY_DETECT_CLI.main([
                str(in_path), "--mode", "cross", "--aliases", str(alias_path),
                "--max-rare-df", "4", "--out", str(py_out),
            ])
            self.assertEqual(rc, 0)
            py_payload = json.loads(py_out.read_text(encoding="utf-8"))

            rs_resp = engine_client.detect(
                in_path, mode="cross", aliases_path=alias_path, max_rare_df=4
            )
            self.assertEqual(rs_resp.outcome, "accepted")
            self.assertEqual(rs_resp.exit_code, 0)
            self.assertEqual(rs_resp.payload, py_payload)

            # Truncation parity
            py_trunc_out = td_path / "py_trunc.json"
            PY_DETECT_CLI.main([
                str(in_path), "--mode", "cross", "--max-pairs-per-bucket", "1",
                "--out", str(py_trunc_out),
            ])
            py_trunc = json.loads(py_trunc_out.read_text(encoding="utf-8"))
            rs_trunc = engine_client.detect(
                jsonl_bytes=jsonl_text.encode("utf-8"),
                mode="cross",
                max_pairs_per_bucket=1,
            )
            self.assertEqual(rs_trunc.payload, py_trunc)
            self.assertFalse(rs_trunc.payload["omitted_establishes_inequivalence"])
            self.assertTrue(rs_trunc.payload["incomplete"])


class TestR2CompressParity(unittest.TestCase):
    def test_compress_outcomes_match_python_omega_compress(self):
        cases = [
            # ACCEPTED
            {
                "carrier": ["0", "1", "2", "3"],
                "report": {"0": "even", "1": "odd", "2": "even", "3": "odd"},
                "demands": {"parity": {"0": 0, "1": 1, "2": 0, "3": 1}},
                "transitions": {"add2": {"0": "2", "1": "3", "2": "0", "3": "1"}},
                "allow_repair": True,
                "cost_budget": None,
                "missing_policy": "reject",
            },
            # REPAIRED_WITH_RESIDUAL
            {
                "carrier": ["a", "b", "c"],
                "report": {"a": 0, "b": 0, "c": 1},
                "demands": {"tag": {"a": 0, "b": 0, "c": 1}},
                "transitions": {"step": {"a": "c", "b": "b", "c": "c"}},
                "allow_repair": True,
                "cost_budget": 5.0,
                "missing_policy": "reject",
            },
            # REFUSED (allow_repair = False)
            {
                "carrier": ["a", "b", "c"],
                "report": {"a": 0, "b": 0, "c": 1},
                "demands": {"tag": {"a": 0, "b": 0, "c": 1}},
                "transitions": {"step": {"a": "c", "b": "b", "c": "c"}},
                "allow_repair": False,
                "cost_budget": None,
                "missing_policy": "reject",
            },
            # REFUSED (cost_budget exceeded)
            {
                "carrier": ["a", "b", "c"],
                "report": {"a": 0, "b": 0, "c": 1},
                "demands": {"tag": {"a": 0, "b": 0, "c": 1}},
                "transitions": {"step": {"a": "c", "b": "b", "c": "c"}},
                "allow_repair": True,
                "cost_budget": 0.0,
                "missing_policy": "reject",
            },
            # REFUSED (duplicate carrier element)
            {
                "carrier": ["a", "a"],
                "report": {"a": 0},
                "demands": {},
                "transitions": None,
                "allow_repair": True,
                "cost_budget": None,
                "missing_policy": "reject",
            },
        ]

        for idx, payload in enumerate(cases):
            with self.subTest(case=idx):
                py_receipt = PY_COMPRESS.compress_under_demand(
                    payload["carrier"],
                    payload["report"],
                    payload["demands"],
                    transitions=payload["transitions"],
                    allow_repair=payload["allow_repair"],
                    cost_budget=payload["cost_budget"],
                    missing_policy=payload["missing_policy"],
                ).to_dict()
                rs_receipt = engine_client.compress_raw(payload)
                self.assertEqual(rs_receipt, py_receipt)

                env = engine_client.compress(payload)
                self.assertEqual(env.authority_effect, "None")
                if py_receipt["outcome"] in ("ACCEPTED", "REPAIRED_WITH_RESIDUAL"):
                    self.assertEqual(env.outcome, "accepted")
                    self.assertEqual(env.exit_code, 0)
                    self.assertEqual(env.payload, py_receipt)
                else:
                    self.assertEqual(env.outcome, "refused")
                    self.assertEqual(env.exit_code, 11)

        # --strict-budget exit 13 check
        strict = engine_client.compress(cases[3], strict_budget=True)
        self.assertEqual(strict.outcome, "budget_exhausted")
        self.assertEqual(strict.exit_code, 13)


if __name__ == "__main__":
    unittest.main()

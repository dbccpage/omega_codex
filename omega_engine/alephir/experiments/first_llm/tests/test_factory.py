"""Factory unit tests (synthetic shards; no Lean needed).

  cd omega_engine/alephir && python -m unittest experiments.first_llm.tests.test_factory
"""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from experiments.first_llm import build, validate
from experiments.first_llm.manifest import (GzJsonlWriter, StageRefused, StageResult, read_jsonl,
                                            run_stage, sha256_file)
from experiments.first_llm.serialize import tokens


def const(*parts):
    name = None
    for p in parts:
        name = [name, p]
    return ["c", name, []]


def rec(name, deps=(), status="complete", stmt="A"):
    return {"kind": "theorem", "name": name, "is_private_name": False, "deps_value": list(deps),
            "deps_value_status": status, "level_params": [],
            "type_tree": ["@", const("Eq"), const(stmt)]}


def corpus(tmp: Path, mods: dict[str, list[dict]]) -> Path:
    for m, rows in mods.items():
        (tmp / f"{m}.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    p = tmp / "corpus.json"
    p.write_text(json.dumps({"shard_dir": str(tmp), "modules": sorted(mods), "targets": sorted(mods),
                             "imports": {}}))
    return p


class Serialize(unittest.TestCase):
    def test_prefix_order_and_names(self):
        t = ["pi", 0, const("Nat"), ["@", const("Nat", "succ"), ["v", 0]]]
        self.assertEqual(tokens(t), ["Π", "b0", "c:Nat", "@", "c:Nat.succ", "v0"])


class Build(unittest.TestCase):
    def test_labels_exclusions_and_no_own_name(self):
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)
            c = corpus(tmp, {
                "A.B.C": [rec("lem1"), rec("lem2", deps=["lem1"])],
                "A.B.D": [rec("t", deps=["lem1", "t", "someDef", "lem3"], stmt="B"), rec("lem3", stmt="C"),
                          rec("t._proof_1", deps=["lem1"]), rec("u", deps=["lem1"], status="unavailable")]})
            out = tmp / "o"
            out.mkdir()
            build.stage(tmp, {"target_prefixes": ["A"]}, c)(out)
            rows = {r["name"]: r for r in read_jsonl(out / "pairs.jsonl.gz")}
            self.assertEqual(rows["t"]["labels"], ["lem1"])  # self, definition, same module dropped
            self.assertNotIn("c:t", rows["t"]["input"])
            why = {r.get("name"): r["reason"] for r in read_jsonl(out / "exclusions.jsonl.gz")}
            self.assertTrue(rows["t"]["usable"])
            self.assertEqual(why["t._proof_1"], "generated-name")
            self.assertEqual(why["u"], "deps-value-unavailable")
            self.assertEqual(why["lem2"], "empty-label")  # its only dependency is in the same module


def pairs_file(tmp: Path, n_fam=40, per=8) -> Path:
    p = tmp / "pairs.jsonl.gz"
    w = GzJsonlWriter(p)
    for f in range(n_fam):
        for i in range(per):
            w.write({"id": f"M.F{f}.X::t{f}_{i}", "module": f"M.F{f}.X", "name": f"t{f}_{i}",
                     "family": f"M.F{f}.X", "stmt": f"s{f}_{i}", "input": ["a"] * 3, "labels": ["l"]})
    w.close()
    return p


CFG = {"split_salt": "s", "max_input_tokens": 10, "max_labels": 4,
       "thresholds": {"smoke": [10, 2], "preliminary": [100000, 1]}}


class Validate(unittest.TestCase):
    def run_v(self, tmp, cfg=CFG, extra=None, pairs=None):
        out = tmp / "v"
        out.mkdir(exist_ok=True)
        res = validate.stage(tmp, cfg, pairs or pairs_file(tmp), extra or {})(out)
        return res, list(read_jsonl(out / "dataset.jsonl.gz"))

    def test_families_never_cross_splits(self):
        with tempfile.TemporaryDirectory() as d:
            _, rows = self.run_v(Path(d))
            seen = {}
            for r in rows:
                seen.setdefault(r["family"], set()).add(r["split"])
            self.assertTrue(all(len(v) == 1 for v in seen.values()))

    def test_shared_statement_joins_families(self):
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)
            p = pairs_file(tmp)
            rows = list(read_jsonl(p))
            for r in rows:
                r["stmt"] = "same" if r["id"].endswith("_0") else r["stmt"]
            w = GzJsonlWriter(tmp / "p2.jsonl.gz")
            for r in rows:
                w.write(r)
            w.close()
            with self.assertRaises(StageRefused) as e:  # one group -> no test split
                self.run_v(tmp, pairs=tmp / "p2.jsonl.gz")
            self.assertEqual(e.exception.reason, "below-smoke-threshold")

    def test_revocation_and_reserved(self):
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)
            rev = tmp / "rev.txt"
            rev.write_text("M.F0.X::t0_0\n")
            res, rows = self.run_v(tmp, {**CFG, "reserved_families": ["M.F1.X"]}, {"revocations": rev})
            self.assertEqual(res.facts["revoked"], 1)
            self.assertNotIn("M.F0.X::t0_0", [r["id"] for r in rows])
            self.assertNotIn("train", {r["split"] for r in rows if r["family"] == "M.F1.X"})

    def test_over_length_excluded_not_truncated(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(StageRefused):
                self.run_v(Path(d), {**CFG, "max_input_tokens": 2})


class Cache(unittest.TestCase):
    def test_reuse_invalidation_and_determinism(self):
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            src = work / "in.txt"
            src.write_text("a")
            calls = []

            def fn(out):
                calls.append(1)
                w = GzJsonlWriter(out / "o.jsonl.gz")
                w.write({"x": src.read_text()})
                w.close()
                return StageResult({"o": out / "o.jsonl.gz"})

            m1 = run_stage(work, "s", {"c": 1}, {"in": src}, fn)
            m2 = run_stage(work, "s", {"c": 1}, {"in": src}, fn)
            self.assertTrue(m2["reused"])
            h = sha256_file(Path(m1["outputs"]["o"]["path"]))
            m3 = run_stage(work, "s", {"c": 1}, {"in": src}, fn, force=True)
            self.assertEqual(h, m3["outputs"]["o"]["sha256"])  # byte-identical rerun
            src.write_text("b")
            m4 = run_stage(work, "s", {"c": 1}, {"in": src}, fn)
            self.assertNotEqual(m4["cache_key"], m1["cache_key"])
            self.assertTrue(Path(m1["outputs"]["o"]["path"]).exists())  # generation 1 preserved
            Path(m4["outputs"]["o"]["path"]).write_bytes(b"tampered")
            run_stage(work, "s", {"c": 1}, {"in": src}, fn)
            self.assertEqual(len(calls), 4)  # a tampered output is rebuilt

    def test_refusal_is_recorded(self):
        with tempfile.TemporaryDirectory() as d:
            def fn(out):
                raise StageRefused("resource", "x")
            with self.assertRaises(StageRefused):
                run_stage(Path(d), "s", {}, {}, fn)
            m = json.loads(next(Path(d).glob("cache/s/*/manifest.json")).read_text())
            self.assertEqual(m["status"], "refused:resource")


class Model(unittest.TestCase):
    def test_suggestions_are_distinct_lemma_tokens(self):
        try:
            import torch
        except ImportError:
            self.skipTest("torch not installed")
        from experiments.first_llm.model import build as mk, suggest
        torch.manual_seed(0)
        m = mk({"vocab": 30, "d": 16, "layers": 1, "heads": 2, "ctx": 32})
        ids = suggest(m, [4, 5, 6], first_lemma=20, sep=2, eos=-1, k=8)
        self.assertEqual(len(ids), len(set(ids)))
        self.assertLess(float(m.tok.weight.std()), 0.05)
        self.assertTrue(all(20 <= i < 30 for i in ids))


if __name__ == "__main__":
    unittest.main()

"""ALEPHIR_REFACTOR_004: env-query check compares the *decoded candidate
archive*, and the Python subst decoder budgets before expanding.

AuthorityEffect: None.

The env-query check runs against a stand-in ``lean`` (a small script that
answers ``--env-query`` with records from a JSON file), so the comparison
logic is tested without a Lean build. The stand-in returns the reference
records: a check that compared ``reference.jsonl`` with itself would pass
even when the archive is corrupt.

Run:  python3 -m unittest tests.test_phase04_env_query_decoded -v
"""
from __future__ import annotations

import copy
import json
import os
import stat
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure.production_archive import dumps  # noqa: E402
from experiments.substitution_compression import env_query_check, subst  # noqa: E402
from experiments.substitution_compression.subst import SubstRefusal  # noqa: E402

FAKE_LEAN = """#!{python}
import json, os, sys
args = sys.argv[1:]
derived = json.load(open(os.environ["FAKE_DERIVED"], encoding="utf-8"))
names = [args[i + 1] for i, a in enumerate(args) if a == "--decl"]
for name in names:
    rec = derived.get(name)
    print(json.dumps({{"requested_name": name, "found": rec is not None,
                      "record": rec}}))
"""


def rec(name, tree, module="Pilot.M"):
    return {"schema_version": 1, "module": module, "source_file": "p.lean",
            "name": name, "kind": "theorem", "level_params": [],
            "type_tree": tree, "body_tree": ["c", [None, "B"], []],
            "type_binders": [], "body_binders": [], "deps_type": [],
            "deps_body": [], "extra": {}}


class EnvQueryDecoded(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        # Nested four deep: the checker resolves the repo as HERE.parents[3].
        root = Path(self.tmp.name) / "omega_engine" / "alephir" / "x" / "y"
        root.mkdir(parents=True)
        (Path(self.tmp.name) / "fm" / "lean").mkdir(parents=True)
        self.root = root
        (root / "corpus").mkdir()
        (root / "results").mkdir()
        (root / "scratch" / "olean").mkdir(parents=True)
        self.reference = [
            rec("Pilot.a", ["@", ["c", [None, "F"], []], ["nat", 1]]),
            rec("Pilot.b", ["@", ["c", [None, "F"], []], ["nat", 2]]),
        ]
        with (root / "corpus" / "reference.jsonl").open("w") as handle:
            for row in self.reference:
                handle.write(dumps(row) + "\n")
        (root / "corpus" / "split_manifest.json").write_text(json.dumps(
            {"modules": {"Pilot.M": {"split": "side"}}}))
        self.archive, _stats = subst.encode_records(self.reference, [])
        fake = root / "lean"
        fake.write_text(FAKE_LEAN.format(python=sys.executable))
        fake.chmod(fake.stat().st_mode | stat.S_IEXEC)
        (root / "derived.json").write_text(json.dumps(
            {r["name"]: r for r in self.reference}))
        self.env = {"LEAN_BIN": str(fake),
                    "SUBST_SCRATCH": str(root / "scratch"),
                    "FAKE_DERIVED": str(root / "derived.json")}

    def tearDown(self):
        self.tmp.cleanup()

    def run_check(self, archive):
        (self.root / "results" / "archive_pilot.json").write_text(
            dumps(archive), encoding="utf-8")
        with mock.patch.object(env_query_check, "HERE", self.root), \
                mock.patch.dict(os.environ, self.env):
            code = env_query_check.main()
        report = json.loads((self.root / "results"
                             / "env_query_check.json").read_text())
        return code, report

    def test_intact_archive_passes(self):
        code, report = self.run_check(self.archive)
        self.assertEqual(code, 0, report)
        self.assertTrue(report["ok"])
        self.assertEqual(report["compared_against"], "decoded-candidate-archive")
        self.assertEqual(report["records_matched"], 2)

    def test_one_node_mutation_in_archive_fails(self):
        mutated = copy.deepcopy(self.archive)
        literal = mutated["declarations"][1]["type"]["l"]
        literal[2][1] = 3  # ["nat", 2] -> ["nat", 3]: one node
        code, report = self.run_check(mutated)
        self.assertEqual(code, 1, report)
        self.assertFalse(report["ok"])
        self.assertEqual(report["field_mismatches"], {"type_tree": 1})
        self.assertEqual(report["decoded_vs_reference"]["ok"], False)

    def test_undecodable_archive_fails_closed(self):
        broken = copy.deepcopy(self.archive)
        broken["declaration_count"] = 3
        code, report = self.run_check(broken)
        self.assertEqual(code, 1, report)
        self.assertFalse(report["ok"])
        self.assertEqual(report["decode_refusal"], "count-mismatch")


class PythonDecoderBudget(unittest.TestCase):
    def test_refuses_before_expanding(self):
        template = ["hole", "x"]
        for _ in range(1, 200):
            template = ["@", template, ["hole", "x"]]
        residual = ["c", 0, []]
        for i in range(1, 200):
            residual = ["@", residual, ["nat", i]]
        rules = [template]
        encoded = {"r": 0, "res": [residual]}
        expected = subst.expansion_cost(template, {"x": subst.node_count(residual)})
        self.assertEqual(expected, subst.node_count(subst.substitute(
            template, {"x": residual})))
        with mock.patch.object(subst, "substitute",
                               side_effect=AssertionError("expanded")):
            with self.assertRaises(SubstRefusal) as ctx:
                subst.decode_tree(encoded, rules, [expected - 1])
        self.assertEqual(ctx.exception.args[0], "expansion-budget")
        budget = [expected]
        start = time.monotonic()
        subst.decode_tree(encoded, rules, budget)
        self.assertEqual(budget[0], 0)
        self.assertLess(time.monotonic() - start, 30)


if __name__ == "__main__":
    unittest.main()

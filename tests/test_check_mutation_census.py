"""Tests for scripts/check_mutation_census.py. OPERATIONAL meta-check.

Each injection builds a toy check script and toy test file in a temporary directory
and runs the census on it; the census must refuse with exactly the injected code.
"""
from __future__ import annotations

import importlib.util
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_mutation_census.py"
spec = importlib.util.spec_from_file_location("check_mutation_census", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

TOY = '''
REFUSAL_CODES = {registry}

def check(payload):
    if payload == "both":
        return ["A", "B"]
    if isinstance(payload, dict) and "verified" in payload:
        return ["B"]
    if not isinstance(payload, dict) or not isinstance(payload.get("rows"), list) or not payload["rows"]:
        return ["A"]
    return []
{probe}
'''
PROBE_OK = '''
PROBE_CODES = {"empty": "A", "verdict": "B", "flags_for_data": "A"}
def probe_codes(payload):
    return check(payload)
def probe_positive():
    return {"rows": [1, 2]}
'''
PROBE_HOLLOW = '''
PROBE_CODES = {"empty": "A", "verdict": "B"}
def probe_codes(payload):
    return []
def probe_positive():
    return {"rows": [1, 2]}
'''
TEST = '''
import importlib.util
from pathlib import Path
_spec = importlib.util.spec_from_file_location("toy", Path(__file__).resolve().parents[1] / "scripts/check_toy.py")
toy = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(toy)
def _boom():
    raise RuntimeError("boom")
INJECTIONS = {injections}
'''
# The hollow checker of the D02/D04 review: accepts every input, while its test file
# returns the declared codes itself.
HOLLOW_TOY = '''
REFUSAL_CODES = ("A", "B")

def check(payload):
    return []
'''
HOLLOW_INJ = ('[{"code": "A", "name": "x", "run": lambda: ["A"]},'
              ' {"code": "B", "name": "y", "run": lambda: ["B"]}]')
GOOD_INJ = ('[{"code": "A", "name": "empty", "run": lambda: toy.check({})},'
            ' {"code": "B", "name": "verdict", "run": lambda: toy.check({"rows": [1], "verified": True})}')


def census_codes(registry='("A", "B")', injections=GOOD_INJ + "]", probe=PROBE_OK,
                 write_test=True, targets=None, toy=None):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "scripts").mkdir()
        (root / "tests").mkdir()
        script = root / "scripts/check_toy.py"
        if toy is not None:
            text = toy
        elif registry:
            text = textwrap.dedent(TOY.format(registry=registry, probe=probe))
        else:
            text = "def check(p):\n    return []\n"
        script.write_text(text, encoding="utf-8")
        if write_test:
            (root / "tests/test_check_toy.py").write_text(TEST.format(injections=injections),
                                                         encoding="utf-8")
        report = m.run_census([script] if targets is None else targets, root / "tests")
        return m.codes(report)


INJECTIONS = [
    {"code": "CENSUS_EMPTY_TARGETS", "name": "no_targets", "run": lambda: census_codes(targets=[])},
    {"code": "CENSUS_NO_REGISTRY", "name": "registry_absent", "run": lambda: census_codes(registry="")},
    {"code": "CENSUS_REGISTRY_MALFORMED", "name": "duplicate_code",
     "run": lambda: census_codes(registry='("A", "A")')},
    {"code": "CENSUS_NO_TEST_FILE", "name": "test_absent", "run": lambda: census_codes(write_test=False)},
    {"code": "CENSUS_NO_INJECTIONS", "name": "empty_injections", "run": lambda: census_codes(injections="[]")},
    {"code": "CENSUS_UNCOVERED_CODE", "name": "code_b_uncovered",
     "run": lambda: census_codes(injections='[{"code": "A", "name": "e", "run": lambda: toy.check({})}]')},
    {"code": "CENSUS_UNREGISTERED_CODE", "name": "code_c_unregistered",
     "run": lambda: census_codes(injections=GOOD_INJ + ', {"code": "C", "name": "c", "run": lambda: ["C"]}]')},
    {"code": "CENSUS_WRONG_REASON", "name": "b_refused_as_a",
     "run": lambda: census_codes(injections=GOOD_INJ + ', {"code": "B", "name": "w", "run": lambda: toy.check({})}]')},
    {"code": "CENSUS_INJECTION_ERROR", "name": "injection_raises",
     "run": lambda: census_codes(injections=GOOD_INJ + ', {"code": "A", "name": "x", "run": _boom}]')},
    {"code": "CENSUS_HOLLOW_CHECKER", "name": "probe_accepts_everything",
     "run": lambda: census_codes(probe=PROBE_HOLLOW)},
    {"code": "CENSUS_CODE_NOT_FROM_SCRIPT", "name": "injection_returns_literal",
     "run": lambda: census_codes(injections=GOOD_INJ + ', {"code": "A", "name": "lit", "run": lambda: ["A"]}]')},
]


class Census(unittest.TestCase):
    def test_toy_positive_passes(self):
        self.assertEqual(census_codes(), [])

    def test_inexact_injection_covers_when_marked(self):
        inj = ('[{"code": "A", "name": "e", "run": lambda: toy.check("both"), "exact": False},'
               ' {"code": "B", "name": "v", "run": lambda: toy.check({"verified": True})}]')
        self.assertEqual(census_codes(injections=inj), [])
        inj_exact = inj.replace(', "exact": False', "")
        self.assertEqual(census_codes(injections=inj_exact), ["CENSUS_UNCOVERED_CODE", "CENSUS_WRONG_REASON"])

    def test_hollow_checker_of_the_review_is_refused(self):
        self.assertEqual(census_codes(toy=HOLLOW_TOY, injections=HOLLOW_INJ),
                         ["CENSUS_CODE_NOT_FROM_SCRIPT", "CENSUS_UNCOVERED_CODE"])

    def test_script_call_that_returns_nothing_does_not_launder_a_literal(self):
        inj = ('[{"code": "A", "name": "x", "run": lambda: toy.check({})},'
               ' {"code": "B", "name": "y", "run": lambda: toy.check({"rows": [1]}) or ["B"]}]')
        self.assertEqual(census_codes(injections=inj),
                         ["CENSUS_CODE_NOT_FROM_SCRIPT", "CENSUS_UNCOVERED_CODE"])

    def test_traced_call_restores_outer_profiler(self):
        seen = []
        outer = lambda frame, event, arg: seen.append(event)
        sys.setprofile(outer)
        try:
            result, found = m.traced_call(lambda: m.codes({"refusals": [{"code": "X"}]}), SCRIPT, {"X"})
            self.assertIs(sys.getprofile(), outer)
        finally:
            sys.setprofile(None)
        self.assertEqual((result, found), (["X"], {"X"}))
        self.assertIn("return", seen)

    def test_battery_lists_become_true(self):
        battery = dict((pid, payload) for pid, payload, _ in m.probe_battery({"rows": [1]}, {"empty": "A", "verdict": "B"}))
        self.assertEqual(battery["flags_for_data"], {"rows": True})
        self.assertEqual(battery["lists_emptied"], {"rows": []})

    def test_battery_marks_identical_probe(self):
        rows = m.probe_battery({"a": None}, {"empty": "A", "verdict": "B"})
        marked = {pid for pid, _, exp in rows if exp == m.PROBE_INAPPLICABLE}
        self.assertEqual(marked, {"lists_emptied"})

    def test_injections_exact(self):
        for inj in INJECTIONS:
            with self.subTest(inj["name"]):
                self.assertEqual(list(inj["run"]()), [inj["code"]])

    def test_wave_d_census_passes(self):
        report = m.run_census([ROOT / t for t in m.WAVE_D_TARGETS], ROOT / "tests", tag="selftest")
        self.assertEqual(report["refusals"], [])
        by_script = {r["script"]: r for r in report["targets"]}
        self.assertIn("probe_battery", by_script["check_claim_scope_receipts.py"])

    def test_inventory_lists_scripts_without_registry(self):
        inv = m.inventory(ROOT / "scripts")
        self.assertIn("check_primitive_difference.py", inv["without_registry"])
        for t in m.WAVE_D_TARGETS:
            self.assertIn(Path(t).name, inv["with_registry"])


if __name__ == "__main__":
    unittest.main()

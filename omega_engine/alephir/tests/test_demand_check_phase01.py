"""Phase 01 (TARGET 001, defect D4): finite demand checker soundness.

AuthorityEffect: None.

Live CLI tests against the compiled ``aleph-demand-check`` executable
(``lake build aleph-demand-check`` in ``fm/lean``).  Set
``ALEPH_DEMAND_CHECK_BIN`` to test another binary (used to record the
pre-repair behaviour).  The exhaustive oracle below is an independent
Python implementation over set partitions; it shares no code with the
Lean checker or with ``aleph_ir.domain.refine``.

Run:  python3 -m unittest tests.test_demand_check_phase01 -v
"""
from __future__ import annotations

import itertools
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure import lean_demand_checker  # noqa: E402


def _binary():
    override = os.environ.get("ALEPH_DEMAND_CHECK_BIN")
    if override:
        return Path(override)
    return lean_demand_checker.default_native_lean_binary()


def run(payload):
    raw = payload if isinstance(payload, (bytes, str)) else json.dumps(payload)
    if isinstance(raw, str):
        raw = raw.encode("utf-8")
    proc = subprocess.run([str(_binary())], input=raw, capture_output=True,
                          timeout=30, check=False)
    return proc.returncode, json.loads(proc.stdout.decode("utf-8").strip())


def instance(report, demands=(), transitions=(), carrier=None):
    n = len(report)
    return {
        "carrier": list(range(n)) if carrier is None else carrier,
        "report": list(report),
        "demands": [{"name": f"d{k}", "values": list(v)}
                    for k, v in enumerate(demands)],
        "transitions": [{"name": f"t{k}", "map": list(t)}
                        for k, t in enumerate(transitions)],
    }


# --- independent exhaustive oracle -------------------------------------

def set_partitions(n):
    """All set partitions of range(n) as block-label tuples (restricted growth)."""
    def grow(prefix, top):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for b in range(top + 2):
            yield from grow(prefix + [b], max(top, b))
    if n == 0:
        yield ()
        return
    yield from grow([0], 0)


def oracle(report, demands, transitions):
    n = len(report)
    same = [[report[i] == report[j] for j in range(n)] for i in range(n)]
    for d in demands:
        for i, j in itertools.product(range(n), repeat=2):
            if same[i][j] and d[i] != d[j]:
                return "obstructed", None
    for t in transitions:
        for i, j in itertools.product(range(n), repeat=2):
            if same[i][j] and report[t[i]] != report[t[j]]:
                return "obstructed", coarsest(report, transitions)
    return "accepted", coarsest(report, transitions)


def coarsest(report, transitions):
    """Fewest-block partition refining report and stable under transitions."""
    n = len(report)
    best = None
    for labels in set_partitions(n):
        refines = all(report[i] == report[j]
                      for i, j in itertools.product(range(n), repeat=2)
                      if labels[i] == labels[j])
        stable = all(labels[t[i]] == labels[t[j]]
                     for t in transitions
                     for i, j in itertools.product(range(n), repeat=2)
                     if labels[i] == labels[j])
        if refines and stable:
            size = len(set(labels))
            if best is None or size < len(set(best)):
                best = labels
    return best


def same_relation(a, b):
    n = len(a)
    return all((a[i] == a[j]) == (b[i] == b[j])
               for i, j in itertools.product(range(n), repeat=2))


# Proved acceptance, checked partition, unproved minimality (review F05).
PARTITION_CONTRACT = {
    "refines_report": True,
    "stable_under_transitions": True,
    "checked_by": "checkPartition (checkPartition_iff)",
    "coarsest": "not-proved",
}


@unittest.skipUnless(_binary() is not None and _binary().is_file(),
                     "aleph-demand-check binary not built")
class TestDemandCheckPhase01(unittest.TestCase):
    def assertRefused(self, payload, code):
        rc, out = run(payload)
        self.assertEqual(rc, 11, out)
        self.assertEqual(out["outcome"], "refused", out)
        self.assertEqual(out["payload"]["code"], code, out)

    # Structured signatures ------------------------------------------------

    def test_review_counterexample_a_ab(self):
        rc, out = run(instance(["a", "a|b"], transitions=[[1, 0]]))
        self.assertEqual((rc, out["outcome"]), (0, "accepted"))
        self.assertEqual(out["payload"]["stable_classes"], 2)

    def test_colliding_concatenation_keeps_distinct_reports(self):
        # Pre-repair: "str:s" + "|" + "str:s|str:s" equals
        # "str:s|str:s" + "|" + "str:s", so the two carriers merged.
        rc, out = run(instance(["s", "s|str:s"], transitions=[[1, 0]]))
        self.assertEqual((rc, out["outcome"]), (0, "accepted"), out)
        self.assertEqual(out["payload"]["stable_classes"], 2, out)
        part = out["payload"]["partition"]
        self.assertNotEqual(part[0], part[1], out)

    def test_delimiter_and_empty_labels(self):
        for labels in (["", "|", "||", "a|"], ["|a", "a|", "", "a"],
                       ["c0", "c1", "c0|c1", ""]):
            with self.subTest(labels=labels):
                n = len(labels)
                rot = [(i + 1) % n for i in range(n)]
                rc, out = run(instance(labels, transitions=[rot]))
                self.assertEqual(rc, 0, out)
                self.assertEqual(out["payload"]["stable_classes"], n, out)

    def test_partition_carries_no_minimality_authority(self):
        rc, out = run(instance(["a", "a", "b"], transitions=[[1, 0, 2]]))
        self.assertEqual(rc, 0, out)
        contract = out["payload"]["partition_contract"]
        self.assertEqual(contract, PARTITION_CONTRACT)
        rc, out = run(instance(["a", "a", "b"], transitions=[[0, 2, 1]]))
        self.assertEqual(rc, 10, out)
        self.assertEqual(out["payload"]["partition_contract"],
                         PARTITION_CONTRACT)

    # Fail-closed input contract ----------------------------------------------

    def test_malformed_and_missing_fields_refused(self):
        ok = instance(["x", "x"])
        cases = [
            ({**ok, "demands": {"bad": 1}}, "malformed-demands"),
            ({**ok, "transitions": "oops"}, "malformed-transitions"),
            ({k: v for k, v in ok.items() if k != "demands"},
             "missing-demands"),
            ({k: v for k, v in ok.items() if k != "transitions"},
             "missing-transitions"),
            ({**ok, "carrier": [0, 0]}, "duplicate-carrier"),
            ({**ok, "carrier": [{"a": 1}, {"a": 1}]}, "duplicate-carrier"),
            ({**ok, "demands": [5]}, "malformed-demand"),
            ({**ok, "demands": [{"values": ["a", "b"]}]}, "malformed-demand"),
            ({**ok, "demands": [{"name": "d"}]}, "malformed-demand"),
            ({**ok, "demands": [{"name": "d", "values": "ab"}]},
             "malformed-demand"),
            ({**ok, "demands": [{"name": "d", "values": [1]}]},
             "length-mismatch"),
            ({**ok, "demands": [{"name": "d", "values": [1, 1]},
                                {"name": "d", "values": [1, 1]}]},
             "duplicate-demand-name"),
            ({**ok, "transitions": [7]}, "malformed-transition"),
            ({**ok, "transitions": [{"map": [0, 1]}]}, "malformed-transition"),
            ({**ok, "transitions": [{"name": "t", "map": [0, -1]}]},
             "malformed-transition"),
            ({**ok, "transitions": [{"name": "t", "map": [0]}]},
             "length-mismatch"),
            ({**ok, "transitions": [{"name": "t", "map": [0, 2]}]},
             "transition-out-of-bounds"),
            ({**ok, "report": ["x"]}, "length-mismatch"),
            ({**ok, "extra": 1}, "unknown-field"),
            ([1, 2], "malformed-json"),
        ]
        for payload, code in cases:
            with self.subTest(code=code, payload=payload):
                self.assertRefused(payload, code)
        self.assertRefused(b"{not json", "malformed-json")

    def test_explicit_empty_sets_are_valid(self):
        rc, out = run(instance(["x", "y"]))
        self.assertEqual((rc, out["outcome"]), (0, "accepted"))
        self.assertEqual(out["payload"]["demands_checked"], 0)
        rc, out = run(instance([]))
        self.assertEqual((rc, out["outcome"]), (0, "accepted"))

    def test_nonempty_demands_preserved_and_lost(self):
        rc, out = run(instance(["A", "A", "B"], demands=[[0, 0, 1]]))
        self.assertEqual((rc, out["outcome"]), (0, "accepted"))
        rc, out = run(instance(["A", "A", "B"], demands=[[0, 1, 1]]))
        self.assertEqual((rc, out["outcome"]), (10, "obstructed"))
        self.assertEqual(out["payload"]["kind"], "demand-obstruction")
        self.assertEqual((out["payload"]["left_index"],
                          out["payload"]["right_index"]), (0, 1))

    # Exhaustive comparison with the independent oracle ----------------------

    def test_exhaustive_small_systems_match_oracle(self):
        # "s" and "s|str:s" collide under the pre-repair "|"-joined keys.
        labels = ["s", "s|str:s", "|"]
        checked = 0
        for n in range(0, 4):
            maps = list(itertools.product(range(n), repeat=n))
            demand_set = ({tuple([0] * n), tuple([1] + [0] * (n - 1))}
                          if n else {()})
            for report in itertools.product(labels, repeat=n):
                for demand in sorted(demand_set):
                    for t in maps:
                        demands = [list(demand)]
                        transitions = [list(t)]
                        want, want_part = oracle(list(report), demands,
                                                 transitions)
                        rc, out = run(instance(report, demands, transitions))
                        self.assertEqual(out["outcome"], want,
                                         (report, demand, t, out))
                        self.assertEqual(rc, 0 if want == "accepted" else 10)
                        payload = out["payload"]
                        got = payload.get("partition",
                                          payload.get("refined_partition"))
                        if want_part is not None and got is not None:
                            self.assertTrue(same_relation(got, want_part),
                                            (report, t, got, want_part))
                        if got is not None:
                            self.assertEqual(payload["partition_contract"],
                                             PARTITION_CONTRACT, out)
                        checked += 1
        self.assertGreater(checked, 1500)

    def test_two_transition_refinement_matches_oracle(self):
        labels = ["p", "p|q"]
        for report in itertools.product(labels, repeat=3):
            for t1 in itertools.product(range(3), repeat=3):
                for t2 in ([0, 1, 2], [1, 2, 0]):
                    transitions = [list(t1), t2]
                    want, want_part = oracle(list(report), [], transitions)
                    rc, out = run(instance(report, (), transitions))
                    self.assertEqual(out["outcome"], want)
                    if want == "accepted":
                        self.assertTrue(same_relation(
                            out["payload"]["partition"], want_part))


if __name__ == "__main__":
    unittest.main()

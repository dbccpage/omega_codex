#!/usr/bin/env python3
"""Tests for MUSE-IR-004 CP2: exhaustive tiny systems vs brute-force
coarsest-stable-partition enumeration, mutation rejection, invalid-input
rejection, budget exhaustion, and held-out-ready fixtures.

Run: python3 test_cp2.py   (prints counts and elapsed integer ms)
Pure stdlib, exact, no floats (timing in integer nanoseconds).
"""
import copy
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
from aleph_ir.distinctions import quotient  # noqa: E402
from aleph_ir.distinctions import quotient_checker as checker

BUDGET = 100000
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def make_system(states, readout, ops):
    """ops: list of (name, applicability, transitions dict)."""
    return {
        "schema_version": 1,
        "kind": "finite_system",
        "states": list(states),
        "readouts": {"obs": {"values": dict(readout),
                             "equality": "exact_json_scalar"}},
        "operations": [
            {"name": name, "applicability": app,
             "transitions": dict(trans),
             "refusal_semantics": ("none_total" if app == "total"
                                   else "missing_transition_is_refusal")}
            for name, app, trans in ops],
    }


# ------------------------------------------------- brute-force oracle ---

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def is_stable(system, partition):
    block_of = {}
    for i, block in enumerate(partition):
        for s in block:
            block_of[s] = i
    for block in partition:
        readouts = {json.dumps([system["readouts"][r]["values"][s]
                                for r in sorted(system["readouts"])],
                               sort_keys=True) for s in block}
        if len(readouts) != 1:
            return False
        for op in system["operations"]:
            outcomes = set()
            for s in block:
                dst = op["transitions"].get(s)
                outcomes.add(None if dst is None else block_of[dst])
            if len(outcomes) != 1:
                return False
    return True


def brute_force_coarsest(system):
    stable = []
    for part in set_partitions(system["states"]):
        canon = sorted([sorted(b) for b in part])
        if is_stable(system, canon):
            stable.append(canon)
    check(len(stable) > 0, "brute force found no stable partition")
    # coarsest = fewest blocks; verify it is unique and every stable
    # partition refines it
    fewest = min(len(p) for p in stable)
    coarsest = [p for p in stable if len(p) == fewest]
    check(len(coarsest) == 1, "coarsest stable partition not unique")
    target = coarsest[0]
    for part in stable:
        for block in part:
            check(any(set(block) <= set(t) for t in target),
                  "stable partition does not refine the coarsest")
    return target


def solve_and_verify(system, label):
    receipt = quotient.solve(system, BUDGET)
    check(receipt["status"] == "SUCCESS", label + ": solver not SUCCESS")
    verdict = checker.check_receipt(system, receipt)
    check(verdict["status"] == "ACCEPTED", label + ": checker rejected")
    return receipt


def expect_reject(system, receipt, label):
    try:
        checker.check_receipt(system, receipt)
    except checker.Reject:
        check(True, label)
        return
    check(False, label + ": checker ACCEPTED a mutated receipt")


def expect_invalid(system, label):
    try:
        quotient.solve(system, BUDGET)
    except quotient.InvalidInput:
        check(True, label)
        return
    check(False, label + ": solver accepted invalid input")


# ------------------------------------------------------------ exhaustive ---

def exhaustive_total():
    count = 0
    for n in (1, 2, 3):
        states = ["s" + str(i) for i in range(n)]
        for targets in itertools.product(states, repeat=n):
            trans = dict(zip(states, targets))
            for readout_vals in itertools.product((0, 1), repeat=n):
                readout = dict(zip(states, readout_vals))
                system = make_system(states, readout,
                                     [("f", "total", trans)])
                receipt = solve_and_verify(system, "exhaustive n=" + str(n))
                expected = brute_force_coarsest(system)
                check(receipt["blocks"] == expected,
                      "partition mismatch vs brute force: " +
                      json.dumps(system, sort_keys=True))
                count += 1
    return count


def sampled_n4(sample_size=256, seed=20261213):
    rng = random.Random(seed)
    states = ["s0", "s1", "s2", "s3"]
    count = 0
    for _ in range(sample_size):
        trans = {s: rng.choice(states) for s in states}
        readout = {s: rng.choice((0, 1)) for s in states}
        system = make_system(states, readout, [("f", "total", trans)])
        receipt = solve_and_verify(system, "sample n=4")
        check(receipt["blocks"] == brute_force_coarsest(system),
              "n=4 sample partition mismatch vs brute force")
        count += 1
    return count


def exhaustive_partial_n2():
    """All 1-op partial systems on 2 states (each source: refuse or go to
    s0/s1), readout 2 values: exercises refusal congruence vs brute force."""
    states = ["s0", "s1"]
    options = [None, "s0", "s1"]
    count = 0
    for choices in itertools.product(options, repeat=2):
        trans = {s: c for s, c in zip(states, choices) if c is not None}
        for readout_vals in itertools.product((0, 1), repeat=2):
            readout = dict(zip(states, readout_vals))
            system = make_system(states, readout,
                                 [("f", "partial", trans)])
            receipt = solve_and_verify(system, "partial n=2")
            check(receipt["blocks"] == brute_force_coarsest(system),
                  "partial partition mismatch vs brute force")
            count += 1
    return count


def two_op_sample(sample_size=128, seed=424242):
    """Seeded 2-op systems (one total, one partial), n=4: lexicographic
    tie-break + refusal witnesses under the checker."""
    rng = random.Random(seed)
    states = ["s0", "s1", "s2", "s3"]
    count = 0
    for _ in range(sample_size):
        total = {s: rng.choice(states) for s in states}
        partial = {s: rng.choice(states) for s in states
                   if rng.choice((0, 1)) == 1}
        readout = {s: rng.choice((0, 1)) for s in states}
        system = make_system(states, readout,
                             [("a_op", "total", total),
                              ("b_op", "partial", partial)])
        receipt = solve_and_verify(system, "two-op sample")
        check(receipt["blocks"] == brute_force_coarsest(system),
              "two-op partition mismatch vs brute force")
        count += 1
    return count


# -------------------------------------------------------------- mutations ---

def base_system():
    return make_system(
        ["a", "a2", "b", "c"],
        {"a": 0, "a2": 0, "b": 0, "c": 1},
        [("f", "total", {"a": "b", "a2": "b", "b": "c", "c": "c"}),
         ("g", "partial", {"b": "a"})])


def mutations():
    system = base_system()
    receipt = solve_and_verify(system, "mutation base")
    check(receipt["blocks"] == [["a", "a2"], ["b"], ["c"]],
          "base blocks unexpected: " + repr(receipt["blocks"]))

    # 1. altered input (receipt no longer matches digest)
    altered = copy.deepcopy(system)
    altered["operations"][0]["transitions"]["a"] = "c"
    expect_reject(altered, receipt, "altered input")
    altered2 = copy.deepcopy(system)
    altered2["readouts"]["obs"]["values"]["b"] = 1
    expect_reject(altered2, receipt, "altered readout input")

    # 2. false endpoint
    bad = copy.deepcopy(receipt)
    w = bad["distinguishing_witnesses"][0]
    w["endpoint_a"] = {"outcome": "state", "state": "c",
                       "readouts": {"obs": 1}}
    if w["endpoint_a"] == receipt["distinguishing_witnesses"][0]["endpoint_a"]:
        w["endpoint_a"] = {"outcome": "refusal", "refused_op": "g",
                           "at_step": 1}
    expect_reject(system, bad, "false endpoint")

    # 3. missing block (drop a block and its aligned rows/witnesses stay)
    bad = copy.deepcopy(receipt)
    bad["blocks"] = bad["blocks"][:-1]
    expect_reject(system, bad, "missing block")
    bad = copy.deepcopy(receipt)
    bad["blocks"][0] = ["a"]  # state a2 now uncovered
    expect_reject(system, bad, "missing state coverage")

    # 4. over-refined partition: split the equivalent pair {a, a2}; image
    # rows and witnesses rebuilt consistently except that the {a}/{a2}
    # witness cannot distinguish (checker must catch the witness failure)
    bad = copy.deepcopy(receipt)
    bad["blocks"] = [["a"], ["a2"], ["b"], ["c"]]
    bad["block_readouts"] = [{"obs": 0}, {"obs": 0}, {"obs": 0}, {"obs": 1}]
    bad["block_transitions"] = [
        {"f": 2, "g": None}, {"f": 2, "g": None},
        {"f": 3, "g": 0}, {"f": 3, "g": None}]
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    bad["distinguishing_witnesses"] = []
    for i, j in pairs:
        sa, sb = bad["blocks"][i][0], bad["blocks"][j][0]
        seq = ["f"]  # plausible-looking claim for every pair
        bad["distinguishing_witnesses"].append({
            "block_a": i, "block_b": j, "state_a": sa, "state_b": sb,
            "sequence": seq,
            "endpoint_a": quotient.simulate(
                quotient.validate_system(system), sa, seq),
            "endpoint_b": quotient.simulate(
                quotient.validate_system(system), sb, seq)})
    bad["refinement_log"] = copy.deepcopy(receipt["refinement_log"])
    expect_reject(system, bad, "over-refined partition")

    # 5. invalid op in witness
    bad = copy.deepcopy(receipt)
    bad["distinguishing_witnesses"][0]["sequence"] = ["no_such_op"]
    expect_reject(system, bad, "invalid op in witness")

    # 6. non-shortest witness (true endpoints, longer than BFS distance)
    bad = copy.deepcopy(receipt)
    target = None
    for w in bad["distinguishing_witnesses"]:
        if len(w["sequence"]) >= 1:
            target = w
            break
    check(target is not None, "need a non-empty witness for lengthening")
    target["sequence"] = target["sequence"] + ["f"]
    sysm = quotient.validate_system(system)
    target["endpoint_a"] = quotient.simulate(sysm, target["state_a"],
                                             target["sequence"])
    target["endpoint_b"] = quotient.simulate(sysm, target["state_b"],
                                             target["sequence"])
    expect_reject(system, bad, "non-shortest witness")

    # 7. missing witness
    bad = copy.deepcopy(receipt)
    bad["distinguishing_witnesses"] = bad["distinguishing_witnesses"][:-1]
    expect_reject(system, bad, "missing witness")

    # 8. tampered refinement log
    bad = copy.deepcopy(receipt)
    bad["refinement_log"][0]["signatures"]["a"][1][0][1] = 1
    expect_reject(system, bad, "tampered refinement log")

    # 9. budget-exhausted receipt presented as a claim
    starved = quotient.solve(system, 1)
    check(starved["status"] == "BUDGET_EXHAUSTED",
          "tiny budget must exhaust, got " + starved["status"])
    check("blocks" not in starved, "exhausted receipt must carry no blocks")
    try:
        checker.check_receipt(system, starved)
        check(False, "checker accepted BUDGET_EXHAUSTED receipt")
    except checker.Reject:
        check(True, "checker rejects BUDGET_EXHAUSTED receipt")


# --------------------------------------------------------- invalid inputs ---

def invalid_inputs():
    good = base_system()

    def variant(mutator, label):
        system = copy.deepcopy(good)
        mutator(system)
        expect_invalid(system, label)
        # checker must reject the same input too
        try:
            checker.check_system(system)
            check(False, label + ": checker accepted invalid input")
        except checker.Reject:
            check(True, label + " (checker)")

    variant(lambda s: s.update(kind="finite_sample"), "sample kind rejected")
    variant(lambda s: s.update(kind="samples"), "samples kind rejected")
    variant(lambda s: s.update(states=[]), "empty carrier rejected")
    variant(lambda s: s.update(states=["a", "a", "b", "c"]),
            "duplicate states rejected")
    variant(lambda s: s.pop("readouts"), "missing field rejected")
    variant(lambda s: s.update(extra=1), "unknown field rejected")
    variant(lambda s: s["readouts"]["obs"]["values"].pop("b"),
            "readout missing a state rejected")
    variant(lambda s: s["readouts"]["obs"].update(equality="approx"),
            "undeclared equality rejected")
    variant(lambda s: s["readouts"]["obs"].pop("equality"),
            "missing equality declaration rejected")
    variant(lambda s: s["operations"][0]["transitions"].update(a="outside"),
            "transition outside carrier rejected")
    variant(lambda s: s["operations"][0]["transitions"].pop("a"),
            "total op missing transition rejected")
    variant(lambda s: s["operations"][1].update(refusal_semantics="unknown"),
            "unspecified refusal semantics rejected")
    variant(lambda s: s["operations"][1].pop("refusal_semantics"),
            "missing refusal semantics rejected")
    variant(lambda s: s["operations"].append(dict(s["operations"][0])),
            "duplicate operation rejected")
    variant(lambda s: s.update(schema_version=2), "schema v2 rejected")
    variant(lambda s: s["readouts"]["obs"]["values"].update(a=[0]),
            "non-scalar readout rejected")
    # float literal in raw JSON text
    try:
        quotient.parse_json_text('{"x": 1.5}')
        check(False, "float literal accepted by parser")
    except quotient.InvalidInput:
        check(True, "float literal rejected at parse")
    try:
        checker.load_json('{"x": 1, "x": 2}', "input")
        check(False, "duplicate key accepted by checker parser")
    except checker.Reject:
        check(True, "duplicate JSON key rejected at parse")


# ---------------------------------------------------------------- fixtures ---

def fixtures():
    results = {}
    for name in ("dts_len2", "redundant"):
        with open(os.path.join(HERE, "fixtures", name + ".json"),
                  encoding="utf-8") as fh:
            system = json.load(fh)
        receipt = solve_and_verify(system, "fixture " + name)
        with open(os.path.join(HERE, "fixtures", name + ".receipt.json"),
                  encoding="utf-8") as fh:
            stored = json.load(fh)
        check(stored == receipt,
              "stored fixture receipt differs from fresh solve: " + name)
        results[name] = receipt
    # dts_len2: a and b need a distinguishing word of length >= 2, and the
    # shortest such word is exactly ["f", "f"] (a -f-> a1 -f-> good[1],
    # b -f-> b1 -f-> bad[0]; after one f both readouts are still 0)
    receipt = results["dts_len2"]
    pair = [w for w in receipt["distinguishing_witnesses"]
            if {w["state_a"], w["state_b"]} == {"a", "b"}]
    check(len(pair) == 1 and pair[0]["sequence"] == ["f", "f"],
          "a/b distinguishing word must be [f, f], got " + repr(pair))
    check(all(len(w["sequence"]) >= 1
              for w in receipt["distinguishing_witnesses"]
              if w["endpoint_a"].get("readouts") ==
              w["endpoint_b"].get("readouts")),
          "sanity: equal-readout endpoints need a non-empty word")
    # redundant: copies collapse
    check(results["redundant"]["blocks"] ==
          [["a", "a_copy"], ["b", "b_copy"], ["sink"]],
          "redundant blocks unexpected: " +
          repr(results["redundant"]["blocks"]))


def edge_cases():
    # no operations: quotient is exactly the readout partition
    system = make_system(["a", "b", "c"], {"a": 0, "b": 0, "c": 1}, [])
    receipt = solve_and_verify(system, "zero ops")
    check(receipt["blocks"] == [["a", "b"], ["c"]], "zero-op blocks")
    # empty-domain partial op refuses everywhere, distinguishes nothing
    system = make_system(["a", "b"], {"a": 0, "b": 0},
                         [("never", "partial", {})])
    receipt = solve_and_verify(system, "empty-domain partial")
    check(receipt["blocks"] == [["a", "b"]] and
          receipt["block_transitions"] == [{"never": None}],
          "empty-domain partial must collapse with refusal image")
    # exact scalar equality: integer 1 and boolean true are different
    system = make_system(["a", "b"], {"a": 1, "b": True}, [])
    receipt = solve_and_verify(system, "1 vs true")
    check(receipt["blocks"] == [["a"], ["b"]], "1 must differ from true")
    # lexicographic tie-break: both ops distinguish in one step, the
    # lexicographically smaller op name must win regardless of input order
    system = make_system(
        ["a", "b", "hi", "lo"], {"a": 0, "b": 0, "hi": 1, "lo": 0},
        [("z_op", "total", {"a": "hi", "b": "lo", "hi": "hi", "lo": "lo"}),
         ("a_op", "total", {"a": "hi", "b": "lo", "hi": "hi", "lo": "lo"})])
    receipt = solve_and_verify(system, "lex tie-break")
    pair = [w for w in receipt["distinguishing_witnesses"]
            if {w["state_a"], w["state_b"]} == {"a", "b"}]
    check(pair and pair[0]["sequence"] == ["a_op"],
          "tie-break must pick a_op, got " + repr(pair))
    # refusal distinguishes: a refuses g, b does not, same readout
    system = make_system(["a", "b"], {"a": 0, "b": 0},
                         [("g", "partial", {"b": "b"})])
    receipt = solve_and_verify(system, "refusal distinguishes")
    w = receipt["distinguishing_witnesses"][0]
    check(w["sequence"] == ["g"] and
          w["endpoint_a"]["outcome"] == "refusal" and
          w["endpoint_b"]["outcome"] == "state",
          "refusal witness malformed: " + repr(w))


def cli_roundtrip():
    inp = os.path.join(HERE, "fixtures", "redundant.json")
    out = os.path.join(HERE, "fixtures", ".tmp_receipt.json")
    try:
        proc = subprocess.run(
            [sys.executable, str(Path(quotient.__file__)), inp, out,
             "--budget", "100000"], capture_output=True, text=True)
        check(proc.returncode == 0, "CLI solver exit " + str(proc.returncode))
        proc = subprocess.run(
            [sys.executable, str(Path(checker.__file__)), inp, out],
            capture_output=True, text=True)
        check(proc.returncode == 0 and "ACCEPTED" in proc.stdout,
              "CLI checker must accept: " + proc.stdout + proc.stderr)
        proc = subprocess.run(
            [sys.executable, str(Path(quotient.__file__)), inp, out,
             "--budget", "1"], capture_output=True, text=True)
        check(proc.returncode == 3, "CLI budget exit must be 3")
        proc = subprocess.run(
            [sys.executable, str(Path(checker.__file__)), inp, out],
            capture_output=True, text=True)
        check(proc.returncode == 2, "CLI checker must reject exhausted")
        proc = subprocess.run(
            [sys.executable, str(Path(quotient.__file__)), inp, out],
            capture_output=True, text=True)
        check(proc.returncode == 1, "CLI without --budget must be usage error")
    finally:
        if os.path.exists(out):
            os.remove(out)


def main():
    start_ns = time.monotonic_ns()
    counts = {}
    counts["exhaustive_total_n<=3"] = exhaustive_total()
    counts["sampled_n4"] = sampled_n4()
    counts["exhaustive_partial_n2"] = exhaustive_partial_n2()
    counts["two_op_sample_n4"] = two_op_sample()
    mutations()
    invalid_inputs()
    edge_cases()
    fixtures()
    cli_roundtrip()
    elapsed_ms = (time.monotonic_ns() - start_ns) // 1000000
    print(json.dumps({"status": "ALL_TESTS_PASSED", "systems": counts,
                      "total_systems_compared": sum(counts.values()),
                      "assertions": CHECKS, "elapsed_ms": elapsed_ms},
                     sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

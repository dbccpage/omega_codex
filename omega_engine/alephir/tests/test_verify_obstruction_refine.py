"""Tests for verify / obstruction / refine (MUSE-IR-001 slice 4).

Run:  python3 -m unittest tests.test_verify_obstruction_refine -v
  or: python3 tests/test_verify_obstruction_refine.py
Lean tests use the 4.35.0 toolchain (labelled toolchain-upgraded) and a
synthetic module compiled to an .olean in a temp dir; they skip only if no
Lean binary exists at all.
"""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.domain.obstruction import (  # noqa: E402
    exhaustive_function_check, find_obstructions, llr_append_example,
    partition_word)
from aleph_ir.domain.refine import (  # noqa: E402
    distinguishing_word, is_stable, llr_append_refinement, refine_endomorphisms,
    refine_partition, refines, require_split)
from aleph_ir.infrastructure.verify_common import CandidatePair, CheckSpec, LeanEnv  # noqa: E402
from aleph_ir.infrastructure.verify_names import validate_name
from aleph_ir.infrastructure.verify_replay import verify_pairs

SYNTHETIC = """
namespace Synth
def P (x : Nat) : Prop := x = x
def Q (x : Nat) : Prop := x = x
def R (x : Nat) : Prop := Q x
def S (x : Nat) : Prop := x = 0
def T (x : Nat) : Prop := 0 = x
theorem s_iff_t : ∀ x, S x ↔ T x := fun x => eq_comm
universe u
def U (x : Type u) : Prop := True
def V (x : Type u) : Prop := True
end Synth
"""


def lean_available():
    env = LeanEnv()
    try:
        return Path(env.resolved_lean()).exists()
    except RuntimeError:
        return False


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestVerifyHarness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        (root / "Synthetic.lean").write_text(SYNTHETIC)
        lean = LeanEnv().resolved_lean()
        proc = subprocess.run(
            [lean, "-o", "Synthetic.olean", "Synthetic.lean"], cwd=root,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 0, proc.stdout
        cls.workdir = root / "checks"
        cls.env = LeanEnv(imports=("Synthetic",), lean_path=(str(root),),
                          workdir=cls.workdir)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def verify(self, pairs):
        return verify_pairs(pairs, env=self.env)

    def test_equal_defs_exact_structural(self):
        result = self.verify([CandidatePair("Synth.P", "Synth.Q", same_body=True)])
        row = result.rows[0]
        self.assertEqual(row["class"], "exact-structural")
        self.assertEqual(row["axioms"], [])
        self.assertIn(":= rfl", row["proof"])
        self.assertTrue(row["owner"].startswith("AlephIRCheck.check"))
        for field_name in ("left", "right", "class", "proof", "owner",
                           "axioms", "toolchain", "env_digest"):
            self.assertIn(field_name, row)
        actual_version = subprocess.check_output(
            [self.env.resolved_lean(), "--version"], text=True).strip().splitlines()[0]
        self.assertTrue(row["toolchain"].startswith(actual_version), row["toolchain"])
        if "4.33.0" in actual_version:
            self.assertIn("toolchain-matched", row["toolchain"])
        else:
            self.assertIn("toolchain-upgraded", row["toolchain"])
        self.assertEqual(len(row["env_digest"]), 64)

    def test_wrapper_kernel_definitional_different_body(self):
        result = self.verify([CandidatePair("Synth.P", "Synth.R", same_body=False)])
        row = result.rows[0]
        self.assertEqual(row["class"], "kernel-definitional")
        self.assertEqual(row["axioms"], [])

    def test_false_same_body_hint_does_not_claim_structural_identity(self):
        row = self.verify([CandidatePair("Synth.P", "Synth.R", same_body=True)]).rows[0]
        self.assertEqual(row["class"], "kernel-definitional")
        self.assertTrue(row["edge_promoted"])

    def test_matching_exported_bodies_override_missing_hint(self):
        row = self.verify([CandidatePair("Synth.P", "Synth.Q", same_body=False)]).rows[0]
        self.assertEqual(row["class"], "exact-structural")

    def test_separated_predicates_rfl_failure_is_unresolved_not_inequivalent(self):
        result = self.verify([CandidatePair("Synth.P", "Synth.S", same_body=False)])
        row = result.rows[0]
        self.assertEqual(row["class"], "unresolved")
        self.assertIsNone(row["proof"])
        self.assertIsNone(row["owner"])
        self.assertIn("not inequivalence", row["note"])
        self.assertEqual(row["attempts"][0]["status"], "failed")

    def test_separating_instance_after_failed_rfl(self):
        pair = CandidatePair("Synth.P", "Synth.S", checks=(
            CheckSpec(kind="rfl"),
            CheckSpec(kind="separating",
                      statement="Synth.P 1 ∧ ¬ Synth.S 1",
                      proof_term="⟨rfl, Nat.one_ne_zero⟩"),
        ))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "verified-separating-counterexample")
        self.assertEqual([a["status"] for a in row["attempts"]],
                         ["failed", "proved"])

    def test_iff_with_supplied_owner_proof(self):
        pair = CandidatePair("Synth.S", "Synth.T", checks=(CheckSpec(
            kind="iff", statement="∀ x, Synth.S x ↔ Synth.T x",
            proof_term="Synth.s_iff_t", owner="Synth.s_iff_t"),))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "proved-logical-iff")
        self.assertEqual(row["owner"], "Synth.s_iff_t")
        self.assertIn("Synth.s_iff_t", row["proof"])

    def test_axiom_capture_classical_choice(self):
        pair = CandidatePair("Synth.P", "Synth.Q", checks=(CheckSpec(
            kind="propositional",
            statement="∃ n, Synth.P n ∧ Synth.Q n",
            proof_term="⟨Classical.choice ⟨0⟩, rfl, rfl⟩"),))
        row = self.verify([pair]).rows[0]
        # Slice B contract: ∃ n, P n ∧ Q n is not an Eq/Iff between the
        # declarations, so the proved statement does not promote the
        # edge; it is kernel-checked-statement evidence only.  Axiom
        # capture is unchanged.
        self.assertEqual(row["class"], "kernel-checked-statement")
        self.assertFalse(row["edge_promoted"])
        self.assertEqual(row["axioms"], ["Classical.choice"])

    def test_conditional_records_hypotheses(self):
        pair = CandidatePair("Synth.P", "Synth.Q", checks=(CheckSpec(
            kind="conditional", statement="0 = 0 → Synth.P 0 ∧ Synth.Q 0",
            proof_term="fun _ => ⟨rfl, rfl⟩", hypotheses=("0 = 0",)),))
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "conditional")
        self.assertEqual(row["hypotheses"], ["0 = 0"])

    def test_explicit_universe_parameters(self):
        pair = CandidatePair("Synth.U", "Synth.V", universe_count=1,
                             same_body=True)
        row = self.verify([pair]).rows[0]
        self.assertEqual(row["class"], "exact-structural")
        self.assertIn("@Synth.U.{u}", row["proof"])
        self.assertIn("@Synth.V.{u}", row["proof"])

    def test_batch_attribution_and_counts(self):
        pairs = [
            CandidatePair("Synth.P", "Synth.Q", same_body=True),
            CandidatePair("Synth.P", "Synth.S"),
            CandidatePair("Synth.P", "Synth.R", same_body=False),
            CandidatePair("Synth.S", "Synth.T"),
        ]
        result = self.verify(pairs)
        self.assertEqual([r["class"] for r in result.rows],
                         ["exact-structural", "unresolved",
                          "kernel-definitional", "unresolved"])
        self.assertEqual(result.counts["unresolved"], 2)
        # Clean recompile artifacts exist for replay.
        self.assertTrue((self.workdir / "Trial.lean").exists())
        self.assertTrue((self.workdir / "Checked.lean").exists())
        self.assertIn("#print axioms", (self.workdir / "Checked.lean").read_text())
        json.loads(result.to_json())  # rows are JSON-serialisable

    def test_env_digest_stable_and_bound_to_imports(self):
        pair = [CandidatePair("Synth.P", "Synth.Q", same_body=True)]
        first = self.verify(pair).env_digest
        second = self.verify(pair).env_digest
        self.assertEqual(first, second)

    def test_unsafe_names_and_admissions_rejected(self):
        for bad in ("Synth.P; #print axioms", "Synth..P", "theorem", "9P",
                    "Synth.P\ntheorem evil : True := trivial", ""):
            with self.assertRaises(ValueError, msg=bad):
                validate_name(bad)
        with self.assertRaises(ValueError):
            self.verify([CandidatePair("Synth.P", "Synth.Q", checks=(
                CheckSpec(kind="iff",
                          statement="∀ x, Synth.P x ↔ Synth.Q x",
                          proof_term="by sorry"),))])
        # Slice B contract: "True ↔ True" labelled iff is no longer a
        # validation error; shape classification demotes it to
        # kernel-checked-statement (see test_remediation_slice_b.py).
        with self.assertRaises(ValueError):  # conditional without hypotheses
            self.verify([CandidatePair("Synth.P", "Synth.Q", checks=(
                CheckSpec(kind="conditional",
                          statement="Synth.P 0 ∧ Synth.Q 0",
                          proof_term="⟨rfl, rfl⟩"),))])

    def test_quoted_name_components_accepted(self):
        self.assertEqual(validate_name("Aleph.«0.2.1.3.0.FiniteReportWidth»"),
                         "Aleph.«0.2.1.3.0.FiniteReportWidth»")


class TestObstruction(unittest.TestCase):
    def test_partition_word_llr_values(self):
        self.assertEqual(partition_word([7]), (0,))
        self.assertEqual(partition_word([8]), (0,))
        self.assertEqual(partition_word([7, 7]), (0, 0))
        self.assertEqual(partition_word([8, 7]), (0, 1))

    def test_llr_append_example_no_word_decoder(self):
        example = llr_append_example()
        self.assertTrue(example["merged_by_word"])
        self.assertTrue(example["separated_after_append"])
        decoder = example["append_decoder_on_words_alone"]
        self.assertFalse(decoder["exists"])
        self.assertEqual(decoder["functions_enumerated"], 729)  # 3^(3*2)
        self.assertEqual(decoder["functions_satisfying"], 0)
        witness = example["obstruction"]["counterexamples"][0]["witness"]
        self.assertEqual(witness["x"], [7])
        self.assertEqual(witness["y"], [8])
        self.assertEqual(witness["q_x"], [0, 0])
        self.assertEqual(witness["q_y"], [0, 1])

    def test_joint_intersection_three_way_failure(self):
        lawful = {"a": {1, 2}, "b": {2, 3}, "c": {1, 3}}
        # Pair tests miss it: every pairwise intersection is nonempty.
        for x, y in itertools.combinations("abc", 2):
            self.assertTrue(lawful[x] & lawful[y])
        result = find_obstructions(["a", "b", "c"], {x: 0 for x in "abc"},
                                   lawful_responses=lawful)
        counterexample = result.by_class("lawful-response")
        self.assertIsNotNone(counterexample)
        witness = counterexample["witness"]
        self.assertEqual(witness["witness_members"], ["a", "b", "c"])
        self.assertTrue(witness["pairwise_intersections_nonempty"])
        self.assertEqual(result.scope["enumeration"]["fiber_checks"], 1)

    def test_joint_intersection_minimised_witness(self):
        # d is redundant; the minimal witness drops it.
        lawful = {"a": {1, 2}, "b": {2, 3}, "c": {1, 3}, "d": {1, 2, 3}}
        result = find_obstructions(list("abcd"), {x: 0 for x in "abcd"},
                                   lawful_responses=lawful)
        witness = result.by_class("lawful-response")["witness"]
        self.assertEqual(witness["witness_members"], ["a", "b", "c"])
        self.assertEqual(witness["fiber"], ["a", "b", "c", "d"])

    def test_each_demand_class_first_counterexample(self):
        X = [0, 1, 2, 3]
        report = {0: "r", 1: "r", 2: "s", 3: "s"}
        result = find_obstructions(
            X, report,
            protected={"parity": {x: x % 2 for x in X}},
            reconstruction=("identity", {x: x for x in X}),
            transformations={"inc": {x: (x + 1) % 4 for x in X}},
            composition=("add_mod", lambda a, b: (a + b) % 4),
            comparison=("same_parity", lambda a, b: a % 2 == b % 2))
        classes = {c["demand_class"] for c in result.counterexamples}
        self.assertEqual(classes, {"classification", "protected-observation",
                                   "reconstruction", "transformation",
                                   "composition"})
        for counterexample in result.counterexamples:
            witness = counterexample["witness"]
            self.assertEqual((witness["x"], witness["y"]), (0, 1))
        composition = result.by_class("composition")["witness"]
        self.assertIn("context", composition)
        self.assertEqual(result.scope["enumeration"]["merged_pairs"], 2)
        json.loads(result.to_json())

    def test_passing_search_scope_recorded(self):
        X = [0, 1, 2]
        result = find_obstructions(
            X, {x: x for x in X},  # injective report merges nothing
            protected={"parity": {x: x % 2 for x in X}},
            lawful_responses={x: {0} for x in X})
        self.assertFalse(result.obstructed)
        self.assertEqual(result.scope["enumeration"]["merged_pairs"], 0)
        self.assertIn("only on this enumeration",
                      result.scope["finite_search_scope"])
        self.assertTrue(all(not d["obstructed"]
                            for d in result.demands_checked))

    def test_partial_or_ill_typed_inputs_rejected(self):
        with self.assertRaises(ValueError):  # partial transformation
            find_obstructions([0, 1], {0: 0, 1: 0},
                              transformations={"T": {0: 1}})
        with self.assertRaises(ValueError):  # image outside carrier
            find_obstructions([0, 1], {0: 0, 1: 0},
                              transformations={"T": {0: 1, 1: 7}})
        with self.assertRaises(ValueError):  # duplicate carrier element
            find_obstructions([0, 0], {0: 0})
        with self.assertRaises(ValueError):  # partial report
            find_obstructions([0, 1], {0: 0})

    def test_exhaustive_function_check_cap(self):
        with self.assertRaises(ValueError):
            exhaustive_function_check([((i,), 0) for i in range(30)],
                                      list(range(30)))


def all_partitions(elements):
    if not elements:
        yield []
        return
    first, rest = elements[0], elements[1:]
    for partition in all_partitions(rest):
        for i in range(len(partition)):
            yield partition[:i] + [[first] + partition[i]] + partition[i + 1:]
        yield [[first]] + partition


def brute_force_coarsest(X, initial, transitions):
    """Coarsest stable refinement by enumeration; assert it is unique."""
    candidates = [p for p in all_partitions(X)
                  if refines(p, initial) and is_stable(p, transitions)]
    fewest = min(len(p) for p in candidates)
    coarsest = [p for p in candidates if len(p) == fewest]
    assert len(coarsest) == 1, "coarsest stable refinement must be unique"
    return coarsest[0]


def as_block_set(partition):
    return {frozenset(block) for block in partition}


class TestRefine(unittest.TestCase):
    def test_llr_append_refinement_injective(self):
        X, result = llr_append_refinement()
        self.assertTrue(result.injective)
        self.assertTrue(result.stable)
        self.assertEqual(result.strict_passes, 1)
        self.assertLessEqual(result.strict_passes, result.bound)
        self.assertEqual(len(result.splits), 1)
        split = result.splits[0]
        self.assertEqual(as_block_set([split["parent_block"]]),
                         {frozenset({(7,), (8,)})})
        self.assertEqual(split["distinguishing"][0]["word"], ["append_7"])

    def test_two_transition_example(self):
        X = list(range(6))
        readouts = {"r": {0: "A", 1: "A", 2: "B", 3: "B", 4: "C", 5: "D"}}
        transitions = {
            "f": {0: 4, 1: 5, 2: 2, 3: 3, 4: 4, 5: 5},
            "g": {0: 0, 1: 1, 2: 4, 3: 5, 4: 4, 5: 5},
        }
        result = refine_partition(X, readouts=readouts,
                                  transitions=transitions)
        self.assertTrue(result.injective)
        words = {tuple(d["word"]) for split in result.splits
                 for d in split["distinguishing"]}
        self.assertEqual(words, {("f",), ("g",)})

    def test_distinguishing_word_length_two(self):
        # a, b agree after one f-step; only f;f separates them.
        X = ["a", "b", "a1", "b1", "c", "d"]
        readouts = {"r": {"a": 0, "b": 0, "a1": 0, "b1": 0, "c": 1, "d": 2}}
        transitions = {"f": {"a": "a1", "b": "b1", "a1": "c", "b1": "d",
                             "c": "c", "d": "d"}}
        result = refine_partition(X, readouts=readouts,
                                  transitions=transitions)
        words = [d["word"] for split in result.splits
                 for d in split["distinguishing"]
                 if {d["left_rep"], d["right_rep"]} == {"a", "b"}]
        self.assertIn(["f", "f"], words)

    def test_already_stable_and_readout_only(self):
        X = [0, 1, 2, 3]
        readouts = {"parity": {x: x % 2 for x in X}}
        stable = refine_partition(
            X, readouts=readouts,
            transitions={"add2": {x: (x + 2) % 4 for x in X}})
        self.assertEqual(stable.strict_passes, 0)
        self.assertEqual(as_block_set(stable.partition),
                         {frozenset({0, 2}), frozenset({1, 3})})
        readout_only = refine_partition(X, readouts=readouts, transitions={})
        self.assertEqual(readout_only.strict_passes, 0)
        self.assertEqual(as_block_set(readout_only.partition),
                         as_block_set(stable.partition))
        injective_readout = refine_partition(
            X, readouts={"id": {x: x for x in X}},
            transitions={"inc": {x: (x + 1) % 4 for x in X}})
        self.assertTrue(injective_readout.injective)
        self.assertEqual(injective_readout.bound, 0)

    def test_missing_transition_policy(self):
        X = [0, 1, 2]
        with self.assertRaises(ValueError):
            refine_partition(X, readouts={"r": {x: 0 for x in X}},
                             transitions={"T": {0: 1, 1: 2}})
        filled = refine_partition(
            X, readouts={"r": {x: 0 for x in X}},
            transitions={"T": {0: 1, 1: 2}}, missing_policy="self_loop")
        self.assertEqual(filled.missing_filled, {"T": 1})
        with self.assertRaises(ValueError):  # ill-typed under every policy
            refine_partition(X, readouts={"r": {x: 0 for x in X}},
                             transitions={"T": {0: 1, 1: 2, 2: 9}},
                             missing_policy="self_loop")
        with self.assertRaises(ValueError):
            refine_partition(X, readouts={}, transitions={},
                             missing_policy="guess")

    def test_random_small_instances_vs_brute_force(self):
        rng = random.Random(20261213)
        trials = 150
        for trial in range(trials):
            n = rng.randint(1, 7)
            X = list(range(n))
            readout = {x: rng.randrange(rng.randint(1, 3)) for x in X}
            transitions = {
                f"T{k}": {x: rng.randrange(n) for x in X}
                for k in range(rng.randint(0, 3))}
            result = refine_partition(X, readouts={"r": readout},
                                      transitions=transitions)
            expected = brute_force_coarsest(X, result.initial_partition,
                                            transitions)
            self.assertEqual(as_block_set(result.partition),
                             as_block_set(expected),
                             f"trial {trial}: X={X} readout={readout} "
                             f"transitions={transitions}")
            self.assertLessEqual(result.strict_passes, result.bound)
            self.assertEqual(result.bound, n - len(result.initial_partition))
            # Every recorded distinguishing word really separates.
            initial_index = {x: i for i, block in
                             enumerate(result.initial_partition)
                             for x in block}
            for split in result.splits:
                for d in split["distinguishing"]:
                    self.assertEqual(
                        distinguishing_word(d["left_rep"], d["right_rep"],
                                            transitions, initial_index)[0],
                        d["word"])
                    left, right = d["left_rep"], d["right_rep"]
                    for name in d["word"]:
                        left, right = transitions[name][left], \
                            transitions[name][right]
                    self.assertNotEqual(initial_index[left],
                                        initial_index[right])


class TestEndomorphismRefinement(unittest.TestCase):
    def _reports(self, packet, report):
        self.assertTrue(packet["certificate"]["stable"])
        self.assertTrue(packet["certificate"]["coarse"])
        self.assertEqual(packet["certificate"]["status"], "CHECKED")
        for row in packet["projection"]:
            self.assertEqual(row["report"], report(row["element"]))

    def test_empty_carrier(self):
        packet = refine_endomorphisms([], lambda x: x, [])
        self.assertEqual(packet["partition"], [])
        self.assertEqual(packet["projection"], [])
        self.assertEqual(packet["quotient_transitions"], {})
        self.assertEqual(packet["certificate"]["words"], [])
        self._reports(packet, lambda x: x)

    def test_empty_generators(self):
        carrier = [0, 1, 2]
        report = lambda x: x % 2
        packet = refine_endomorphisms(carrier, report, [])
        self._reports(packet, report)
        self.assertEqual(packet["quotient_transitions"], {})
        self.assertEqual(packet["certificate"]["words"], [])
        self.assertEqual(as_block_set(packet["partition"]),
                         {frozenset({0, 2}), frozenset({1})})

    def test_callables_snapshotted_once_in_carrier_order(self):
        carrier = [0, 1, 2]
        seen_report, seen_step = [], []
        def report(x):
            if x in seen_report:
                self.fail("report evaluated twice")
            seen_report.append(x)
            return x % 2
        def step(x):
            if x in seen_step:
                self.fail("generator evaluated twice")
            seen_step.append(x)
            return (x + 1) % 3
        packet = refine_endomorphisms(carrier, report, [("step", step)])
        self.assertEqual(seen_report, carrier)
        self.assertEqual(seen_step, carrier)
        self.assertEqual(packet["projection"],
                         [{"element": x, "report": x % 2} for x in carrier])
        require_split(packet, 0, 2)
        self.assertTrue(packet["certificate"]["stable"])

    def test_redundant_operation(self):
        carrier = [0, 1]
        report = lambda x: 0
        ident = lambda x: x
        packet = refine_endomorphisms(
            carrier, report, [("t", ident), ("t_copy", ident)])
        self._reports(packet, report)
        self.assertEqual(packet["splits"], [])
        self.assertEqual(len(packet["partition"]), 1)
        self.assertEqual(packet["quotient_transitions"]["t"],
                         [{"block": 0, "successor": 0}])
        self.assertEqual(packet["quotient_transitions"]["t_copy"],
                         [{"block": 0, "successor": 0}])

    def test_two_step_witness(self):
        carrier = ["a", "b", "a1", "b1", "c", "d"]
        report = {"a": 0, "b": 0, "a1": 0, "b1": 0, "c": 1, "d": 2}.__getitem__
        step = {"a": "a1", "b": "b1", "a1": "c", "b1": "d",
                "c": "c", "d": "d"}.__getitem__
        packet = refine_endomorphisms(carrier, report, [("f", step)])
        self._reports(packet, report)
        require_split(packet, "a", "b")
        words = [item["word"] for item in packet["certificate"]["words"]
                 if {item["left"], item["right"]} == {"a", "b"}]
        self.assertTrue(words)
        self.assertTrue(all(len(word) == 2 for word in words))
        for word in words:
            left, right = "a", "b"
            for name in word:
                self.assertEqual(name, "f")
                left, right = step(left), step(right)
            self.assertEqual(report(left), report("c"))
            self.assertNotEqual(report(left), report(right))

    def test_incremental_operation_forces_split(self):
        carrier = [0, 1, 2, 3]
        report = {0: 0, 1: 0, 2: 1, 3: 2}.__getitem__
        stay = lambda x: x
        push = {0: 2, 1: 3, 2: 2, 3: 3}.__getitem__
        held = refine_endomorphisms(carrier, report, [("stay", stay)])
        self._reports(held, report)
        with self.assertRaises(ValueError):
            require_split(held, 0, 1)
        forced = refine_endomorphisms(
            carrier, report, [("stay", stay), ("push", push)])
        self._reports(forced, report)
        require_split(forced, 0, 1)
        words = [tuple(item["word"]) for item in
                 forced["certificate"]["words"]]
        self.assertIn(("push",), words)

    def test_erasing_distinction_breaks_descent(self):
        carrier = ["a", "b", "a1", "b1", "c", "d"]
        report = {"a": 0, "b": 0, "a1": 0, "b1": 0, "c": 1, "d": 2}.__getitem__
        step = {"a": "a1", "b": "b1", "a1": "c", "b1": "d",
                "c": "c", "d": "d"}.__getitem__
        full = refine_endomorphisms(carrier, report, [("f", step)])
        require_split(full, "a", "b")
        erased = refine_endomorphisms(carrier, report, [])
        self._reports(erased, report)
        with self.assertRaises(ValueError):
            require_split(erased, "a", "b")

    def test_append_seven_eight_quantifiers_stay_separate(self):
        from aleph_ir.domain.obstruction import partition_word
        self.assertEqual(partition_word((7,)), partition_word((8,)))
        self.assertNotEqual(partition_word((7, 7)), partition_word((8, 7)))
        pre = [(7,), (8,)]
        post = [(7, 7), (8, 7)]
        carrier = pre + post
        report = partition_word
        def append7(seq):
            return seq + (7,) if len(seq) == 1 else seq
        packet = refine_endomorphisms(
            carrier, report, [("append_7", append7)])
        self._reports(packet, report)
        require_split(packet, (7,), (8,))
        words = [item["word"] for item in packet["certificate"]["words"]
                 if {item["left"], item["right"]} == {(7,), (8,)}]
        self.assertEqual(words, [["append_7"]])
        self.assertEqual(
            packet["certificate"]["quantifier"],
            "declared finite carrier only")
        with self.assertRaises(ValueError):
            refine_endomorphisms(pre, report, [("append_7", lambda seq: seq + (7,))])


if __name__ == "__main__":
    unittest.main(verbosity=2)

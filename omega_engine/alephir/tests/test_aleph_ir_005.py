"""ALEPH IR 005 checks. Expected digests are recomputed here."""
import hashlib
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.compression import (DECLARED_ENCODING_COSTS, compression_account,
                                 node_count)
from aleph_ir.detect import bucket_pairs, eligible_pair_count, record as dfn_record
from aleph_ir.experiments import fixture_report, same_profile_holds
from aleph_ir.export_receipt import build_export_receipt, parse_export_receipts
from aleph_ir.generalize import (RELATION_KINDS, anti_unify,
                                 relation_is_unconditional_symmetric,
                                 substitute, supplied_generator_control)
from aleph_ir.inventory import (DEPENDENCY_FINGERPRINT_VERSION, FingerprintNode,
                                Inventory, decide_artifact_reuse,
                                fingerprint_dependencies)
from aleph_ir.verify import (CandidatePair, CleanRecompileFailure, LeanEnv,
                             VerifyResult, historical_315_replay, verify_pairs)


def _fp(source_digest, children):
    lines = ["dep-fp/v1", source_digest]
    for name, child in sorted(children, key=lambda item: (item[0], item[1])):
        lines.append(f"{name}\t{child}")
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


def _marker(name, status):
    return _fp(f"unresolved:{status}:{name}", [])


def _node(source, edges=(), certifiable=True):
    return FingerprintNode(source, tuple(edges), certifiable)


def _const(name):
    return ["c", [None, name], []]


def _app(head, arg):
    return ["@", head, arg]


def _write(root, rel, text):
    path = Path(root) / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def _dep_row(module="D"):
    return {
        "module": module,
        "package": "pkg",
        "compile_status": "ok",
        "closure_status": "complete",
        "import_closure_digest": "dep-digest",
    }


class TestFingerprints(unittest.TestCase):
    def test_chain_tree_diamond_and_descendant_invalidation(self):
        chain = {
            "C": _node("c"),
            "B": _node("b", (("C", "resolved", "C"),)),
            "A": _node("a", (("B", "resolved", "B"),)),
        }
        got = fingerprint_dependencies(chain)
        h_c = _fp("c", [])
        h_b = _fp("b", [("C", h_c)])
        h_a = _fp("a", [("B", h_b)])
        self.assertEqual(got.values["C"].fingerprint, h_c)
        self.assertEqual(got.values["C"].certificate, h_c)
        self.assertEqual(got.values["C"].status, "complete")
        self.assertEqual(got.values["B"].fingerprint, h_b)
        self.assertEqual(got.values["A"].fingerprint, h_a)
        self.assertEqual(got.edge_visits, 2)
        self.assertEqual(got.node_computations, 3)
        self.assertTrue(all(n == 1 for n in got.computations_per_node.values()))
        changed = dict(chain)
        changed["C"] = _node("c2")
        later = fingerprint_dependencies(changed)
        self.assertNotEqual(later.values["A"].fingerprint, h_a)
        self.assertNotEqual(later.values["B"].fingerprint, h_b)
        self.assertEqual(later.values["C"].certificate, later.values["C"].fingerprint)

        tree = {
            "L": _node("l"),
            "M": _node("m"),
            "R": _node("r", (("L", "resolved", "L"), ("M", "resolved", "M"))),
        }
        tree_got = fingerprint_dependencies(tree)
        self.assertEqual(tree_got.edge_visits, 2)
        self.assertEqual(tree_got.node_computations, 3)
        self.assertEqual(
            tree_got.values["R"].fingerprint,
            _fp("r", [("L", _fp("l", [])), ("M", _fp("m", []))]))

        diamond = {
            "D": _node("d"),
            "B": _node("b", (("D", "resolved", "D"),)),
            "C": _node("c", (("D", "resolved", "D"),)),
            "A": _node("a", (("B", "resolved", "B"), ("C", "resolved", "C"))),
        }
        diamond_got = fingerprint_dependencies(diamond)
        h_d = _fp("d", [])
        h_b = _fp("b", [("D", h_d)])
        h_c = _fp("c", [("D", h_d)])
        self.assertEqual(diamond_got.computations_per_node["D"], 1)
        self.assertEqual(diamond_got.edge_visits, 4)
        self.assertEqual(diamond_got.node_computations, 4)
        self.assertEqual(diamond_got.values["A"].fingerprint,
                         _fp("a", [("B", h_b), ("C", h_c)]))
        self.assertEqual(DEPENDENCY_FINGERPRINT_VERSION, "dep-fp/v1")

    def test_dense_shared_dependency_is_computed_once(self):
        nodes = {"L": _node("leaf")}
        for index in range(12):
            nodes[f"I{index}"] = _node(
                f"s{index}", (("L", "resolved", "L"),))
        got = fingerprint_dependencies(nodes)
        h_l = _fp("leaf", [])
        self.assertEqual(got.computations_per_node["L"], 1)
        self.assertEqual(got.edge_visits, 12)
        self.assertEqual(got.node_computations, 13)
        for index in range(12):
            self.assertEqual(
                got.values[f"I{index}"].fingerprint,
                _fp(f"s{index}", [("L", h_l)]))
            self.assertEqual(got.values[f"I{index}"].certificate,
                             got.values[f"I{index}"].fingerprint)

    def test_repeated_external_imports_keep_status(self):
        nodes = {}
        for index in range(4):
            nodes[f"N{index}"] = _node(f"s{index}", (
                ("Ext", "external", None),
                ("Ext", "external", None),
            ))
        got = fingerprint_dependencies(nodes)
        external = _marker("Ext", "external")
        self.assertEqual(got.unresolved_evaluations, 1)
        for index in range(4):
            self.assertEqual(
                got.values[f"N{index}"].fingerprint,
                _fp(f"s{index}", [("Ext", external), ("Ext", external)]))
            self.assertEqual(got.values[f"N{index}"].certificate, "")
            self.assertIn("external:Ext", got.values[f"N{index}"].reasons)
        nodes["M"] = _node("sm", (("Ext", "missing", None),))
        mixed = fingerprint_dependencies(nodes)
        self.assertEqual(mixed.unresolved_evaluations, 2)
        self.assertNotEqual(external, _marker("Ext", "missing"))
        self.assertIn("missing:Ext", mixed.values["M"].reasons)
        self.assertNotEqual(mixed.values["M"].fingerprint,
                            got.values["N0"].fingerprint)

    def test_two_packages_do_not_share_a_module_edge(self):
        nodes = {
            ("p1", "Mod"): _node("same", (("Dep", "resolved", ("p1", "Dep")),)),
            ("p1", "Dep"): _node("d1"),
            ("p2", "Mod"): _node("same", (("Dep", "resolved", ("p2", "Dep")),)),
            ("p2", "Dep"): _node("d2"),
        }
        got = fingerprint_dependencies(nodes)
        h1 = _fp("d1", [])
        h2 = _fp("d2", [])
        self.assertEqual(got.values[("p1", "Mod")].fingerprint,
                         _fp("same", [("Dep", h1)]))
        self.assertEqual(got.values[("p2", "Mod")].fingerprint,
                         _fp("same", [("Dep", h2)]))
        self.assertNotEqual(got.values[("p1", "Mod")].fingerprint,
                            got.values[("p2", "Mod")].fingerprint)
        nodes[("p2", "Dep")] = _node("d3")
        later = fingerprint_dependencies(nodes)
        self.assertEqual(later.values[("p1", "Mod")].fingerprint,
                         got.values[("p1", "Mod")].fingerprint)
        self.assertNotEqual(later.values[("p2", "Mod")].fingerprint,
                            got.values[("p2", "Mod")].fingerprint)

    def test_cycle_and_self_loop_have_empty_certificates(self):
        cycle = {
            "A": _node("a", (("B", "resolved", "B"),)),
            "B": _node("b", (("A", "resolved", "A"),)),
        }
        got = fingerprint_dependencies(cycle)
        shared = _fp("cycle\nA\ta\nB\tb", [])
        self.assertEqual(got.values["A"].fingerprint, shared)
        self.assertEqual(got.values["B"].fingerprint, shared)
        self.assertEqual(got.values["A"].certificate, "")
        self.assertEqual(got.values["B"].certificate, "")
        self.assertEqual(got.values["A"].status, "incomplete")
        self.assertIn("cycle", got.values["A"].reasons)
        cycle["A"] = _node("a2", (("B", "resolved", "B"),))
        later = fingerprint_dependencies(cycle)
        self.assertNotEqual(later.values["A"].fingerprint, shared)
        self.assertEqual(later.values["A"].fingerprint,
                         later.values["B"].fingerprint)
        self.assertEqual(later.values["B"].certificate, "")

        loop = {"A": _node("a", (("A", "resolved", "A"),))}
        loop_got = fingerprint_dependencies(loop)
        self.assertEqual(loop_got.values["A"].fingerprint, _fp("cycle\nA\ta", []))
        self.assertEqual(loop_got.values["A"].certificate, "")
        self.assertEqual(loop_got.values["A"].status, "incomplete")

    def test_nonlean_node_is_fingerprinted_and_not_certified(self):
        got = fingerprint_dependencies({"G": _node("g", certifiable=False)})
        self.assertEqual(got.values["G"].fingerprint, _fp("g", []))
        self.assertEqual(got.values["G"].certificate, "")
        self.assertIn("not-certifiable", got.values["G"].reasons)

    def test_same_module_name_in_two_scan_roots_stays_two_modules(self):
        with tempfile.TemporaryDirectory() as tmp:
            left = Path(tmp) / "left"
            right = Path(tmp) / "right"
            _write(left, "Mod.lean", "def a := 1\n")
            _write(right, "Mod.lean", "def a := 2\n")
            inv_left = Inventory(str(Path(tmp) / "l.db"))
            inv_right = Inventory(str(Path(tmp) / "r.db"))
            inv_left.scan(str(left), package="pkg-one")
            inv_right.scan(str(right), package="pkg-two")
            rec_left = inv_left.get("Mod.lean")
            rec_right = inv_right.get("Mod.lean")
            self.assertEqual(rec_left.module, "Mod")
            self.assertEqual(rec_right.module, "Mod")
            self.assertEqual(rec_left.package, "pkg-one")
            self.assertEqual(rec_right.package, "pkg-two")
            self.assertNotEqual(rec_left.import_closure_digest,
                                rec_right.import_closure_digest)
            self.assertEqual(rec_left.closure_status, "complete")
            self.assertEqual(rec_left.closure_certificate,
                             rec_left.import_closure_digest)
            inv_left.close()
            inv_right.close()


class TestArtifactReuse(unittest.TestCase):
    def test_compiler_and_source_are_not_sufficient(self):
        refused = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.33.0", artifact_source_digest="s",
            package="pkg", closure_status="complete",
            dependency_builds=[_dep_row()])
        self.assertFalse(refused.reuse)
        self.assertEqual(refused.provenance, "refused")
        self.assertIn("compiler-mismatch", refused.reasons)

        source = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.35.0", artifact_source_digest="other",
            package="pkg", closure_status="complete",
            dependency_builds=[_dep_row()])
        self.assertEqual(source.provenance, "refused")
        self.assertIn("source-digest-mismatch", source.reasons)

        exploratory = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.35.0", artifact_source_digest="s",
            package="", closure_status="incomplete", dependency_builds=None)
        self.assertTrue(exploratory.reuse)
        self.assertEqual(exploratory.provenance, "exploratory")
        self.assertIn("package-absent", exploratory.reasons)
        self.assertIn("closure-incomplete", exploratory.reasons)
        self.assertIn("dependency-builds-absent", exploratory.reasons)
        self.assertNotEqual(exploratory.provenance, "verified")

        bad_dep = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.35.0", artifact_source_digest="s",
            package="pkg", closure_status="complete",
            dependency_builds=[{"module": "D", "package": "pkg",
                                "compile_status": "failed",
                                "closure_status": "complete",
                                "import_closure_digest": "x"}])
        self.assertEqual(bad_dep.provenance, "exploratory")
        self.assertIn("dependency-compile:D", bad_dep.reasons)

        verified = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.35.0", artifact_source_digest="s",
            package="pkg", closure_status="complete",
            dependency_builds=[_dep_row()])
        self.assertTrue(verified.reuse)
        self.assertEqual(verified.provenance, "verified")
        self.assertEqual(verified.reasons, ())

    def test_note_does_not_drop_rows_or_copy_a_sibling(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "src"
            _write(root, "A.lean", "def a := 1\n")
            _write(root, "B.lean", "def b := 2\n")
            inv = Inventory(str(Path(tmp) / "inv.db"))
            inv.scan(str(root), package="pkg")
            inv.conn.execute("CREATE TABLE keep_me (n INTEGER)")
            inv.conn.execute("INSERT INTO keep_me VALUES (7)")
            inv.conn.commit()
            kwargs = dict(
                compiler_version="4.35.0", source_digest="s",
                artifact_compiler="4.35.0", artifact_source_digest="s",
                package="pkg", closure_status="complete",
                dependency_builds=[_dep_row()])
            decision = inv.note_artifact_reuse("A.lean", **kwargs)
            self.assertEqual(decision.provenance, "verified")
            stored = inv.get("A.lean")
            sibling = inv.get("B.lean")
            self.assertTrue(stored.verified_provenance)
            self.assertEqual(stored.coverage_stage, "typed-extracted")
            self.assertNotEqual(stored.coverage_stage, "kernel-verified")
            self.assertFalse(sibling.verified_provenance)
            self.assertEqual(sibling.coverage_stage, "")
            self.assertEqual(
                inv.conn.execute("SELECT n FROM keep_me").fetchone()[0], 7)

            exploratory = inv.note_artifact_reuse(
                "B.lean", compiler_version="4.35.0", source_digest="s",
                artifact_compiler="4.35.0", artifact_source_digest="s",
                package="", closure_status="incomplete",
                dependency_builds=None)
            brother = inv.get("B.lean")
            self.assertEqual(exploratory.provenance, "exploratory")
            self.assertEqual(brother.extraction_status, "ok")
            self.assertFalse(brother.verified_provenance)
            self.assertEqual(brother.coverage_stage, "elaborated")

            refused = inv.note_artifact_reuse(
                "A.lean", compiler_version="4.35.0", source_digest="s",
                artifact_compiler="nope", artifact_source_digest="s",
                package="pkg", closure_status="complete",
                dependency_builds=[_dep_row()])
            after = inv.get("A.lean")
            self.assertEqual(refused.provenance, "refused")
            self.assertFalse(refused.reuse)
            self.assertEqual(after.extraction_status, "not_attempted")
            self.assertFalse(after.verified_provenance)
            self.assertEqual(after.coverage_stage, "typed-extracted")
            self.assertEqual(
                inv.conn.execute(
                    "SELECT name FROM sqlite_master WHERE name='keep_me'"
                ).fetchone()[0], "keep_me")
            inv.close()

    def test_stale_record_cannot_be_verified(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "src"
            _write(root, "A.lean", "def a := 1\n")
            inv = Inventory(str(Path(tmp) / "inv.db"))
            inv.scan(str(root), package="pkg", repo_revision="r",
                     pinned_toolchain="4.35.0", checked_toolchain="4.35.0")
            inv.mark("A.lean", compile_status="ok")
            _write(root, "A.lean", "def a := 1\n-- changed\n")
            inv.scan(str(root), package="pkg", repo_revision="r",
                     pinned_toolchain="4.35.0", checked_toolchain="4.35.0",
                     batch=0)
            self.assertTrue(inv.get("A.lean").stale)
            decision = inv.note_artifact_reuse(
                "A.lean", compiler_version="4.35.0", source_digest="s",
                artifact_compiler="4.35.0", artifact_source_digest="s",
                package="pkg", closure_status="complete",
                dependency_builds=[_dep_row()])
            self.assertEqual(decision.provenance, "exploratory")
            self.assertIn("record-not-current", decision.reasons)
            self.assertFalse(inv.get("A.lean").verified_provenance)
            self.assertNotEqual(inv.get("A.lean").coverage_stage,
                                "kernel-verified")
            inv.close()


class TestBoundedRetrieval(unittest.TestCase):
    def _defs(self, names, body_for):
        rows = []
        for group, name in names:
            rows.append(dfn_record(
                f"out/{group}/F.lean", name, "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                body_for(name)))
        return rows

    def test_binomial_totals_are_ints(self):
        cross = eligible_pair_count(1000, [600, 400], "cross")
        within = eligible_pair_count(1000, [600, 400], "within")
        total = eligible_pair_count(1000, [600, 400], "all")
        self.assertEqual(cross, 600 * 400)
        self.assertEqual(within, 600 * 599 // 2 + 400 * 399 // 2)
        self.assertEqual(total, 1000 * 999 // 2)
        self.assertIsInstance(cross, int)
        self.assertNotIsInstance(cross, list)
        with self.assertRaises(ValueError):
            eligible_pair_count(True, [1], "all")

    def test_indexed_budget_does_not_score_the_whole_bucket(self):
        names = [("Aleph", f"Aleph.f{i}") for i in range(3)]
        names += [("Math", f"Math.g{i}") for i in range(3)]
        rows = self._defs(names, lambda name: ["lam", 0, _const("X"),
                                               _app(_const(name), ["v", 0])])
        capped = bucket_pairs(rows, mode="cross", max_scores=2)
        self.assertEqual(capped["eligible_pairs"], 9)
        self.assertLessEqual(capped["scores_evaluated"], 2)
        self.assertLess(capped["scores_evaluated"], capped["eligible_pairs"])
        self.assertEqual(capped["verified_pairs"], 0)
        self.assertTrue(capped["incomplete_recall"])
        self.assertFalse(capped["omitted_establishes_inequivalence"])
        self.assertEqual(capped["retrieval"], "indexed")
        self.assertGreater(capped["omitted_pairs"], 0)

        stopped = bucket_pairs(rows, mode="cross", max_pairs_per_bucket=3,
                               max_postings=0)
        self.assertEqual(stopped["scores_evaluated"], 0)
        self.assertEqual(stopped["visited_pairs"], 0)
        self.assertEqual(stopped["emitted_pairs"], 0)
        self.assertEqual(stopped["omitted_pairs"], stopped["eligible_pairs"])
        self.assertFalse(stopped["omitted_establishes_inequivalence"])

        open_bucket = bucket_pairs(rows, mode="cross")
        self.assertEqual(open_bucket["retrieval"], "exhaustive-reference")
        self.assertEqual(open_bucket["scores_evaluated"],
                         open_bucket["eligible_pairs"])
        self.assertEqual(open_bucket["generated_candidates"], 9)
        self.assertFalse(open_bucket["incomplete_recall"])

    def test_duplicate_posting_is_counted_and_not_scored_twice(self):
        shared = ["lam", 0, _const("X"), ["v", 0]]
        rows = [
            dfn_record("out/Aleph/F.lean", "Aleph.a", "def", 0,
                       ["pi", 0, _const("X"), _const("X")], shared),
            dfn_record("out/Math/G.lean", "Math.b", "def", 0,
                       ["pi", 0, _const("X"), _const("X")], shared),
            dfn_record("out/Aleph/F.lean", "Aleph.c", "def", 0,
                       ["pi", 0, _const("X"), _const("X")],
                       ["lam", 0, _const("X"), _app(_const("A.c"), ["v", 0])]),
            dfn_record("out/Math/G.lean", "Math.d", "def", 0,
                       ["pi", 0, _const("X"), _const("X")],
                       ["lam", 0, _const("X"), _app(_const("B.d"), ["v", 0])]),
        ]
        got = bucket_pairs(rows, mode="cross", max_pairs_per_bucket=3)
        self.assertEqual(got["eligible_pairs"], 4)
        self.assertGreaterEqual(got["duplicate_candidates"], 1)
        self.assertLessEqual(got["scores_evaluated"], 3)
        self.assertEqual(got["verified_pairs"], 0)
        self.assertFalse(got["omitted_establishes_inequivalence"])


class TestGeneralize(unittest.TestCase):
    def test_application_and_telescope_reconstruct_both_sides(self):
        left = _app(_app(_const("Eq"), _const("a")), _const("b"))
        right = _app(_app(_const("Eq"), _const("c")), _const("d"))
        got = anti_unify(left, right)
        self.assertEqual(got["status"], "proposed")
        self.assertIsNone(got["refusal"])
        self.assertEqual(substitute(got["template"], got["substitutions"][0]),
                         left)
        self.assertEqual(substitute(got["template"], got["substitutions"][1]),
                         right)
        self.assertNotEqual(left, right)
        self.assertNotEqual(got["template"], left)
        self.assertFalse(got["proof_generalization"])
        self.assertEqual(got["relation"], "shared statement schema")
        self.assertFalse(got["unconditional_symmetric"])
        for hole in got["holes"]:
            self.assertTrue(hole["type"] is not None
                            or hole["type_obligation"] == "unresolved")
            self.assertIsNone(hole["type"])
            self.assertEqual(hole["type_obligation"], "unresolved")

        pi_left = ["pi", 0, _const("Nat"), _app(_const("f"), ["v", 0])]
        pi_right = ["pi", 0, _const("Int"), _app(_const("f"), ["v", 0])]
        telescoped = anti_unify(pi_left, pi_right)
        self.assertEqual(telescoped["status"], "proposed")
        self.assertEqual(
            substitute(telescoped["template"], telescoped["substitutions"][0]),
            pi_left)
        self.assertEqual(
            substitute(telescoped["template"], telescoped["substitutions"][1]),
            pi_right)

    def test_higher_order_and_fragment_refusals(self):
        pi = ["pi", 0, _const("Nat"), ["v", 0]]
        lam = ["lam", 0, _const("Nat"), ["v", 0]]
        binders = anti_unify(pi, lam)
        self.assertEqual(binders["status"], "refused")
        self.assertEqual(binders["refusal"], "unsupported-higher-order")
        self.assertIsNone(binders["template"])

        headed = anti_unify(
            _app(["v", 0], _const("a")),
            _app(["v", 1], _const("b")))
        self.assertEqual(headed["refusal"], "unsupported-higher-order")
        self.assertIn("variable in head position", headed["detail"])

        mixed = anti_unify(pi, _const("Nat"))
        self.assertEqual(mixed["refusal"], "unsupported-higher-order")

        kind = anti_unify(
            ["pi", 0, _const("Nat"), ["v", 0]],
            ["pi", 1, _const("Nat"), ["v", 0]])
        self.assertEqual(kind["refusal"], "unsupported-higher-order")

        let_left = ["let", False, _const("Nat"), _const("a"), ["v", 0]]
        let_right = ["let", False, _const("Nat"), _const("b"), ["v", 0]]
        fragment = anti_unify(let_left, let_right)
        self.assertEqual(fragment["status"], "proposed")
        self.assertEqual(
            substitute(fragment["template"], fragment["substitutions"][0]),
            let_left)
        self.assertEqual(
            substitute(fragment["template"], fragment["substitutions"][1]),
            let_right)

    def test_supplied_generator_is_not_discovered(self):
        left = _app(_const("mul"), _const("a"))
        right = _app(_const("mul"), _const("b"))
        discovered = anti_unify(left, right)
        template = discovered["template"]
        thetas = discovered["substitutions"]
        with mock.patch("aleph_ir.generalize.anti_unify",
                        side_effect=AssertionError("discovered")):
            accepted = supplied_generator_control(template, thetas, [left, right])
        self.assertEqual(accepted["status"], "accepted")
        self.assertFalse(accepted["discovered"])
        self.assertFalse(accepted["proof_generalization"])
        self.assertEqual(substitute(template, thetas[0]), left)
        bad = dict(thetas[0])
        bad[next(iter(bad))] = _const("nope")
        refused = supplied_generator_control(
            template, [bad, thetas[1]], [left, right])
        self.assertEqual(refused["refusal"], "reconstruction-failed")
        self.assertFalse(refused["discovered"])
        self.assertFalse(refused["reconstructs"])

    def test_relation_kinds_are_not_one_class(self):
        self.assertIn("conditional equivalence", RELATION_KINDS)
        self.assertIn("countermodel", RELATION_KINDS)
        self.assertIn("shared statement schema", RELATION_KINDS)
        self.assertFalse(relation_is_unconditional_symmetric(
            "conditional equivalence"))
        self.assertTrue(relation_is_unconditional_symmetric(
            "logical equivalence"))
        self.assertNotEqual(
            relation_is_unconditional_symmetric("conditional equivalence"),
            relation_is_unconditional_symmetric("logical equivalence"))
        self.assertFalse(relation_is_unconditional_symmetric(
            "shared statement schema"))


class TestCompression(unittest.TestCase):
    def test_fields_stay_separate(self):
        big = ["@", ["c", [None, "f"], []], ["c", [None, "a"], []]]
        small = ["c", [None, "a"], []]
        self.assertEqual(node_count(big), 3)
        self.assertEqual(node_count(small), 1)
        costs = DECLARED_ENCODING_COSTS
        account = compression_account(
            source_bytes=20, expressions=[big], statements=[small],
            statements_before=[big], proofs=None, certificates=None,
            relation="shared statement schema")
        self.assertEqual(account["source_cost"], 20 * costs["source_byte"])
        self.assertEqual(account["expression_nodes"], 3)
        self.assertEqual(account["statement_cost"], 1 * costs["statement_node"])
        self.assertEqual(account["statement_cost_before"],
                         3 * costs["statement_node"])
        self.assertLess(account["statement_cost"], account["statement_cost_before"])
        self.assertIsNone(account["proof_cost"])
        self.assertEqual(account["proof_compression"], "unmeasured")
        self.assertIsNone(account["verified_mathematical_consolidation"])
        self.assertFalse(account["kolmogorov_claimed"])
        self.assertNotEqual(account["statement_cost"], account["proof_cost"])

        proved = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=[big], certificates=None,
            relation="definitional equality")
        self.assertEqual(proved["proof_cost"], 3 * costs["proof_node"])
        self.assertEqual(proved["proof_compression"], "unmeasured")
        self.assertEqual(proved["consolidation_ratio"], "unmeasured")
        self.assertNotEqual(proved["consolidation_ratio"], 0)

        certified = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=[big], certificates=["cert"],
            relation="definitional equality")
        self.assertIsNone(certified["certificate_cost"])
        self.assertIsNone(certified["verified_mathematical_consolidation"])
        self.assertEqual(certified["consolidation_status"], "bogus-certificate")
        self.assertEqual(certified["consolidation_ratio"], "unmeasured")
        self.assertEqual(certified["proof_compression"], "unmeasured")

        empty = compression_account(
            source_bytes=None, expressions=None, statements=None,
            proofs=None, certificates=[], relation="logical equivalence")
        self.assertIsNone(empty["source_cost"])
        self.assertEqual(empty["consolidation_ratio"], "unmeasured")


class TestExportReceipt(unittest.TestCase):
    def test_truncation_basename_and_omitted_proof(self):
        payload = b"olean-bytes"
        digest = hashlib.sha256(payload).hexdigest()
        receipt = build_export_receipt(
            requested_artifact="Foo.olean", artifact_bytes=payload,
            compiler_identity="Lean 4.35.0", module_identity="Foo",
            module_identity_complete=False, records_emitted=2,
            records_omitted=9, filtering_policy="skip-internal-and-private",
            truncation=True, proof_body_policy="omitted",
            process_outcome="emitted")
        self.assertEqual(receipt["artifact_digest"], digest)
        self.assertIsNone(receipt["module_identity"])
        self.assertFalse(receipt["module_identity_complete"])
        self.assertTrue(receipt["truncation"])
        self.assertIsNone(receipt["records_omitted"])
        self.assertFalse(receipt["records_omitted_known"])
        self.assertFalse(receipt["theorem_body_is_extracted_proof"])
        self.assertFalse(receipt["omitted_theorem_body_is_extracted_proof"])
        self.assertEqual(receipt["schema"], "aleph_ir.export_receipt/v1")

        named = build_export_receipt(
            requested_artifact="A.olean", artifact_bytes=payload,
            compiler_identity="Lean 4.35.0",
            module_identity="A.«B.C»", module_identity_complete=True,
            records_emitted=3, records_omitted=4,
            filtering_policy="skip-internal-and-private", truncation=False,
            proof_body_policy="included", process_outcome="emitted")
        self.assertEqual(named["module_identity"], "A.«B.C»")
        self.assertTrue(named["module_identity_complete"])
        self.assertEqual(named["records_omitted"], 4)
        self.assertTrue(named["records_omitted_known"])
        self.assertTrue(named["theorem_body_is_extracted_proof"])
        self.assertFalse(named["omitted_theorem_body_is_extracted_proof"])

        stderr = "noise\n" + json.dumps(named) + "\nnot-json\n"
        parsed = parse_export_receipts(stderr)
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0]["kind"], "export_receipt")
        self.assertEqual(parsed[0]["module_identity"], "A.«B.C»")
        with self.assertRaises(ValueError):
            build_export_receipt(
                requested_artifact="x", artifact_bytes=b"x",
                compiler_identity="c", module_identity="",
                module_identity_complete=True, records_emitted=0,
                records_omitted=0, filtering_policy="p", truncation=False,
                proof_body_policy="omitted", process_outcome="emitted")


class TestVerificationBatches(unittest.TestCase):
    def _env(self, root):
        return LeanEnv(lean_bin="lean", workdir=root)

    def test_budget_and_split_keep_siblings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            calls = []

            def fake(pairs, env=None, out_path=None):
                work = Path(env.workdir)
                calls.append((tuple(p.left for p in pairs), work,
                              sorted(str(p) for p in root.rglob("batch_receipt.json"))))
                # _verify_pairs_once writes both files before clean recompile.
                work.mkdir(parents=True, exist_ok=True)
                (work / "Trial.lean").write_text("theorem check0\n",
                                                 encoding="utf-8", newline="\n")
                (work / "Checked.lean").write_text("#print axioms check0\n",
                                                   encoding="utf-8", newline="\n")
                if any(pair.left == "A.bad" for pair in pairs):
                    raise CleanRecompileFailure(
                        "clean recompile of survivors failed; no "
                        "positive evidence recorded: boom")
                return VerifyResult(
                    rows=[{
                        "class": "kernel-definitional",
                        "left": pair.left,
                        "right": pair.right,
                        "edge_promoted": True,
                        "inequivalence": False,
                        "note": "kept-sibling",
                    } for pair in pairs],
                    toolchain="mock", env_digest="digest", workdir=str(work))

            pairs = [CandidatePair("A.a", "A.other"),
                     CandidatePair("A.bad", "A.other"),
                     CandidatePair("A.c", "A.other")]
            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                got = verify_pairs(pairs, env=self._env(root), recovery_budget=8)
            classes = [row["class"] for row in got.rows]
            self.assertEqual(classes, [
                "kernel-definitional", "unresolved", "kernel-definitional"])
            self.assertEqual(got.rows[0]["note"], "kept-sibling")
            self.assertFalse(got.rows[1]["edge_promoted"])
            self.assertFalse(got.rows[1]["inequivalence"])
            self.assertIn("compiler error", got.rows[1]["note"])
            self.assertTrue(got.rows[0]["edge_promoted"])
            workdirs = {call[1] for call in calls}
            self.assertGreater(len(workdirs), 1)
            self.assertTrue(any(
                len(call[2]) > len(calls[index - 1][2])
                for index, call in enumerate(calls[1:], start=1)))
            self.assertTrue((root / "Trial.lean").is_file())
            receipts = list(root.rglob("batch_receipt.json"))
            self.assertGreaterEqual(len(receipts), 1)
            persisted = 0
            saw_rows = False
            for path in receipts:
                payload = json.loads(path.read_text())
                persisted += payload["row_count"]
                self.assertEqual(len(payload["rows"]), payload["row_count"])
                saw_rows = saw_rows or payload["row_count"] > 0
            self.assertEqual(persisted, 2)
            self.assertTrue(saw_rows)

    def test_budget_one_does_not_promote(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            calls = {"n": 0}

            def fake(pairs, env=None, out_path=None):
                calls["n"] += 1
                raise CleanRecompileFailure(
                    "clean recompile of survivors failed; no "
                    "positive evidence recorded: boom",
                    toolchain="mock", env_digest="d")

            pairs = [CandidatePair("A.a", "A.other"),
                     CandidatePair("A.b", "A.other")]
            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                got = verify_pairs(pairs, env=self._env(root), recovery_budget=1)
            self.assertEqual(calls["n"], 1)
            self.assertFalse(any(row["edge_promoted"] for row in got.rows))
            self.assertTrue(all(row["class"] == "unresolved" for row in got.rows))
            self.assertTrue(all(row["inequivalence"] is False for row in got.rows))
            self.assertFalse(any(path.name.startswith("split-")
                                 for path in root.iterdir()))

    def test_budget_zero_does_not_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            def fake(pairs, env=None, out_path=None):
                raise AssertionError("replayed")

            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                got = verify_pairs(
                    [CandidatePair("A.a", "A.other")],
                    env=self._env(Path(tmp)), recovery_budget=0)
            self.assertEqual(got.rows[0]["class"], "unresolved")
            self.assertFalse(got.rows[0]["edge_promoted"])
            self.assertFalse(got.rows[0]["inequivalence"])
            self.assertIn("budget", got.rows[0]["note"])
            self.assertIn("not replayed", got.rows[0]["note"])
            self.assertIn("not a clean-recompile failure", got.rows[0]["note"])
            self.assertEqual(got.rows[0]["schema_version"], 2)
            self.assertEqual(got.rows[0]["evidence"], "UNRESOLVED")
            self.assertIn("toolchain_version", got.rows[0])

    def test_preamble_error_is_not_split(self):
        with tempfile.TemporaryDirectory() as tmp:
            calls = {"n": 0}

            def fake(pairs, env=None, out_path=None):
                calls["n"] += 1
                raise RuntimeError(
                    "Lean error outside generated check lines "
                    "(broken imports/preamble?)")

            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                with self.assertRaises(RuntimeError) as caught:
                    verify_pairs([CandidatePair("A.a", "A.other"),
                                  CandidatePair("A.b", "A.other")],
                                 env=self._env(Path(tmp)))
            self.assertNotIsInstance(caught.exception, CleanRecompileFailure)
            self.assertEqual(calls["n"], 1)

    def test_single_success_uses_the_original_workdir(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seen = []

            def fake(pairs, env=None, out_path=None):
                seen.append(Path(env.workdir))
                (Path(env.workdir) / "Trial.lean").write_text(
                    "ok\n", encoding="utf-8", newline="\n")
                (Path(env.workdir) / "Checked.lean").write_text(
                    "#print axioms check0\n", encoding="utf-8", newline="\n")
                return VerifyResult(
                    rows=[{"class": "unresolved", "left": pairs[0].left,
                           "right": pairs[0].right, "edge_promoted": False,
                           "inequivalence": False, "note": "n"}],
                    toolchain="t", env_digest="e", workdir=str(env.workdir))

            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                verify_pairs([CandidatePair("A.a", "A.other")],
                             env=self._env(root))
            self.assertEqual(seen, [root])
            self.assertTrue((root / "Trial.lean").is_file())
            self.assertIn("#print axioms", (root / "Checked.lean").read_text())

    def test_bounded_batches_use_distinct_directories(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            seen = []

            def fake(pairs, env=None, out_path=None):
                seen.append(Path(env.workdir))
                return VerifyResult(
                    rows=[{"class": "unresolved", "left": pairs[0].left,
                           "right": pairs[0].right, "edge_promoted": False,
                           "inequivalence": False, "note": "n"}],
                    toolchain="t", env_digest="e", workdir=str(env.workdir))

            pairs = [CandidatePair("A.a", "A.other"),
                     CandidatePair("A.b", "A.other")]
            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                verify_pairs(pairs, env=self._env(root), batch_size=1)
            self.assertEqual(len(seen), 2)
            self.assertNotEqual(seen[0], seen[1])
            self.assertTrue((root / "batch-0" / "batch_receipt.json").is_file())
            # The second replay starts after the first receipt is on disk.
            self.assertTrue(seen[0].joinpath("batch_receipt.json").is_file())


class TestHistoryAndExperiments(unittest.TestCase):
    def test_historical_315_input_is_absent(self):
        report = historical_315_replay()
        self.assertFalse(report["available"])
        self.assertEqual(report["replay"], "unavailable")
        self.assertIsNone(report["pairs"])
        joined = "\n".join(report["searched"])
        self.assertIn("candidates-315.json", joined)
        self.assertIn("cross_corpus_structural_compression.md", joined)
        json_paths = [path for path in report["searched"] if path.endswith(".json")]
        self.assertGreaterEqual(len(json_paths), 2)
        for path in json_paths:
            self.assertFalse(os.path.isfile(path))

    def test_fixture_report_matches_the_disk(self):
        root = Path(__file__).resolve().parents[2]
        report = fixture_report(root)
        required = [
            "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
            "fm/lean/Math/InformationTheory/ReportFiberDescent.lean",
            "fm/lean/Math/AlgebraicTopology/FiniteCochain.lean",
            "fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean",
            "omega_engine_one_aleph_ir/bridge/finite_lift_obstruction.py",
            "fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean",
            "atlas/papers/000_anomalon_cosmos/ANA-666-ONE/paper.md",
            "atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/paper.md",
        ]
        found = {row["path"]: row["exists"] for row in report["fixtures"]}
        for rel in required:
            self.assertIn(rel, found)
            self.assertEqual(found[rel], (root / rel).is_file())
        self.assertEqual(report["lean_replay"], "not-run")
        self.assertEqual(report["one_derivation"], "not-manufactured")
        self.assertFalse(report["papers_changed"])
        self.assertEqual(same_profile_holds([1, 2], [2, 4]), [True, True])
        self.assertIs(same_profile_holds([1, 2], [2, 2])[0], False)
        self.assertEqual(same_profile_holds([0, 0], [1, 1]), [True, True])
        with self.assertRaises(ValueError):
            same_profile_holds([1], [1, 2])


class TestFalsification(unittest.TestCase):
    def test_identity_substitute_is_not_a_reconstruction(self):
        left = _app(_const("mul"), _const("a"))
        right = _app(_const("mul"), _const("b"))
        with mock.patch("aleph_ir.generalize.substitute",
                        side_effect=lambda template, theta: template):
            got = anti_unify(left, right)
        self.assertEqual(got["refusal"], "reconstruction-failed")
        self.assertFalse(got["reconstructs"])

    def test_omitted_pairs_are_not_inequivalences(self):
        rows = []
        for index in range(3):
            rows.append(dfn_record(
                "out/Aleph/F.lean", f"Aleph.f{index}", "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                ["lam", 0, _const("X"), _app(_const(f"A.{index}"), ["v", 0])]))
            rows.append(dfn_record(
                "out/Math/G.lean", f"Math.g{index}", "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                ["lam", 0, _const("X"), _app(_const(f"B.{index}"), ["v", 0])]))
        got = bucket_pairs(rows, mode="cross", max_scores=1)
        self.assertGreater(got["omitted_pairs"], 0)
        self.assertFalse(got["omitted_establishes_inequivalence"])
        self.assertEqual(got["verified_pairs"], 0)

    def test_cycle_certificate_stays_empty(self):
        got = fingerprint_dependencies({
            "A": _node("a", (("B", "resolved", "B"),)),
            "B": _node("b", (("A", "resolved", "A"),)),
        })
        self.assertEqual(got.values["A"].certificate, "")
        self.assertEqual(got.values["A"].status, "incomplete")

    def test_conditional_is_not_symmetric(self):
        self.assertFalse(relation_is_unconditional_symmetric(
            "conditional equivalence"))
        self.assertFalse(relation_is_unconditional_symmetric("specialization"))
        self.assertTrue(relation_is_unconditional_symmetric(
            "propositional equality"))

    def test_statement_shrink_is_not_proof_compression(self):
        big = ["@", ["c", [None, "f"], []], ["c", [None, "g"], []]]
        small = ["c", [None, "g"], []]
        account = compression_account(
            source_bytes=8, expressions=[big], statements=[small],
            statements_before=[big], proofs=None, certificates=["c"],
            relation="shared statement schema")
        self.assertLess(account["statement_cost"], account["statement_cost_before"])
        self.assertEqual(account["proof_compression"], "unmeasured")
        self.assertIsNone(account["verified_mathematical_consolidation"])

    def test_basename_is_not_module_identity(self):
        receipt = build_export_receipt(
            requested_artifact="Foo.olean", artifact_bytes=b"abc",
            compiler_identity="Lean", module_identity="Foo.olean",
            module_identity_complete=False, records_emitted=1,
            records_omitted=0, filtering_policy="skip-internal-and-private",
            truncation=False, proof_body_policy="omitted",
            process_outcome="emitted")
        self.assertIsNone(receipt["module_identity"])
        self.assertFalse(receipt["theorem_body_is_extracted_proof"])

    def test_budget_exhaustion_does_not_promote(self):
        with tempfile.TemporaryDirectory() as tmp:
            def fake(pairs, env=None, out_path=None):
                raise CleanRecompileFailure(
                    "clean recompile of survivors failed; no "
                    "positive evidence recorded: x")

            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                got = verify_pairs(
                    [CandidatePair("A.a", "A.b"), CandidatePair("A.c", "A.d")],
                    env=LeanEnv(workdir=tmp), recovery_budget=1)
            self.assertTrue(all(row["edge_promoted"] is False for row in got.rows))
            self.assertTrue(all(row["inequivalence"] is False for row in got.rows))

    def test_compiler_and_source_alone_are_exploratory(self):
        decision = decide_artifact_reuse(
            compiler_version="4.35.0", source_digest="s",
            artifact_compiler="4.35.0", artifact_source_digest="s",
            package="", closure_status="complete",
            dependency_builds=[_dep_row()])
        self.assertEqual(decision.provenance, "exploratory")
        self.assertNotEqual(decision.provenance, "verified")
        self.assertIn("package-absent", decision.reasons)


class TestRepairs(unittest.TestCase):
    def test_same_ordered_mismatch_reuses_one_hole(self):
        left = _app(_app(_const("f"), _const("a")), _const("a"))
        right = _app(_app(_const("f"), _const("b")), _const("b"))
        got = anti_unify(left, right)
        self.assertEqual(got["status"], "proposed")
        self.assertEqual(len(got["holes"]), 1)
        self.assertIsNone(got["holes"][0]["type"])
        self.assertEqual(got["holes"][0]["type_obligation"], "unresolved")
        self.assertFalse(got["certified"])
        self.assertFalse(got["type_obligations_certified"])
        self.assertEqual(substitute(got["template"], got["substitutions"][0]), left)
        self.assertEqual(substitute(got["template"], got["substitutions"][1]), right)

    def test_capture_incompatible_types_and_inconsistent_substitution(self):
        captured = anti_unify(
            ["lam", 0, _const("Nat"), _app(_const("f"), ["v", 0])],
            ["lam", 0, _const("Nat"), _app(_const("f"), _const("a"))])
        self.assertEqual(captured["refusal"], "capture")
        self.assertFalse(captured["certified"])

        incompatible = anti_unify(
            _app(_const("f"), _const("1")),
            _app(_const("g"), _const("2")))
        self.assertEqual(incompatible["refusal"], "incompatible-types")
        self.assertIsNone(incompatible["template"])

        # f a a vs f b c is a specialization by default (two holes);
        # only the strict bijective guard refuses it.
        specialized = anti_unify(
            _app(_app(_const("f"), _const("a")), _const("a")),
            _app(_app(_const("f"), _const("b")), _const("c")))
        self.assertEqual(specialized["status"], "proposed")
        self.assertEqual(len(specialized["holes"]), 2)
        inconsistent = anti_unify(
            _app(_app(_const("f"), _const("a")), _const("a")),
            _app(_app(_const("f"), _const("b")), _const("c")),
            bijective_holes=True)
        self.assertEqual(inconsistent["refusal"], "inconsistent-substitution")

    def test_cap_equal_to_eligible_stays_exhaustive(self):
        names = [("Aleph", f"Aleph.f{i}") for i in range(3)]
        names += [("Math", f"Math.g{i}") for i in range(3)]
        rows = []
        for group, name in names:
            rows.append(dfn_record(
                f"out/{group}/F.lean", name, "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                ["lam", 0, _const("X"), _app(_const(name), ["v", 0])]))
        for cap in (9, 10):
            got = bucket_pairs(rows, mode="cross", max_scores=cap)
            self.assertEqual(got["retrieval"], "exhaustive-reference")
            self.assertEqual(got["scores_evaluated"], 9)
            self.assertEqual(got["generated_candidates"], 9)
            self.assertFalse(got["incomplete_recall"])
            self.assertIsNone(got["continuation"])

    def test_tiny_cap_records_a_continuation(self):
        names = [("Aleph", f"Aleph.f{i}") for i in range(8)]
        names += [("Math", f"Math.g{i}") for i in range(8)]
        rows = []
        for group, name in names:
            rows.append(dfn_record(
                f"out/{group}/F.lean", name, "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                ["lam", 0, _const("X"), _app(_const(name), ["v", 0])]))
        first = bucket_pairs(rows, mode="cross", max_scores=1)
        self.assertEqual(first["eligible_pairs"], 64)
        self.assertLessEqual(first["scores_evaluated"], 1)
        self.assertEqual(first["emitted_pairs"], 1)
        self.assertTrue(first["incomplete_recall"])
        self.assertEqual(len(first["continuation"]), 1)
        self.assertLess(first["visited_pairs"], first["eligible_pairs"])
        second = bucket_pairs(rows, mode="cross", max_scores=1,
                              resume_from=first["continuation"])
        self.assertLessEqual(second["scores_evaluated"], 1)
        self.assertEqual(second["emitted_pairs"], 1)
        self.assertEqual(len(second["continuation"]), 2)
        self.assertNotEqual(
            [(pair.left.name, pair.right.name) for pair in first["pairs"]],
            [(pair.left.name, pair.right.name) for pair in second["pairs"]])

    def test_zero_posting_budget(self):
        rows = [dfn_record(f"out/{group}/F.lean", name, "def", 0,
                           ["pi", 0, _const("X"), _const("X")],
                           ["lam", 0, _const("X"), _app(_const(name), ["v", 0])])
                for group, name in [("Aleph", "Aleph.a"), ("Math", "Math.b")]]
        zero = bucket_pairs(rows, mode="cross", max_postings=0)
        self.assertEqual(zero["emitted_pairs"], 0)
        self.assertEqual(zero["postings_visited"], 0)
        self.assertTrue(zero["incomplete_recall"])

    def test_one_posting_can_emit(self):
        names = [("Aleph", f"Aleph.f{i}") for i in range(3)]
        names += [("Math", f"Math.g{i}") for i in range(3)]
        rows = []
        for group, name in names:
            rows.append(dfn_record(
                f"out/{group}/F.lean", name, "def", 0,
                ["pi", 0, _const("X"), _const("X")],
                ["lam", 0, _const("X"), _app(_const(name), ["v", 0])]))
        got = bucket_pairs(rows, mode="cross", max_scores=2, max_postings=1)
        self.assertGreater(got["emitted_pairs"], 0)
        self.assertLessEqual(got["scores_evaluated"], 2)
        self.assertLessEqual(got["postings_visited"], 1)
        self.assertEqual(got["verified_pairs"], 0)

    def test_checked_certificate_ratio_and_sorry(self):
        payload = "checked-rfl"
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        small = ["c", [None, "a"], []]
        certificate = {
            "relation": "definitional equality",
            "payload": payload,
            "digest": digest,
            "axioms": [],
            "stale": False,
        }
        good = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=None, certificates=[certificate],
            relation="definitional equality",
            collection_cost=10, generator_cost=5, substitution_cost=2,
            adapter_cost=1, residual_cost=1)
        self.assertEqual(good["consolidation_status"], "replay-evidence-unbound")
        self.assertIsNone(good["verified_mathematical_consolidation"])
        self.assertEqual(good["proof_compression"], "unmeasured")
        self.assertEqual(good["consolidation_ratio"], "unmeasured")
        sorry = dict(certificate)
        sorry["axioms"] = ["sorryAx"]
        refused = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=None, certificates=[sorry],
            relation="definitional equality")
        self.assertEqual(refused["consolidation_status"], "sorryAx")
        self.assertIsNone(refused["verified_mathematical_consolidation"])
        stale = dict(certificate)
        stale["stale"] = True
        stale_account = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=None, certificates=[stale],
            relation="definitional equality")
        self.assertEqual(stale_account["consolidation_status"], "stale-certificate")
        unrelated = dict(certificate)
        unrelated["relation"] = "logical equivalence"
        unrelated_account = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=None, certificates=[unrelated],
            relation="definitional equality")
        self.assertEqual(unrelated_account["consolidation_status"],
                         "unrelated-certificate")
        failed = dict(certificate)
        failed["replay"] = "failed-rfl"
        failed_account = compression_account(
            source_bytes=4, expressions=[small], statements=[small],
            proofs=None, certificates=[failed],
            relation="definitional equality")
        self.assertEqual(failed_account["consolidation_status"], "failed-rfl")

    def test_timeout_stays_unresolved(self):
        import subprocess
        with tempfile.TemporaryDirectory() as tmp:
            def fake(pairs, env=None, out_path=None):
                raise subprocess.TimeoutExpired(cmd="lean", timeout=1)

            with mock.patch("aleph_ir.verify._verify_pairs_once", side_effect=fake):
                got = verify_pairs(
                    [CandidatePair("A.a", "A.other")],
                    env=LeanEnv(workdir=tmp), recovery_budget=2)
            self.assertEqual(got.rows[0]["class"], "unresolved")
            self.assertFalse(got.rows[0]["inequivalence"])
            self.assertFalse(got.rows[0]["edge_promoted"])
            self.assertIn("timed out", got.rows[0]["note"])
            self.assertEqual(got.rows[0]["evidence"], "UNRESOLVED")


class TestBall(unittest.TestCase):
    def test_rehashed_forgery_and_missing_receipt(self):
        from aleph_ir.ball import demo_workload, run_ball, verify_ball, digest_of
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            run_ball(out, workload=demo_workload())
            path = out / "03-substitutions.json"
            row = json.loads(path.read_text(encoding="utf-8"))
            hole = next(iter(row["substitutions"][0]))
            row["substitutions"][0][hole] = ["c", [None, "forged"], []]
            row["originals"][0] = substitute(row["template"], row["substitutions"][0])
            path.write_text(json.dumps(row), encoding="utf-8")
            result_path = out / "result.json"
            result = json.loads(result_path.read_text(encoding="utf-8"))
            result["digest"] = digest_of(out)
            result_path.write_text(json.dumps(result), encoding="utf-8")
            self.assertIn("tampered-substitution", verify_ball(out)["reasons"])
            path.unlink()
            self.assertIn("invalid-receipt", verify_ball(out)["reasons"])

    def test_run_verify_restart_and_tamper(self):
        from aleph_ir.ball import demo_workload, run_ball, verify_ball
        root = Path(__file__).resolve().parents[2]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            first = run_ball(out, repo_root=root, workload=demo_workload())
            self.assertTrue(first["reconstructs"])
            candidates = json.loads((out / "01-candidates.json").read_text(encoding="utf-8"))
            self.assertEqual(candidates["emitted_pairs"], 1)
            self.assertEqual(candidates["verified_pairs"], 0)
            cost = json.loads((out / "04-cost.json").read_text(encoding="utf-8"))
            self.assertEqual(cost["statement_nodes_before"], 10)
            self.assertEqual(cost["reconstruction_nodes"], 7)
            self.assertEqual(cost["proof_compression"], "unmeasured")
            self.assertFalse(first["certified"])
            self.assertEqual(first["lean_replay"], "not-run")
            self.assertEqual(first["proof_compression"], "unmeasured")
            checked = verify_ball(out)
            self.assertTrue(checked["ok"], checked)
            self.assertGreaterEqual(checked["verification_peak_bytes"], 0)
            saved = json.loads((out / "02-generator.json").read_text(encoding="utf-8"))
            saved["kept"] = "restart-marker"
            (out / "02-generator.json").write_text(
                json.dumps(saved, indent=2, sort_keys=True) + "\n",
                encoding="utf-8", newline="\n")
            for name in ("03-substitutions.json", "04-cost.json",
                         "experiments.json", "result.json"):
                (out / name).unlink()
            checkpoint = json.loads((out / "checkpoint.json").read_text(encoding="utf-8"))
            checkpoint["completed"] = [
                "00-workload.json", "01-candidates.json", "02-generator.json"]
            (out / "checkpoint.json").write_text(
                json.dumps(checkpoint), encoding="utf-8", newline="\n")
            run_ball(out, resume=True, repo_root=root, workload=demo_workload())
            reloaded = json.loads((out / "02-generator.json").read_text(encoding="utf-8"))
            self.assertEqual(reloaded["kept"], "restart-marker")
            self.assertTrue(verify_ball(out)["ok"])
            stored = json.loads((out / "03-substitutions.json").read_text(encoding="utf-8"))
            hole = next(iter(stored["substitutions"][0]))
            stored["substitutions"][0][hole] = ["c", [None, "tampered"], []]
            (out / "03-substitutions.json").write_text(
                json.dumps(stored, indent=2, sort_keys=True) + "\n",
                encoding="utf-8", newline="\n")
            refused = verify_ball(out)
            self.assertFalse(refused["ok"])
            self.assertIn("tampered-substitution", refused["reasons"])
            experiments = json.loads((out / "experiments.json").read_text(encoding="utf-8"))
            self.assertEqual(experiments["order"], ["C", "A", "B"])
            self.assertEqual(experiments["C"]["proportional_1_2_vs_2_4"], [True, True])
            self.assertTrue(experiments["C"]["index0_1_2_vs_2_2_is_false"])
            self.assertFalse(experiments["C"]["zero_scale_called_inequivalent"])
            self.assertTrue(experiments["A"]["decoders_distinct"])
            self.assertFalse(experiments["A"]["descends_erases_image_or_quotient"])
            self.assertEqual(experiments["A"]["lean_replay"], "not-run")
            self.assertTrue(experiments["B"]["triangle_residual_is_3"])
            self.assertFalse(experiments["B"]["triangle_has_global_potential"])
            self.assertEqual(experiments["B"]["lean_transport"], "not-run")


if __name__ == "__main__":
    unittest.main()

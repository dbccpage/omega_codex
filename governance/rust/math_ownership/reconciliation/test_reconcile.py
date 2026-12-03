"""Negative controls for file identity, successor binding and edited-source decisions."""
from copy import deepcopy
import unittest

from governance.rust.math_ownership import census
from .cargo_routes import routes
from .findings import disposition, load_decisions
from .git_sources import EDITION, SOURCE, document, historical_rows, moved_paths
from .reconcile import match_files


class FileIdentityTests(unittest.TestCase):
    def test_registered_moves_disambiguate_identical_build_scripts(self):
        rows = [{"file_id": name, "path": f"old/{name}/build.rs"} for name in ("a", "b")]
        moves = {r["path"]: (r["path"].replace("old/", "math/"), "commit") for r in rows}
        current = {dest: "identical" for dest, _ in moves.values()}
        current[rows[0]["path"]] = "forwarder"
        matches, extras, contested = match_files(rows, current, moves)
        self.assertEqual(matches, moves)
        self.assertEqual(extras, {rows[0]["path"]})
        self.assertFalse(contested)

    def test_unregistered_copy_and_reused_name_do_not_supply_a_missing_destination(self):
        row = {"file_id": "one", "path": "old.rs"}
        current = {"old.rs": "shim", "possible.rs": "original"}
        matches, extras, _ = match_files([row], current, {"old.rs": ("lost.rs", "move")})
        self.assertEqual(matches["old.rs"], (None, "move"))
        self.assertEqual(extras, current.keys())

    def test_contested_destination_cannot_acquire_two_ids(self):
        rows = [{"file_id": "one", "path": "old.rs"}, {"file_id": "two", "path": "new.rs"}]
        matches, extras, contested = match_files(rows, {"new.rs": "blob"}, {"old.rs": ("new.rs", "m")})
        self.assertTrue(all(path is None for path, _ in matches.values()))
        self.assertEqual(extras, {"new.rs"})
        self.assertEqual(contested, {"new.rs": ["one", "two"]})

    def test_published_kernel_move_precedes_its_forwarding_file(self):
        old = "code/rust/spine/signed_tensor_crossing.rs"
        dest, move = moved_paths(EDITION)[old]
        self.assertEqual(dest, "code/rust/math/information_theory/signed_tensor_crossing.rs")
        self.assertEqual(document(move + "^", old), document(move, dest))
        self.assertIn(b"pub use", document(EDITION, old))
        self.assertIn(b"pub fn f2_rank", document(EDITION, dest))


class FindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rows, _ = historical_rows()
        cls.fid = "SCIENCES-76c7732b-e952-523a-b3a0-c4884fc30bb2-1"
        cls.row, cls.finding = next((r, f) for r in rows for f in r["findings"]
                                    if f["finding_id"] == cls.fid)
        _, bound = load_decisions(EDITION, {cls.fid})
        cls.receipt = bound[cls.fid][0]
        cls.caller = cls.row["path"]
        cls.provider = cls.receipt["providers"][0]["path"]
        cls.inputs = {p: document(EDITION, p) for p in (cls.caller, cls.provider)}

    def decision(self, inputs=None, receipts=None, reviews=None, path=True):
        inputs = self.inputs if inputs is None else inputs
        return disposition(self.row, self.finding, self.caller if path else None, inputs,
                           census.digest(inputs[self.caller]),
                           reviews or {}, {self.fid: [self.receipt] if receipts is None else receipts})

    def test_stinespring_binds_both_tested_sources_and_the_predecessor(self):
        decision = self.decision()
        self.assertEqual(decision["status"], "resolved_by_receipt")
        self.assertEqual([len(r["passed_tests"]) for r in decision["runs"]], [5, 1])
        receipt = deepcopy(self.receipt)
        receipt["predecessor"]["file_id"] += "-wrong"
        self.assertEqual(self.decision(receipts=[receipt])["status"], "pending_evidence")

    def test_stale_missing_and_multiply_claimed_receipts_stay_pending(self):
        for source in (self.caller, self.provider):
            inputs = {**self.inputs, source: self.inputs[source] + b"\n"}
            self.assertEqual(self.decision(inputs=inputs)["status"], "pending_evidence")
        self.assertEqual(self.decision(inputs={self.caller: self.inputs[self.caller]})["status"],
                         "pending_evidence")
        for receipts in ([self.receipt, self.receipt], [{"missing": "Missing published receipt."}], []):
            self.assertEqual(self.decision(receipts=receipts)["status"], "pending_evidence")
        self.assertEqual(self.decision(path=False)["status"], "pending_evidence")
        partial = dict(self.receipt)
        del partial["caller"]
        self.assertEqual(self.decision(receipts=[partial])["status"], "pending_evidence")

    def test_passing_names_require_the_sources_at_the_tested_revision(self):
        receipt = {**self.receipt, "tested_revision": SOURCE}
        self.assertEqual(self.decision(receipts=[receipt])["status"], "pending_evidence")
        receipt = {**self.receipt, "runs": [{"command": "cargo test", "passed_tests": []}]}
        self.assertEqual(self.decision(receipts=[receipt])["status"], "pending_evidence")

    def test_original_bytes_carry_the_original_open_span(self):
        inputs = {self.caller: document(SOURCE, self.caller)}
        result = self.decision(inputs=inputs, receipts=[])
        self.assertEqual(result["status"], "carried_open")
        self.assertEqual(result["evidence"], self.finding["evidence"])

    def test_edited_review_is_bound_to_one_id_path_and_digest(self):
        sha = census.digest(self.inputs[self.caller])
        review = {"path": self.caller, "evidence": self.receipt["evidence"], "reason": "Test review"}
        bound = {(self.fid, sha): review}
        self.assertEqual(self.decision(receipts=[], reviews=bound)["status"], "revalidated_open")
        out_of_bounds = {**review, "evidence": {**review["evidence"], "end_line": 99_999}}
        for wrong in ({(self.fid, sha): out_of_bounds}, {("other-id", sha): review}, {(self.fid, "stale"): review},
                      {(self.fid, sha): {**review, "path": "wrong.rs"}}):
            self.assertEqual(self.decision(receipts=[], reviews=wrong)["status"], "pending_evidence")


class CargoRouteTests(unittest.TestCase):
    def test_isolated_workspace_module_and_unrouted_file(self):
        manifest = b'[package]\nname="app"\nversion="0.1.0"\nedition="2021"\n'
        files = {
            "Cargo.toml": b'[workspace]\nmembers=["app"]\nexclude=["side"]\nresolver="2"\n',
            "app/Cargo.toml": manifest,
            "app/src/lib.rs": b"mod nested;\n",
            "app/src/nested.rs": b"",
            "side/Cargo.toml": manifest.replace(b'"app"', b'"side"') + b"[workspace]\n",
            "side/src/lib.rs": b"",
            "unrouted.rs": b"",
        }
        result, summary = routes({"code/rust/" + p: d for p, d in files.items()}, EDITION)
        def member(path):
            [binding] = result["code/rust/" + path]["memberships"]
            return binding["scope"], binding["route"]
        self.assertEqual(member("app/src/lib.rs"), ("main_workspace", "target_root"))
        self.assertEqual(member("app/src/nested.rs"), ("main_workspace", "syntactic_reference"))
        self.assertEqual(member("side/src/lib.rs"), ("standalone_workspace", "target_root"))
        self.assertEqual(result["code/rust/unrouted.rs"]["memberships"], [])
        self.assertEqual(summary["files_by_workspace_scope"]["unrouted"], 1)


if __name__ == "__main__":
    unittest.main()

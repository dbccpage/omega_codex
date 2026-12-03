import unittest

from mixed_declarations import COLUMNS, declaration_report, load_decisions


class MixedDeclarationTests(unittest.TestCase):
    path = "lean4/Report.lean"
    owner = "fm/lean/Math/Report.lean"
    digest = "a" * 64
    key = (path, "Report.f", 3, 5)

    def setUp(self):
        self.row = {"git_blob": "original", "sha256": self.digest, "syntax_status": "stock_diagnostics",
                    "stock_parser_errors": 1, "elaboration": {"status": "not_run"},
                    "review": {"reason": "Extract f and retain the caller.", "evidence": self.path}, "declarations": [
                        {"line": 3, "end_line": 5, "name": "Report.f", "kind": "definition"},
                        {"line": 9, "end_line": 10, "name": "Report.f", "kind": "definition"}]}
        self.decision = {"sha256": self.digest, "action": "propose_extraction", "owner": self.owner}

    def report(self, blobs, moves=None, decisions=None):
        return declaration_report({self.path: self.row}, {self.key: self.decision} if decisions is None else decisions,
                                  blobs, moves or {})[0]

    def test_selects_only_the_reviewed_span_and_keeps_parse_diagnostics(self):
        row = self.report({self.path: "original", self.owner: "original"})
        self.assertEqual([d["action"] for d in row["declarations"]], ["propose_extraction", "unreviewed"])
        self.assertEqual(row["stock_parser_errors"], 1)
        self.assertEqual(row["elaboration"], "not_run")

    def test_withholds_decision_after_change_or_loss_and_honors_registered_move(self):
        for blobs, state in (({self.path: "changed"}, "changed_source"), ({self.owner: "original"}, "missing_source")):
            row = self.report(blobs)
            self.assertEqual(row["source_state"], state)
            self.assertEqual(row["declarations"][0]["action"], "needs_revalidation")
        self.decision.update(action="retain_with_caller", owner=self.path)
        row = self.report({self.owner: "original"}, {self.path: self.owner})
        self.assertEqual(row["source_state"], "registered_move")
        self.assertEqual(row["declarations"][0]["owner"], self.owner)

    def test_refuses_a_stale_digest_or_an_unknown_declaration(self):
        self.decision["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "mismatched source digest"):
            self.report({self.path: "original"})
        with self.assertRaisesRegex(ValueError, "no matching mixed source declaration"):
            self.report({}, decisions={(self.path, "Report.other", 3, 5): self.decision})
        self.row["declarations"].clear()
        self.assertEqual(self.report({}, decisions={})["declarations"], [])

    def test_ledger_rejects_duplicate_rows_and_invalid_owners(self):
        header = "\t".join(COLUMNS) + "\n"
        row = "\t".join((self.path, self.digest, "3", "5", "Report.f", "propose_extraction", self.owner)) + "\n"
        self.assertEqual(load_decisions((header + row).encode())[self.key]["owner"], self.owner)
        for bad in (row + row, row.replace(self.owner, "fm/lean/Math/../other.lean"),
                    row.replace("propose_extraction", "retain_with_caller")):
            with self.assertRaises(ValueError):
                load_decisions((header + bad).encode())


if __name__ == "__main__":
    unittest.main()

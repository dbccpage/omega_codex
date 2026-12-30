import hashlib
import json
import unittest

from build_reconstruction_edition import added_spine_claims, discharge_edits, has_receipt


class DischargeOwnerTest(unittest.TestCase):
    def test_historical_bridge_needs_its_own_theorem(self):
        source = b"theorem t : True := trivial"
        receipt = {"verified": True, "source": "S.lean", "source_sha256": hashlib.sha256(source).hexdigest(),
                   "dependencies": {"t": []}}
        files = {"r.json": json.dumps(receipt), "S.lean": source}
        inventory = {"S": {"receipt": "r.json", "source": "S.lean"}}
        owner = {"bucket": "DERIVED", "artifacts": {"lean_file": "S.lean", "lean_module": "S",
                 "receipt_json": "r.json", "lean_theorems": ["t"]}}
        nodes = {"d": owner, "o": {"status_detail": "DISCHARGED_PROOF_OBLIGATION"}}
        old = {"from": "d", "to": "o", "kind": "motivates_bridge"}
        new = {**old, "kind": "extends_to"}
        verify = lambda n: has_receipt(n, inventory, files.__getitem__)
        self.assertEqual(discharge_edits([old], [new], nodes, verify), [(0, new)])
        for artifacts in ({"rust_checks": ["check.rs"]}, {**owner["artifacts"], "lean_theorems": ["other"]}):
            with self.subTest(artifacts=artifacts), self.assertRaises(ValueError):
                discharge_edits([old], [new], {**nodes, "d": {**owner, "artifacts": artifacts}}, verify)
        files["S.lean"] += b" -- modified"
        self.assertFalse(verify(owner))


class SpineClaimTest(unittest.TestCase):
    def test_edition_claim_keeps_its_own_sources(self):
        old = {"rungs": [{"key": "R1"}], "assignments": {"DER-1": "R1"}}
        base = {"spine": old, "nodes": {"DER-1": {}}, "claims": {}}
        current = {**old, "assignments": {**old["assignments"], "DER-2": "R1"}}
        nodes = {"DER-2": dict(title="Local edge", statement="Two positions.", code="LOCAL",
                               bucket="DERIVED", status_detail="LEAN4_VERIFIED")}
        anchor = '<a id="der-2"></a>'
        row = f"{anchor}\n## DER-2 · Local edge\n**DERIVED** · `LEAN4_VERIFIED` · Floor\nTwo positions."
        files = {"atlas/000-ATLAS-DAG/atlas_claim_ledger.md": row.encode(), "atlas/000-ATLAS-DAG/atlas.md": anchor.encode()}
        claim = added_spine_claims(base, current, nodes, files.__getitem__)["DER-2"]
        self.assertEqual((claim["rung"], claim["claim_id"], claim["ledger_lines"]), ("R1", "DER-2", 1))
        with self.assertRaisesRegex(ValueError, "historical spine"):
            added_spine_claims(base, {**current, "assignments": {"DER-2": "R1"}}, nodes, files.__getitem__)
        files["atlas/000-ATLAS-DAG/atlas_claim_ledger.md"] = row.replace("Two positions.", "One.").encode()
        with self.assertRaisesRegex(ValueError, "Ledger entry differs"):
            added_spine_claims(base, current, nodes, files.__getitem__)


if __name__ == "__main__":
    unittest.main()

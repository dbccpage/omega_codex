import hashlib
import json
import unittest

from build_reconstruction_edition import discharge_edits, has_receipt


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


if __name__ == "__main__":
    unittest.main()

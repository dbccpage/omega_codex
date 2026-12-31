"""Shared Python/Rust export-ir-v2 schema contract (ALEPHIR_REFACTOR_002 F05).

The same cases file is read by the Rust test in
`src/alephir/src/domain/export_record.rs`; both must accept and refuse the
same records.
"""
import copy
import json
import unittest
from pathlib import Path

from aleph_ir.domain.export_ir_v2 import UnsupportedRecordAuthority, check_record_schema

CASES = Path(__file__).parent / "fixtures" / "export_ir_v2" / "schema_contract_cases.json"


def build(doc, case):
    record = copy.deepcopy(doc["bases"][case["base"]])
    for key, value in case.get("set", {}).items():
        *path, last = key.split(".")
        target = record
        for part in path:
            target = target[part]
        if value == "__delete__":
            target.pop(last, None)
        else:
            target[last] = value
    return record


class SchemaContract(unittest.TestCase):
    def test_shared_cases(self):
        doc = json.loads(CASES.read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(doc["cases"]), 25)
        for case in doc["cases"]:
            with self.subTest(case=case["name"]):
                record = build(doc, case)
                # "accept-rust-only": a shared-dag/v1 record, which the Rust
                # engine accepts and Python refuses as unsupported-representation.
                if case["expect"] == "accept":
                    check_record_schema(record)
                else:
                    with self.assertRaises(UnsupportedRecordAuthority):
                        check_record_schema(record)

    def test_not_an_object_refused(self):
        for bad in ([], "x", None, 3):
            with self.assertRaises(UnsupportedRecordAuthority):
                check_record_schema(bad)


if __name__ == "__main__":
    unittest.main()

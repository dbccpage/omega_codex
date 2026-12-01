"""Coherently re-seal altered indexes, then check their declaration evidence."""
import copy
import gzip
import hashlib
import json
import unittest
from pathlib import Path
from unittest.mock import patch

from audit_lean_sources import PACKAGE, check_declaration_view


class DeclarationReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((PACKAGE / "flat_sources.json").read_bytes())
        cls.artifact = PACKAGE / "spine_declarations.json.gz"
        cls.raw = gzip.decompress(cls.artifact.read_bytes())

    def check_resealed(self, data):
        raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()
        compressed = gzip.compress(raw, compresslevel=1, mtime=0)
        manifest = copy.deepcopy(self.manifest)
        manifest["declaration_view"].update(
            sha256=hashlib.sha256(compressed).hexdigest(),
            uncompressed_sha256=hashlib.sha256(raw).hexdigest(),
            uncompressed_bytes=len(raw),
            compressed_bytes=len(compressed),
            declarations=len(data["declarations"]),
            modules=len(data["modules"]),
            named_endpoints=len(data["endpoints"]),
        )
        read_bytes = Path.read_bytes

        def read(path):
            return compressed if path == self.artifact else read_bytes(path)

        with patch.object(Path, "read_bytes", read):
            check_declaration_view(PACKAGE, manifest)

    def test_original_passes(self):
        check_declaration_view(PACKAGE, self.manifest)

    def test_negative_and_boolean_edge_ids_are_rejected(self):
        data = json.loads(self.raw)
        rule = next(row["recursor_rules"][0] for row in data["declarations"] if row["recursor_rules"])
        for bad in (-1, False, len(data["endpoints"])):
            with self.subTest(bad=bad):
                rule[1].append(bad)
                with self.assertRaisesRegex(ValueError, "Invalid declaration endpoint ID"):
                    self.check_resealed(data)
                rule[1].pop()

    def test_in_range_dependency_substitution_fails_selected_kernel_witness(self):
        data = json.loads(self.raw)
        endpoints = data["endpoints"]
        owner = "InverseMaps"
        subject = endpoints.index([owner, "PresentationNaturality.Bij.fwd_injective"])
        old = endpoints.index([owner, "PresentationNaturality.Bij.fwd"])
        replacement = endpoints.index([owner, "PresentationNaturality.Bij.trans"])
        uses = next(row["body_uses"] for row in data["declarations"] if row["id"] == subject)
        self.assertNotIn(replacement, uses)
        uses[uses.index(old)] = replacement
        with self.assertRaisesRegex(ValueError, "Selected kernel body_uses differ"):
            self.check_resealed(data)

    def test_changed_module_source_cannot_be_rebound_to_another_module(self):
        data = json.loads(self.raw)
        data["modules"]["InverseMaps"] = data["modules"]["PrimDiff"].copy()
        with self.assertRaisesRegex(ValueError, "source or object identity differs: InverseMaps"):
            self.check_resealed(data)

    def test_required_module_cannot_be_removed_with_its_rows_and_updated_count(self):
        data = json.loads(self.raw)
        del data["modules"]["FiniteQM"]
        data["declarations"] = [
            row for row in data["declarations"] if data["endpoints"][row["id"]][0] != "FiniteQM"
        ]
        with self.assertRaisesRegex(ValueError, "module coverage"):
            self.check_resealed(data)

    def test_exporter_and_uncompressed_bytes_are_checked(self):
        for field, message in (("source_exporter_sha256", "Declaration exporter"),
                               ("uncompressed_sha256", "Uncompressed declaration export")):
            with self.subTest(field=field):
                manifest = copy.deepcopy(self.manifest)
                manifest["declaration_view"][field] = "0" * 64
                with self.assertRaisesRegex(ValueError, message):
                    check_declaration_view(PACKAGE, manifest)


if __name__ == "__main__":
    unittest.main()

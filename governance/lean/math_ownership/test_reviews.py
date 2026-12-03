import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from audit import (DAG_INDEX, FORMER_MUB_SOURCE_MAP, MUB_SOURCE_MAP, RECEIPT_RELOCATIONS,
                   REVIEW_COLUMNS, REVIEW_INPUT, check_review_evidence, evidence_by_path,
                   load_reviews, math_review_destinations, mub_evidence, review)
from caqd import replay
from compare_moves import read_checkpoint


class CaqdReplayTests(unittest.TestCase):
    def test_frozen_receipt_cannot_omit_a_helper_outside_the_audit_fixture(self):
        prior = replay.HISTORY / "po_caqd_error_bound_verification.json"
        shortened = json.loads(prior.read_bytes())
        del shortened["dependencies"]["sumEdgeRates_le"]
        shortened["theorems_checked"] = len(shortened["dependencies"])
        read_bytes = Path.read_bytes

        def read_receipt(path):
            if path == prior:
                return json.dumps(shortened).encode("utf-8")
            return read_bytes(path)

        with patch.object(Path, "read_bytes", read_receipt):
            with self.assertRaisesRegex(ValueError, "Historical receipt differs"):
                replay.reviewed_sources()


class ReviewLedgerTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.header = "\t".join(REVIEW_COLUMNS) + "\n"
        self.row = "\t".join(("lean4/A.lean", "a" * 64, "relocate_math",
                              "fm/lean/math/A.lean", "Finite sum", "lakefile.toml#A")) + "\n"
        (self.root / "reviews.tsv").write_text(self.header + self.row, encoding="utf-8")
        self.subject = self.root / "reviews" / "algebra.tsv"
        self.subject.parent.mkdir()

    def test_combines_distinct_decisions_and_checks_the_reviewed_digest(self):
        initial = load_reviews(self.root)
        self.assertEqual(list(initial), ["lean4/A.lean"])
        self.subject.write_text(self.header + self.row.replace("A.lean", "B.lean"), encoding="utf-8")
        combined = load_reviews(self.root)
        self.assertEqual(combined["lean4/A.lean"], initial["lean4/A.lean"])
        path = "lean4/B.lean"
        self.assertEqual(review(path, "a" * 64, [], combined, {})["status"], "reviewed")
        self.assertEqual(review(path, "b" * 64, [], combined, {})["status"], "stale")

    def test_refuses_duplicate_ownership_across_ledgers(self):
        self.subject.write_text(self.header + self.row, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "multiple review decisions for lean4/A.lean"):
            load_reviews(self.root)

    def test_math_destinations_follow_the_selected_tree_and_preserve_the_frozen_review(self):
        old = "fm/lean/math/projection_obstruction/caqd/Core.lean"
        result = {"lean4/Core.lean": {"canonical_path": old},
                  "lean4/Planned.lean": {"canonical_path": "fm/lean/math/mub/Tfqm/Planned.lean"}}
        with patch("audit.git", return_value=b"fm\0fm/lean\0"):
            self.assertEqual(math_review_destinations("prior", result), result)
        current = b"fm/lean/Math\0fm/lean/Math/ProjectionObstruction\0fm/lean/Math/ProjectionObstruction/CAQD\0"
        with patch("audit.git", return_value=current):
            moved = math_review_destinations("current", result)
            self.assertEqual(moved["lean4/Core.lean"]["canonical_path"], "fm/lean/Math/ProjectionObstruction/CAQD/Core.lean")
            self.assertEqual(moved["lean4/Planned.lean"]["canonical_path"], "fm/lean/Math/MUB/Tfqm/Planned.lean")
        self.assertEqual(result["lean4/Core.lean"]["canonical_path"], old)
        with patch("audit.git", return_value=current + b"fm/lean/Math/ProjectionObstruction/Caqd\0"):
            with self.assertRaisesRegex(ValueError, "Ambiguous math directory spellings"):
                math_review_destinations("ambiguous", result)

    def test_refuses_damaged_subject_rows(self):
        cases = [("path\treason\n", "unexpected review columns"),
                 (self.header + "lean4/B.lean\n", "incomplete or extra"),
                 (self.header + self.row.rstrip("\n") + "\textra\n", "incomplete or extra"),
                 (self.header + self.row.replace("Finite sum", "  "), "incomplete or extra"),
                 (self.header + self.row.replace("a" * 64, "z" * 64), "invalid SHA-256"),
                 (self.header + self.row.replace("relocate_math", "relcoate_math"), "unknown disposition")]
        for contents, message in cases:
            with self.subTest(message=message):
                self.subject.write_text(contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    load_reviews(self.root)

    def test_checks_source_home_and_evidence_paths(self):
        cases = [
            (self.row.replace("lean4/A.lean", "lean4/../lean4/A.lean", 1), "invalid Lean source path"),
            (self.row.replace("fm/lean/math/A.lean", "fm/lean/math/../../A.lean"), "invalid canonical path"),
            (self.row.replace("fm/lean/math/A.lean", "fm/lean/A.lean"), "not a valid home"),
            (self.row.replace("relocate_math", "retain_verification_fixture"), "not a valid home"),
            (self.row.replace("lakefile.toml#A", "../lakefile.toml#A"), "invalid evidence reference"),
        ]
        for contents, message in cases:
            with self.subTest(message=message):
                (self.root / "reviews.tsv").write_text(self.header + contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    load_reviews(self.root)
        (self.root / "reviews.tsv").write_text(self.header + self.row, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "source outside the review input"):
            load_reviews(self.root, {"lean4/B.lean"})

    def test_changed_shared_owner_stays_stale_even_with_a_fixture(self):
        decisions = load_reviews(self.root)
        path = "lean4/A.lean"
        row = decisions[path]
        row.update(disposition="retain_shared_implementation", canonical_path="fm/lean/A.lean")
        fixture = {"role": "challenge", "dag_node": "TEST"}
        self.assertEqual(review(path, row["sha256"], [row["canonical_path"]], decisions, {})["status"], "reviewed")
        self.assertEqual(review(path, row["sha256"], [], decisions, {}, fixture)["status"], "stale")
        self.assertEqual(review(path, "b" * 64, [row["canonical_path"]], decisions, {}, fixture)["status"], "stale")
        row["canonical_path"] = path
        self.assertEqual(review(path, row["sha256"], [], decisions, {})["status"], "reviewed")

    def test_receipt_requires_matching_bytes_at_the_original_or_registered_dependency_path(self):
        source = "lean4/Reasoning.lean"
        original = "lean4/Computation/Core.lean"
        destination = "fm/lean/Math/Computation/Core.lean"
        receipt_path = "receipts/Reasoning.json"
        body = b"def core := 1\n"
        expected = hashlib.sha256(body).hexdigest()
        pin = "leanprover/lean4:v4.33.0"
        receipt = {"source": source, "source_sha256": "a" * 64, "verified": True,
                   "toolchain": pin, "direct_imports": {original: expected},
                   "import_closure": {original: expected}}
        for name, contents in {
            DAG_INDEX: json.dumps([{"source": source, "module": "Reasoning", "receipt": receipt_path}]),
            receipt_path: json.dumps(receipt), MUB_SOURCE_MAP: "original_path\tcurrent_path\tsha256\n",
            RECEIPT_RELOCATIONS: json.dumps({original: destination}),
        }.items():
            file = self.root / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(contents, encoding="utf-8")
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)

        def recorded():
            subprocess.run(["git", "add", "-A"], cwd=self.root, check=True)
            tree = subprocess.check_output(["git", "write-tree"], cwd=self.root, text=True).strip()
            return evidence_by_path(tree, {source: "a" * 64}, {".": pin})[1].get(source, [])

        moved = self.root / destination
        moved.parent.mkdir(parents=True)
        with patch("audit.REPO", self.root):
            self.assertEqual(recorded(), [])
            moved.write_bytes(body)
            self.assertEqual(recorded(), [receipt_path])
            moved.write_bytes(b"def core := 2\n")
            self.assertEqual(recorded(), [])
            moved.write_bytes(body)
            old = self.root / original
            old.parent.mkdir(parents=True)
            old.write_bytes(b"def core := 3\n")
            self.assertEqual(recorded(), [])
            (self.root / RECEIPT_RELOCATIONS).unlink()
            old.write_bytes(body)
            self.assertEqual(recorded(), [receipt_path])
            old.unlink()
            self.assertEqual(recorded(), [])

    def test_pinned_mub_maps_supply_the_reviewed_path_and_digest(self):
        path = "lean4/Tfqm/Pairing.lean"
        digest = "a" * 64
        old = "fm/lean/mub/Tfqm/Pairing.lean"
        new = "fm/lean/MUB/Pairing.lean"
        decision = {"sha256": digest, "disposition": "reuse_existing_math_source",
                    "canonical_path": old, "reason": "Reviewed reuse", "evidence": FORMER_MUB_SOURCE_MAP}
        header = "original_path\tcurrent_path\tsha256\trole\tdisposition\n"
        for reference, target in [(FORMER_MUB_SOURCE_MAP, old), (MUB_SOURCE_MAP, new)]:
            with self.subTest(reference=reference):
                data = (header + f"{path}\t{target}\t{digest}\tTFQM source\thistorical package path retained\n").encode()
                with patch("audit.pinned_blobs", return_value=[(reference, data)]):
                    matches = mub_evidence("snapshot", {path: digest, target: digest})
                    self.assertFalse(mub_evidence("snapshot", {path: "b" * 64, target: digest}))
                result = review(path, digest, [target], {path: decision}, matches)
                self.assertEqual((result["status"], result["canonical_path"], result["evidence"]),
                                 ("reviewed", target, reference))
                self.assertEqual(review(path, digest, [], {path: decision}, matches)["status"], "stale")
                self.assertEqual(review(path, digest, [target], {path: decision}, {})["status"], "stale")
                self.assertEqual(review(path, "b" * 64, [target], {path: decision}, matches)["status"], "stale")
                wrong = {**decision, "canonical_path": "fm/lean/mub/Other/Pairing.lean"}
                self.assertEqual(review(path, digest, [target], {path: wrong}, matches)["status"], "stale")
        self.assertEqual(decision["canonical_path"], old)
        self.assertEqual(decision["evidence"], FORMER_MUB_SOURCE_MAP)

    def test_historical_mub_review_requires_its_indexed_copy(self):
        path = "lean4/Tfqm/CompositionTensorMub.lean"
        digest = "a" * 64
        decision = {"sha256": digest, "disposition": "preserve_historical", "canonical_path": path,
                    "reason": "The index records a byte-identical copy", "evidence": FORMER_MUB_SOURCE_MAP}
        for reference, target in [(FORMER_MUB_SOURCE_MAP, "fm/lean/mub/Tfqm/CompositionTensorMub.lean"),
                                  (MUB_SOURCE_MAP, "fm/lean/MUB/CompositionTensorMub.lean")]:
            data = ("original_path\tcurrent_path\tsha256\trole\tdisposition\n"
                    f"{path}\t{target}\t{digest}\tTFQM source\thistorical package path retained\n").encode()
            cases = [({target: digest}, "reviewed"), ({}, "stale"), ({target: "b" * 64}, "stale")]
            with patch("audit.pinned_blobs", return_value=[(reference, data)]):
                for copies, expected in cases:
                    with self.subTest(reference=reference, copies=copies):
                        matches = mub_evidence("snapshot", {path: digest, **copies})
                        result = review(path, digest, [], {path: decision}, matches)
                        self.assertEqual(result["status"], expected)

    def test_rejects_ambiguous_or_missing_mub_source_maps(self):
        for maps in ([], [(FORMER_MUB_SOURCE_MAP, b""), (MUB_SOURCE_MAP, b"")]):
            with self.subTest(maps=maps), patch("audit.pinned_blobs", return_value=maps):
                with self.assertRaisesRegex(ValueError, "Expected one MUB source map"):
                    mub_evidence("snapshot", {})

    def test_rejects_broken_evidence_and_lake_targets(self):
        for ref, message in [("lakefile.toml#MissingOwnershipTarget", "Unknown Lake target"),
                             ("governance/no-such-ownership-evidence.json", "Missing review evidence")]:
            with self.subTest(ref=ref), self.assertRaisesRegex(ValueError, message):
                check_review_evidence("HEAD", {"lean4/A.lean": {"evidence": ref}})

    def test_checkpoint_validates_source_sha_independently_of_catalogue_hash(self):
        path, data = "lean4/A.lean", b"def a := 0\n"
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        row = {"path": path, "revision": REVIEW_INPUT, "git_blob": blob, "sha256": "a" * 64}
        contents = (json.dumps(row) + "\n").encode()
        (self.root / "catalog.jsonl").write_bytes(contents)
        (self.root / "summary.json").write_text(json.dumps({
            "revision": REVIEW_INPUT, "paths": 1, "catalog_sha256": hashlib.sha256(contents).hexdigest(),
        }), encoding="utf-8")
        with patch("compare_moves.tree", return_value=[(path, "100644", "blob", blob)]), \
                patch("compare_moves.pinned_blobs", return_value=[(path, data)]), \
                self.assertRaisesRegex(ValueError, "SHA-256 differs from pinned source"):
            read_checkpoint(self.root)

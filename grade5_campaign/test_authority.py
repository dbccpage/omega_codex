"""Copies can be inspected offline; only the original shared ledger can authorize spending."""

import contextlib
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from . import providers, state
from .__main__ import DEFAULT_INDEX, checkpoint, import_index, index_entries
from .packet import GRAPH, digest, encode


class AuthorityTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.primary = self.base / "primary"
        self.primary.mkdir()
        self.journal = self.primary / "journal.sqlite"
        with contextlib.closing(state.open_db(self.journal, "synthetic")) as db:
            meta = dict(db.execute("SELECT k,v FROM meta"))
        lock = self.primary / "coordinator.lock"
        lock.touch(mode=0o600)
        anchor = self.base / "anchor.json"
        anchor.write_bytes(
            encode(
                {
                    **meta,
                    "directory_inode": self.primary.stat().st_ino,
                    "journal_inode": self.journal.stat().st_ino,
                    "device": self.journal.stat().st_dev,
                    "lock_inode": lock.stat().st_ino,
                }
            )
        )
        self.anchor_patch = patch.object(state, "AUTHORITY", anchor)
        self.anchor_patch.start()
        self.addCleanup(self.anchor_patch.stop)

    def test_typo_prevents_creation_and_checkpoint_cannot_spend(self):
        missing = self.base / "typo" / "journal.sqlite"
        with (
            self.assertRaisesRegex(ValueError, "missing"),
            state.authoritative_db(missing, "synthetic"),
        ):
            self.fail("opened missing primary")
        self.assertFalse(missing.parent.exists())
        copy = self.base / "archive" / "journal.sqlite"
        with state.authoritative_db(self.journal, "synthetic") as db:
            checkpoint(db, copy)
        (copy.parent / "coordinator.lock").touch()
        with (
            self.assertRaisesRegex(ValueError, "copied or stale"),
            state.authoritative_db(copy, "synthetic"),
        ):
            self.fail("opened copied primary")
        with (
            contextlib.closing(state.open_db(copy, "synthetic")) as db,
            self.assertRaisesRegex(ValueError, "checkpoint"),
        ):
            state.begin(
                db, "A", "propose", providers.ROUTES["astra"], b"{}", "d", 30, 50
            )

    def test_directory_move_preserves_exclusivity_and_blocks_an_unmarked_stale_copy(
        self,
    ):
        stale = self.base / "stale"
        shutil.copytree(self.primary, stale)
        with (
            self.assertRaisesRegex(ValueError, "copied or stale"),
            state.authoritative_db(stale / "journal.sqlite", "synthetic"),
        ):
            self.fail("opened binary copy")
        dest = self.base / "live"
        with (
            state.authoritative_db(self.journal, "synthetic"),
            self.assertRaisesRegex(ValueError, "storage is in use"),
        ):
            state.handoff(self.journal, dest, "synthetic")
        state.handoff(self.journal, dest, "synthetic")
        with state.authoritative_db(dest / "journal.sqlite", "synthetic") as db:
            state.require_authority(db)
        with (
            self.assertRaisesRegex(ValueError, "missing"),
            state.authoritative_db(self.journal, "synthetic"),
        ):
            self.fail("old path usable")


class SupportTests(unittest.TestCase):
    def test_release_pins_cannot_drift_or_be_omitted(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            idx = root / DEFAULT_INDEX
            idx.parent.mkdir(parents=True)
            (root / GRAPH).write_bytes(encode({"jobs": [{"id": "05-A"}]}))
            proof = root / "proof.lean"
            proof.write_text("theorem proof : True := True.intro")
            artifact = idx.parent / "evidence.md"
            artifact.write_text("checked residual")
            dag = root / "dag/derivation_dag.json"
            node = {
                "id": "OWE-05",
                "bucket": "OWED",
                "statement": "distinguish",
                "holds_on": ["terms"],
            }
            edge = {"to": "OWE-05", "from": "X"}
            dag.write_bytes(encode({"nodes": [node], "edges": [edge]}))
            claim = digest(
                encode(
                    {
                        "statement": "distinguish",
                        "holds_on": ["terms"],
                        "incoming": [edge],
                    }
                )
            )
            receipt = {
                "job": "05-A",
                "artifact_sha256": digest(artifact.read_bytes()),
                "graph_sha256": "sha",
                "checker": "checker",
                "command": ["check"],
                "checker_version": "1",
                "exit_code": 0,
                "statement": "statement",
                "remaining": [],
                "evidence": "finite-check",
            }
            row = {
                "job": "05-A",
                "artifact": "evidence.md",
                "support": {"proof.lean": digest(proof.read_bytes())},
                "dag_claim_sha256": claim,
                "receipt": receipt,
            }
            idx.write_bytes(encode([row]))
            with contextlib.closing(
                state.open_db(root / "fixture.sqlite", "sha")
            ) as db:
                import_index(db, {"05-A": {"requires": []}}, "sha", idx, root)
                pins = json.loads(
                    db.execute("select pins from receipt_provenance").fetchone()[0]
                )
                self.assertEqual(
                    pins, {"support": row["support"], "dag_claim_sha256": claim}
                )
            proof.write_text("changed")
            with self.assertRaisesRegex(ValueError, "support changed"):
                list(index_entries(idx, root, "05-A"))
            row["support"]["proof.lean"] = digest(proof.read_bytes())
            idx.write_bytes(encode([row]))
            node["holds_on"] = []
            dag.write_bytes(encode({"nodes": [node], "edges": [edge]}))
            with self.assertRaisesRegex(ValueError, "DAG claim changed"):
                list(index_entries(idx, root, "05-A"))
            del row["dag_claim_sha256"]
            idx.write_bytes(encode([row]))
            with self.assertRaisesRegex(ValueError, "lacks source bindings"):
                list(index_entries(idx, root, "05-A"))

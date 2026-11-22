"""A verified new report may advance the active evidence without rewriting old research."""

import contextlib
import io
import tempfile
import unittest
from pathlib import Path

from . import providers
from .__main__ import DEFAULT_INDEX, import_index
from .packet import GRAPH, digest, encode
from .runner import finish, make_request, run
from .state import begin, history, incoming, open_db, used
from .test_runner import candidate, job


class EvidenceVersions(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.jobs = {j["id"]: j for j in (job("05-A"), job("05-B", ["05-A"]))}
        self.graph = {
            "jobs": list(self.jobs.values()),
            "source_groups": {
                "math": {
                    "sources": [],
                    "terms": "contract",
                    "existing_controls": "control",
                }
            },
        }
        self.index = self.root / DEFAULT_INDEX
        self.index.parent.mkdir(parents=True)
        (self.root / GRAPH).write_bytes(encode(self.graph))
        node = {
            "id": "OWE-05",
            "statement": "question",
            "bucket": "OWED",
            "holds_on": [],
        }
        (self.root / "dag/derivation_dag.json").write_bytes(
            encode({"nodes": [node], "edges": []})
        )
        self.claim = digest(
            encode({"statement": "question", "holds_on": [], "incoming": []})
        )
        self.graph_sha = digest(encode(self.graph))
        self.db = open_db(self.root / "fixture.sqlite", self.graph_sha)
        self.addCleanup(self.db.close)

    def publish(self, body):
        entries = []
        for id in self.jobs:
            file = self.index.parent / (id + ".md")
            file.write_text(body if id == "05-A" else "other checked input")
            h = digest(file.read_bytes())
            r = {
                "job": id,
                "statement": "checked proposition",
                "remaining": [],
                "checker": "host",
                "command": ["check"],
                "exit_code": 0,
                "checker_version": "1",
                "evidence": "finite-check",
                "artifact_sha256": h,
                "graph_sha256": self.graph_sha,
            }
            entries.append(
                {
                    "job": id,
                    "artifact": file.name,
                    "dag_claim_sha256": self.claim,
                    "support": {str(file.relative_to(self.root)): h},
                    "receipt": r,
                }
            )
        self.index.write_bytes(encode(entries))
        return entries

    def test_canonical_rebind_is_atomic_and_archives_legacy_bytes(self):
        first = self.publish("first version")
        r = first[0]["receipt"]
        self.db.execute(
            "insert into receipts values (?,?,?)", ("05-A", b"first version", encode(r))
        )
        frozen = b'{"already":"submitted"}'
        n = begin(
            self.db,
            "05-B",
            "propose",
            providers.ROUTES["sol"],
            frozen,
            "first",
            55,
            100,
        )
        old_budget = used(self.db)
        updated = self.publish("new checked bridge")
        # A noncanonical import cannot replace the prior raw claim.
        other = self.index.with_name("alternative.json")
        other.write_bytes(encode(updated))
        with self.assertRaisesRegex(ValueError, "already bound"):
            import_index(self.db, self.jobs, self.graph_sha, other, self.root)
        invalid = [dict(x) for x in updated]
        invalid[1]["support"] = {"does-not-exist.lean": "0" * 64}
        self.index.write_bytes(encode(invalid))
        with self.assertRaises(FileNotFoundError):
            import_index(self.db, self.jobs, self.graph_sha, self.index, self.root)
        self.assertFalse(history(self.db, "05-A"))
        self.assertEqual(
            self.db.execute(
                "select artifact from receipts where job='05-A'"
            ).fetchone()[0],
            b"first version",
        )
        self.index.write_bytes(encode(updated))
        import_index(self.db, self.jobs, self.graph_sha, self.index, self.root)
        transitions = history(self.db, "05-A")
        self.assertEqual(len(transitions), 1)
        prior = transitions[0]["prior"]
        current = transitions[0]["current"]
        legacy = self.db.execute(
            "select artifact,receipt,pins from receipt_versions where job=? and version=?",
            ("05-A", prior),
        ).fetchone()
        self.assertEqual(tuple(legacy), (b"first version", encode(r), None))
        self.assertEqual(
            incoming(self.db, self.jobs["05-B"])[0]["evidence_version"], current
        )
        self.assertEqual(
            self.db.execute("select request from attempts where n=?", (n,)).fetchone()[
                0
            ],
            frozen,
        )
        self.assertEqual(used(self.db), old_budget)
        import_index(self.db, self.jobs, self.graph_sha, self.index, self.root)
        self.assertEqual(len(history(self.db, "05-A")), 1)

    def test_stale_candidate_does_not_challenge_on_changed_terms(self):
        graph = self.graph
        self.publish("new")
        # Only the prerequisite has a receipt so the successor could otherwise dispatch.
        import_index(self.db, self.jobs, self.graph_sha, self.index, self.root)
        self.db.execute("delete from receipts where job='05-B'")
        route = providers.ROUTES["astra"]
        wire, old = make_request(
            route,
            "05-B",
            {},
            [{"parent": "05-A", "v": "old"}],
            [],
            "propose",
            100,
            "cid",
        )
        n = begin(self.db, "05-B", "propose", route, wire, old, 100, 1000)
        finish(self.db, n, 200, {}, encode(candidate(route)))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            run(
                self.db,
                self.root,
                self.root,
                graph,
                self.jobs,
                {"sol": "fake"},
                10000,
                1,
                100,
                set(),
                10**11,
                send=lambda *a: self.fail("old candidate would be silently reused"),
                catalog=lambda *a: {providers.ROUTES["sol"].model},
            )
        self.assertIn("SOURCE_CONTRACT_CHANGED", out.getvalue())

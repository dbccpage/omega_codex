"""Use-case unit tests with pure in-memory fake ports (zero SQLite, Git, or network I/O)."""

from __future__ import annotations

from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import unittest

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import AtlasContainer, build_exporter_parser, build_memory_parser
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import ResultCard
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases import (
    BuildPacketUseCase,
    CheckCardUseCase,
    FetchSourceUseCase,
    GetTermClusterUseCase,
    OpenAIInventoryUseCase,
    OpenAISearchUseCase,
    SearchMemoryUseCase,
    WorkQueueUseCase,
)


class FakeGitRepository:
    def __init__(self, commit_sha: str, files: dict[str, bytes]) -> None:
        self._sha = commit_sha
        self._files = files

    def resolve_commit(self, revision: str):
        del revision
        return Ok(self._sha)

    def read_blob(self, revision: str, path: str):
        del revision
        if path not in self._files:
            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"missing {path}"))
        return Ok(self._files[path])

    def list_tree_blobs(self, revision: str, paths=(), include_sizes=False):
        del revision, paths, include_sizes
        return Ok({})

    def list_staged_files(self):
        return Ok([])

    def commit_epoch(self, revision: str):
        del revision
        return Ok(0)

    def open_snapshot_blobs(self, revision: str):
        del revision
        return nullcontext(Ok(({}, lambda p: self._files[p])))


class FakeMemoryStore:
    def __init__(self, snapshot: str, cards: dict[str, dict], sections: dict[str, dict], claim_sections=None) -> None:
        self.snapshot = snapshot
        self.cards = cards
        self.sections = sections
        self.claim_sections = claim_sections or []

    def resolve_snapshot(self, requested=None):
        if requested and requested != self.snapshot:
            return Err(Refusal(AtlasErrorCode.UNKNOWN_SNAPSHOT, f"Unknown snapshot revision: {requested!r}"))
        return Ok(self.snapshot)

    def get_result(self, identifier: str, snapshot=None, follow_discharge: bool = True):
        del snapshot, follow_discharge
        card = self.cards.get(identifier.upper())
        if not card:
            return Ok({"found": False, "query": identifier, "snapshot_revision": self.snapshot})
        return Ok(
            {
                "found": True,
                "matched_via": "result_id",
                "snapshot_revision": self.snapshot,
                "result_card": card,
                "discharging_results": [],
            }
        )

    def get_card_by_id(self, snapshot: str, result_id: str):
        del snapshot
        return Ok(self.cards.get(result_id))

    def get_section_by_id(self, snapshot: str, section_id: str):
        del snapshot
        return Ok(self.sections.get(section_id))

    def get_dependencies(self, result_id: str, depth: int = 2, snapshot=None):
        del depth, snapshot
        nodes = {
            rid: {
                "result_id": c["result_id"],
                "title": c["title"],
                "bucket": c["bucket"],
                "status_detail": c["status_detail"],
                "effective_status": c["effective_status"],
                "holds_on": c["holds_on"],
                "discharged_by": c["discharged_by"],
            }
            for rid, c in self.cards.items()
        }
        return Ok(
            {
                "root_result_id": result_id,
                "snapshot_revision": self.snapshot,
                "depth": 1,
                "nodes": nodes,
                "edges": [],
            }
        )

    def iter_result_cards(self, snapshot=None):
        del snapshot
        return Ok((self.snapshot, [self.cards[k] for k in sorted(self.cards)]))

    def get_active_embedding_hashes(self, previous: str, current=None):
        del previous, current
        return Ok((self.snapshot, self.snapshot, set(), []))

    def get_active_claim_sections(self, snapshot, source_path: str):
        del snapshot, source_path
        return Ok((self.snapshot, self.claim_sections))

    def search(
        self,
        query: str,
        limit: int = 10,
        snapshot=None,
        include_historical: bool = False,
        subject: str | None = None,
    ):
        del limit, snapshot, include_historical
        exact = []
        for tok in query.split():
            if tok.upper() in self.cards:
                card = self.cards[tok.upper()]
                if not ResultCard.from_dict(card).matches_subject(subject):
                    continue
                exact.append(
                    {
                        "found": True,
                        "matched_via": "result_id",
                        "result_card": card,
                        "discharging_results": [],
                    }
                )
        out = {
            "query": query,
            "fts_query": query,
            "snapshot_revision": self.snapshot,
            "include_historical": False,
            "exact_matches": exact,
            "result_card_hits": [],
            "chunk_hits": [],
        }
        if subject is not None:
            out["subject_filter"] = subject
        return Ok(out)


class FakeOpenAIPort:
    def __init__(self) -> None:
        self.called = False

    def fetch_store_metadata(self, api_key: str, store_ids: list[str]):
        self.called = True
        return [{"id": sid} for sid in store_ids]

    def search_stores(self, api_key: str, query: str, store_ids: list[str], max_num_results: int):
        self.called = True
        return []

    def upload_and_attach_batch(self, api_key: str, store_id: str, items):
        del api_key
        self.called = True
        file_ids = [f"file_fake_{i}" for i in range(len(items))]
        return Ok(
            {
                "status": "SYNCED",
                "store_id": store_id,
                "batch_id": "vsfb_fake",
                "file_ids": file_ids,
                "synced_count": len(file_ids),
                "file_counts": {"completed": len(file_ids), "failed": 0},
            }
        )


def _sample_card(rid: str, status: str = "OPEN", bucket: str = "OWED") -> dict:
    return {
        "result_id": rid,
        "claim_version": "aaaa1111",
        "code": rid,
        "title": f"Title {rid}",
        "bucket": bucket,
        "status_detail": "OPEN_PROOF_OBLIGATION" if status == "OPEN" else "DERIVED",
        "effective_status": status,
        "verification_types": ["reported_by_source"],
        "tripartite_classification": "NON_PERFECTED",
        "human_reviewed": False,
        "statement": "Sample claim.",
        "holds_on": ["term_a"],
        "holds_on_definitions": {
            "term_a": [
                {"supplier_id": "OWE-01", "title": "Term A", "status_detail": "SUPPLIED_HOST_TERMS", "statement": "Base."}
            ]
        },
        "defines_terms": [],
        "discharged_by": [],
        "inference_steps": [],
        "motivation_links": [],
        "incoming_dependencies": [],
        "lean_module": None,
        "lean_file": None,
        "lean_theorems": [],
        "lean_receipt": None,
        "rust_checks": [],
        "verification_mode": "NONE",
        "receipt_binding_scope": "LEAN_OR_PROSE_ONLY",
        "evidence_state": {"lean_receipt_verified": False, "rust_check_registered": False, "rust_current_receipt": False},
        "source_spans": [],
        "negative_witnesses": [],
        "counterexamples_and_excluded_scope": [],
    }


class UseCaseRopTests(unittest.TestCase):
    def test_work_queue_and_term_cluster_rop(self) -> None:
        store = FakeMemoryStore("aaaa1111", {"OWE-51": _sample_card("OWE-51"), "DER-52": _sample_card("DER-52", "ESTABLISHED", "DERIVED")}, {})
        neg = WorkQueueUseCase(store).execute(None, None, -1)
        self.assertEqual(neg.unwrap_err().code, AtlasErrorCode.INVALID_LIMIT)

        queues = WorkQueueUseCase(store).execute(None, None, 10).unwrap()
        self.assertEqual(queues["queues"]["Q4"]["items"], [{"result_id": "OWE-51", "reason": "OPEN"}])
        self.assertEqual(queues["queues"]["Q3"]["count"], 1)

        bad_depth = GetTermClusterUseCase(store).execute("OWE-51", 3, None, [])
        self.assertEqual(bad_depth.unwrap_err().code, AtlasErrorCode.INVALID_DEPTH)

        cluster = GetTermClusterUseCase(store).execute("OWE-51", 1, None, []).unwrap()
        self.assertEqual([n["result_id"] for n in cluster["nodes"]], ["OWE-51", "DER-52"])

    def test_build_packet_and_openai_zero_budget_guard(self) -> None:
        store = FakeMemoryStore("aaaa1111", {"OWE-51": _sample_card("OWE-51")}, {})
        pkt = BuildPacketUseCase(store).execute("OWE-51", token_budget=3000, max_budget=4000).unwrap()
        self.assertLessEqual(pkt.estimated_tokens_used, 3000)
        self.assertEqual(pkt.included_result_cards[0]["result_id"], "OWE-51")

        bad_budget = BuildPacketUseCase(store).execute("OWE-51", token_budget=5000, max_budget=4000)
        self.assertEqual(bad_budget.unwrap_err().code, AtlasErrorCode.INVALID_BUDGET)

        fake_oai = FakeOpenAIPort()
        inv = OpenAIInventoryUseCase(fake_oai).execute(["vs_1"], allow_openai=False, api_key="secret").unwrap()
        srch = OpenAISearchUseCase(fake_oai).execute("q", ["vs_1"], 5, allow_openai=True, api_key="").unwrap()
        self.assertEqual(inv["status"], "PAUSED_ZERO_BUDGET_GUARD")
        self.assertEqual(srch["status"], "PAUSED_ZERO_BUDGET_GUARD")
        self.assertFalse(fake_oai.called)

    def test_fetch_source_and_check_card_rop(self) -> None:
        card_text = (
            "# OWE-51: Card\n"
            "**Statement** S\n"
            "**Holds On (Terms)** T\n"
            "**Discharges / Extends** D\n"
            "**Counterexamples / Excluded Scope** C\n"
            "**Lean / Rust / Receipt Pointers** P\n"
        ).encode("utf-8")
        digest = hashlib.sha256(card_text).hexdigest()
        git = FakeGitRepository("aaaa1111", {"dag/derivations/test.md": card_text})
        store = FakeMemoryStore(
            "aaaa1111",
            {},
            {},
            claim_sections=[(json.dumps(["OWE-51"]), json.dumps(["OWE-51: Card"]), 1, 6, digest)],
        )

        bad_span = FetchSourceUseCase(git).execute("dag/derivations/test.md", start_line=5, end_line=2)
        self.assertEqual(bad_span.unwrap_err().code, AtlasErrorCode.INVALID_LINE_SPAN)

        checked = CheckCardUseCase(store, git).execute("OWE-51", "dag/derivations/test.md", None).unwrap()
        self.assertEqual(len(checked["fields"]), 5)

    def test_work_queue_and_search_subject_filter_and_default_paths(self) -> None:
        c_aut = _sample_card("OWE-51")
        c_aut["primary_subject_code"] = "68Q45"
        c_aut["descriptive_slug"] = "turing-bridge"
        c_aut["subject_taxonomy"] = {
            "topic_review": "statement-reviewed",
            "claim_role": "open-obligation",
            "role_basis": "statement-review",
            "descriptive_slug": "turing-bridge",
            "primary_subject": {
                "key": "automata",
                "system": "MSC2020",
                "code": "68Q45",
                "label": "Formal languages and automata",
                "role": "primary",
            },
            "secondary_subjects": [],
        }
        c_other = _sample_card("OWE-52")
        c_other["subject_taxonomy"] = {
            "topic_review": "statement-reviewed",
            "claim_role": "open-obligation",
            "role_basis": "statement-review",
            "descriptive_slug": "other-claim",
            "primary_subject": {
                "key": "logic",
                "system": "MSC2020",
                "code": "03B",
                "label": "General logic",
                "role": "primary",
            },
            "secondary_subjects": [],
        }
        store = FakeMemoryStore("aaaa1111", {"OWE-51": c_aut, "OWE-52": c_other}, {})
        wq = WorkQueueUseCase(store).execute(None, "Q4", 10, subject="68Q45").unwrap()
        self.assertEqual(wq["subject_filter"], "68Q45")
        self.assertEqual(wq["queues"]["Q4"]["count"], 1)
        self.assertEqual(wq["queues"]["Q4"]["items"][0]["result_id"], "OWE-51")
        self.assertEqual(wq["queues"]["Q4"]["items"][0]["primary_subject_code"], "68Q45")

        srch = SearchMemoryUseCase(store).execute("OWE-51 OWE-52", subject="68Q45").unwrap()
        self.assertEqual([m["result_card"]["result_id"] for m in srch["exact_matches"]], ["OWE-51"])

        pkt = BuildPacketUseCase(store).execute("OWE-51", token_budget=3000, max_budget=4000).unwrap()
        self.assertIn("subject_taxonomy", pkt.included_result_cards[0])
        self.assertIn("68Q45", pkt.included_result_cards[0]["subject_taxonomy"]["primary"])

        fake_root = Path("/tmp/omega_repo_check")
        container = AtlasContainer(repo_root=fake_root)
        self.assertEqual(container.db_path, fake_root.resolve() / "apps" / "codex_search" / "omega_memory.sqlite3")
        mem_parser = build_memory_parser(default_db=container.db_path)
        parsed_build = mem_parser.parse_args(["build-db"])
        self.assertEqual(Path(parsed_build.export_dir), fake_root.resolve() / "apps" / "codex_search")
        exp_parser = build_exporter_parser()
        self.assertNotIn("build/omega_memory_export", exp_parser.format_help())


if __name__ == "__main__":
    unittest.main()

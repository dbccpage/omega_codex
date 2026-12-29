"""Operational failure Results preserve effects; programmer defects still escape."""

import hashlib
import json
import sqlite3
import zipfile
from contextlib import contextmanager

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine.moscow.operads.application.autopoiesis.harvester import AutopoieticHarvester
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.infrastructure.autopoiesis.file_harvest_vault import FileHarvestVault
from omega_engine.moscow.operads.infrastructure.autopoiesis.harvest_source import FilesystemHarvestSource
from omega_engine.moscow.operads.infrastructure.autopoiesis.json_pharmacy_adapter import (
    JsonPharmacyAdapter,
)
from omega_engine.moscow.operads.infrastructure.autopoiesis.learning_store import LearningStore
from omega_engine.moscow.operads.infrastructure.autopoiesis.markdown_skills_adapter import (
    MarkdownSkillsAdapter,
)
from omega_engine.moscow.operads.tests.autopoiesis.test_learning_loop import configured
from omega_engine.moscow.operads.tests.autopoiesis.test_learning_loop import Budget, episode_at


def harvester_at(tmp_path, vault):
    pharmacy = tmp_path / "pharmacy"
    register = tmp_path / "register.md"
    register.write_text("# Proposed\n", encoding="utf-8")
    return AutopoieticHarvester(
        vault,
        JsonPharmacyAdapter(pharmacy),
        MarkdownSkillsAdapter(register),
        source=FilesystemHarvestSource(),
    )


def test_cas_failure_keeps_preceding_objects_and_no_snapshot(tmp_path):
    source = tmp_path / "source"
    source.mkdir()
    (source / "a.txt").write_bytes(b"first")
    (source / "b.txt").write_bytes(b"second")

    class FullVault(FileHarvestVault):
        def put_file(self, content, digest):
            if content == b"second":
                return Err(AutopoiesisError("DISK_FULL", "injected exhausted disk"))
            return super().put_file(content, digest)

    vault = FullVault(tmp_path / "vault")
    result = harvester_at(tmp_path, vault).harvest_directory(
        source, "fixture", snapshot_id="partial"
    )
    assert result.is_err
    assert result.error.code == "DISK_FULL"
    assert [row["relative_path"] for row in result.error.partial["preserved_records"]] == ["a.txt"]
    assert vault.get_file(hashlib.sha256(b"first").hexdigest()).unwrap() == b"first"
    assert vault.list_snapshots().unwrap() == []
    assert (source / "b.txt").read_bytes() == b"second"


def test_corrupt_catalog_is_not_replaced_by_empty_state(tmp_path):
    adapter = JsonPharmacyAdapter(tmp_path)
    adapter.catalog_path.write_bytes(b'{"antibodies": broken')
    before = adapter.catalog_path.read_bytes()
    result = adapter.merge_antibodies(())
    assert result.error.code == "PHARMACY_CATALOG_INVALID"
    assert adapter.catalog_path.read_bytes() == before


def test_corrupt_archive_entry_is_an_error_not_absence(tmp_path):
    vault = FileHarvestVault(tmp_path)
    digest = hashlib.sha256(b"expected").hexdigest()
    with zipfile.ZipFile(vault.archive_zip_path, "w") as archive:
        archive.writestr(f"{digest[:2]}/{digest}", b"corrupt")
    try:
        assert vault.get_file(digest).error.code == "CAS_REFUSAL"
    finally:
        vault.close()


def test_clear_failure_retains_exact_removed_file_evidence(tmp_path):
    (tmp_path / "a.txt").write_bytes(b"a")
    (tmp_path / "b.txt").write_bytes(b"b")
    expected = {name + ".txt": hashlib.sha256(name.encode()).hexdigest() for name in ("a", "b")}

    class ChangedSource(FilesystemHarvestSource):
        calls = 0

        def _bytes(self, path):
            if path.name == "b.txt":
                self.calls += 1
                if self.calls == 2:
                    path.write_bytes(b"new evidence")
            return super()._bytes(path)

    result = ChangedSource().clear_verified(str(tmp_path), expected)
    assert result.error.code == "PRE_CLEAN_REFUSAL"
    assert result.error.partial["removed_files"] == ["a.txt"]
    assert not (tmp_path / "a.txt").exists()
    assert (tmp_path / "b.txt").read_bytes() == b"new evidence"


def test_learning_queue_failure_is_a_result(repo, tmp_path, store):
    service, episode, context, proposer, publisher = configured(repo, tmp_path, store)

    def unavailable():
        raise sqlite3.OperationalError("queue unavailable")

    store.connect = unavailable
    result = service.run(episode, context)
    assert result.error.code == "LEARNING_QUEUE_FAILED"
    assert result.error.partial["job_id"]
    assert proposer.calls == 0 and not publisher.calls


def test_learning_transaction_completion_failure_retains_receipt(tmp_path):
    class FailedCommitStore(LearningStore):
        @contextmanager
        def serial(self, job_id, *, retry=False):
            yield None, None
            raise sqlite3.OperationalError("commit failed")

    store = FailedCommitStore(tmp_path)
    result = store.run_serial(
        "job", lambda *_: Ok({"overall_status": "VALIDATED", "pr_url": "https://example.invalid/1"})
    )
    assert result.error.code == "LEARNING_TRANSACTION_FAILED"
    assert result.error.partial["receipt"]["pr_url"] == "https://example.invalid/1"
    assert result.error.partial["transaction_committed"] is False


def test_learning_programming_defect_escapes_without_failed_receipt(repo, tmp_path, store):
    service, episode, context, proposer, publisher = configured(repo, tmp_path, store)

    def defect(*args):
        raise TypeError("proposer implementation defect")

    proposer.propose = defect
    with pytest.raises(TypeError, match="implementation defect"):
        service.run(episode, context)
    assert not publisher.calls
    assert not (store.root / "receipts").exists()


def test_learning_operational_error_replays_typed_terminal_evidence(repo, tmp_path, store):
    service, episode, context, proposer, publisher = configured(repo, tmp_path, store)
    calls = []

    def unavailable(*args):
        calls.append(1)
        return Err(
            AutopoiesisError(
                "PROPOSER_OFFLINE", "provider unavailable", partial={"request_id": "retained"}
            )
        )

    proposer.propose = unavailable
    first = service.run(episode, context)
    second = service.run(episode, context)
    assert first.error.code == second.error.code == "PROPOSER_OFFLINE"
    assert first.error.partial["receipt"] == second.error.partial["receipt"]
    assert first.error.partial["receipt"]["partial_evidence"]["request_id"] == "retained"
    assert calls == [1] and not publisher.calls


def test_learning_rejects_corrupt_stored_receipt(repo, tmp_path, store):
    service, episode, context, proposer, publisher = configured(repo, tmp_path, store)
    job_id = store.enqueue(episode).unwrap()
    with store.connect() as database:
        database.execute("UPDATE jobs SET status='FAILED', receipt='[]' WHERE id=?", (job_id,))
    result = service.run(episode, context)
    assert result.error.code == "LEARNING_RECEIPT_INVALID"
    assert proposer.calls == 0 and not publisher.calls


def test_completion_does_not_present_failed_commit_as_validated():
    from omega_engine.moscow.operads.infrastructure.autopoiesis.learning_completion import (
        LearningCompletion,
    )

    result = Err(
        AutopoiesisError(
            "LEARNING_TRANSACTION_FAILED",
            "commit failed",
            partial={"receipt": {"overall_status": "VALIDATED", "pr_url": "retained"}},
        )
    )
    presented = LearningCompletion._receipt(result)
    assert presented["overall_status"] == "FAILED"
    assert presented["partial_evidence"]["receipt"]["pr_url"] == "retained"


@pytest.mark.parametrize(
    "wire, expected",
    [({"no_change": True}, None), ({"changes": "bad"}, "LEARNING_PROPOSAL_INVALID")],
)
def test_proposer_external_reply_has_typed_contract(tmp_path, store, wire, expected):
    from omega_engine.moscow.operads.infrastructure.autopoiesis.seat_learning_proposer import (
        SeatLearningProposer,
    )
    from omega_engine.moscow.operads.domain.autopoiesis.learning import CallerContext
    from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1

    budget = Budget()

    class Executor:
        budget_controller = budget

        def __call__(self, request):
            return SeatTurnReplyV1(json.dumps(wire), {}, provider="fixture", model="test")

    result = SeatLearningProposer(Executor(), ()).propose(
        episode_at(tmp_path, store), {}, {}, CallerContext("fixture", "test", "parent", budget)
    )
    if expected is None:
        assert result.unwrap() is None
    else:
        assert result.error.code == expected

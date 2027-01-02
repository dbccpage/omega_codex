"""A receipt ledger that verifies the store it writes to.

`EPIC-OE-OEWAS-005` deliverable 3 asks for a `ContentAddressedReceiptLedger`, and
deliverable 4 for "integrity verification checks (`PRAGMA integrity_check`)".

**`integrity_check` appears nowhere in this repository.** Neither existing SQLite
store runs it, so a corrupt page would be found by a failing query rather than by
a check. A ledger nobody verifies is a claim about history rather than a record
of it.

Two divergences were measured between the estate's stores, and this ledger takes
the stricter setting from each. The one that bites is `busy_timeout`: the
workflows store waits 30 seconds under write contention, the governance store
gives up after 5 because it never sets the pragma and inherits Python's `connect`
default. Neither is wrong; disagreeing silently is.

**A methodological note, recorded because it nearly became a false finding.**
Grepping the governance unit of work for `journal_mode` returns nothing, which
reads as "WAL was never enabled" -- and the module is *named* for WAL. It is in
WAL mode: `governance_schema.sql:4` sets the pragma in SQL rather than Python.
The empirical check caught what the grep would have gotten wrong, which is the
same discipline this pipeline has been applying to the estate, applied to itself.
`effective_pragmas` exists for that reason: it reads the mode back rather than
trusting that setting it worked.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sqlite3

import blake3
import pytest

from omega_engine_governance.infrastructure.storage.receipt_ledger_v1 import (
    CHAIN_GENESIS,
    DIGEST_PREFIX,
    LEDGER_PRAGMAS,
    RECEIPT_KINDS,
    RECEIPT_SCHEMA_V1,
    ContentAddressedReceiptLedger,
    LedgerError,
    ReceiptV1,
    chain_step,
)

GOVERNANCE_SCHEMA = (
    pathlib.Path(__file__).resolve().parents[1]
    / "infrastructure"
    / "storage"
    / "governance_schema.sql"
)
WORKFLOWS_UOW = (
    pathlib.Path(__file__).resolve().parents[2]
    / "omega_engine_operads"
    / "infrastructure"
    / "storage"
    / "sqlite_unit_of_work.py"
)


@pytest.fixture()
def ledger(tmp_path):
    store = ContentAddressedReceiptLedger(tmp_path / "ledger.db")
    yield store
    store.close()


def receipt(**overrides) -> ReceiptV1:
    fields = {
        "kind": "GATE_CHECK",
        "subject": "cognitive_warfare_binding_v1",
        "payload": {"findings": 0},
    }
    fields.update(overrides)
    return ReceiptV1(**fields)


# --------------------------------------------------------------------------
# Integrity verification -- deliverable 4
# --------------------------------------------------------------------------


def test_the_estate_had_no_integrity_check_before_this(ledger):
    """Records why this exists, and fails the day it stops being true.

    Neither existing SQLite store runs `PRAGMA integrity_check`. If one starts,
    this test fails and the claim in the module docstring should be revised
    rather than left as a stale motivation.
    """
    import subprocess
    import sys

    root = pathlib.Path(__file__).resolve().parents[2]
    result = subprocess.run(
        [
            sys.executable,
            "-c",
            (
                "import pathlib,sys;"
                "root=pathlib.Path(sys.argv[1]);"
                "hits=[p for p in list(root.rglob('*.py'))+list(root.rglob('*.sql'))"
                " if 'target' not in p.parts and 'receipt_ledger' not in p.name"
                " and 'test_receipt_ledger' not in p.name"
                " and b'integrity_check' in p.read_bytes()];"
                "print(len(hits))"
            ),
            str(root),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.stdout.strip() == "0", (
        f"something now runs integrity_check: {result.stdout}"
    )


def test_a_healthy_store_verifies_clean(ledger):
    """An empty tuple means verified, not unchecked."""
    assert ledger.verify_integrity() == ()


def test_assert_healthy_passes_on_a_sound_store(ledger):
    ledger.assert_healthy()


def test_integrity_check_runs_against_a_populated_store(ledger):
    for index in range(20):
        ledger.record(receipt(payload={"findings": index}))
    assert ledger.verify_integrity() == ()
    assert ledger.count() == 20


def test_a_corrupt_store_is_refused_with_a_typed_code(tmp_path):
    """The check must be able to fail, or verifying proves nothing.

    SQLite has two ways of reporting a damaged database, and this covers the one
    real file corruption produces on this build: it *raises* rather than
    returning problem rows, because it cannot finish the walk. The refusal is
    asserted by code, not merely by "something raised" -- an earlier version of
    this test accepted `sqlite3.DatabaseError` directly, which meant neutering
    the ledger's own filtering still passed.
    """
    path = tmp_path / "corrupt.db"
    good = ContentAddressedReceiptLedger(path)
    for index in range(50):
        good.record(receipt(payload={"n": index}))
    good.connection.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    good.close()

    raw = bytearray(path.read_bytes())
    page_size = int.from_bytes(raw[16:18], "big") or 65536
    start = 2 * page_size
    for offset in range(start + 8, min(start + page_size, len(raw))):
        raw[offset] = 0xA5
    path.write_bytes(bytes(raw))

    broken = ContentAddressedReceiptLedger(path)
    with pytest.raises(LedgerError) as excinfo:
        broken.assert_healthy()
    assert excinfo.value.code in {"INTEGRITY_CHECK_FAILED", "CORRUPT_STORE"}
    broken.close()


def test_the_problem_filter_reports_every_non_ok_row():
    """The other reporting path, tested directly.

    SQLite returns one row per problem for damage it can describe. Page
    corruption raises instead, so no file-based test reaches this filter -- and
    a mutation neutering it survived until this test existed.
    """
    rows = [("ok",)]
    assert ContentAddressedReceiptLedger.problems_from_rows(rows) == ()

    rows = [
        ("row 4 missing from index receipts_by_kind",),
        ("wrong # of entries in index receipts_by_kind",),
    ]
    problems = ContentAddressedReceiptLedger.problems_from_rows(rows)
    assert len(problems) == 2
    assert "missing from index" in problems[0]


def test_the_problem_filter_keeps_problems_mixed_with_ok_rows():
    rows = [("ok",), ("page 3 is never used",), ("ok",)]
    assert ContentAddressedReceiptLedger.problems_from_rows(rows) == (
        "page 3 is never used",
    )


def test_assert_healthy_refuses_when_the_filter_finds_problems(tmp_path, monkeypatch):
    """Closes the loop: a reported problem must become a refusal.

    `verify_integrity` is replaced rather than the database corrupted, because
    the row-returning path cannot be produced from a file on this build.
    """
    ledger = ContentAddressedReceiptLedger(tmp_path / "ok.db")
    monkeypatch.setattr(
        ledger, "verify_integrity", lambda: ("row 4 missing from index",)
    )
    with pytest.raises(LedgerError) as excinfo:
        ledger.assert_healthy()
    assert excinfo.value.code == "CORRUPT_STORE"
    ledger.close()


# --------------------------------------------------------------------------
# Pragmas are read back, not assumed
# --------------------------------------------------------------------------


def test_the_store_is_actually_in_wal_mode(ledger):
    """Read back rather than trusted.

    Setting a pragma and believing it took is how a store ends up named for a
    mode it is not in. `journal_mode` in particular returns the current mode
    rather than raising when it refuses to change.
    """
    assert ledger.effective_pragmas()["journal_mode"] == "wal"


def test_the_busy_timeout_is_the_stricter_of_the_two_stores(ledger):
    """30000, not the 5000 the governance store silently inherits."""
    assert ledger.effective_pragmas()["busy_timeout"] == "30000"


def test_synchronous_is_full(ledger):
    """`2` is FULL. Set explicitly rather than left to the build default."""
    assert ledger.effective_pragmas()["synchronous"] == "2"


def test_foreign_keys_are_on(ledger):
    assert ledger.effective_pragmas()["foreign_keys"] == "1"


def test_every_declared_pragma_is_read_back(ledger):
    effective = ledger.effective_pragmas()
    assert set(effective) == {name for name, _ in LEDGER_PRAGMAS}


def test_the_governance_store_sets_wal_in_sql_not_python():
    """The fact that nearly became a false finding.

    Grepping the governance unit of work for `journal_mode` returns nothing.
    The pragma is in the schema SQL. Asserted so the next reader does not repeat
    the mistake, and so moving it would be noticed.
    """
    assert "PRAGMA journal_mode = WAL;" in GOVERNANCE_SCHEMA.read_text(encoding="utf-8")


def test_the_workflows_store_sets_its_pragmas_in_python():
    """The other half of the divergence, asserted at its source."""
    text = WORKFLOWS_UOW.read_text(encoding="utf-8")
    assert "PRAGMA journal_mode=WAL;" in text
    assert "PRAGMA busy_timeout=30000;" in text


# --------------------------------------------------------------------------
# Content addressing and idempotent replay
# --------------------------------------------------------------------------


def test_identical_content_yields_one_identity():
    assert receipt().receipt_id == receipt().receipt_id


def test_different_payloads_yield_different_identities():
    assert receipt().receipt_id != receipt(payload={"findings": 1}).receipt_id


def test_different_kinds_yield_different_identities():
    a = receipt(kind="GATE_CHECK")
    b = receipt(kind="OPERAD_EVALUATION")
    assert a.receipt_id != b.receipt_id


def test_payload_key_order_does_not_change_identity():
    """Canonical serialisation, so a dict literal's order is not evidence."""
    a = receipt(payload={"alpha": 1, "beta": 2})
    b = receipt(payload={"beta": 2, "alpha": 1})
    assert a.receipt_id == b.receipt_id


def test_recording_the_same_receipt_twice_writes_one_row(ledger):
    """Idempotent by identity, which is what makes replay safe."""
    entry = receipt()
    assert ledger.record(entry) is True
    assert ledger.record(entry) is False
    assert ledger.count() == 1


def test_replaying_a_whole_batch_is_idempotent(ledger):
    """The recovery path this epic asks for is replay."""
    batch = [receipt(payload={"findings": index}) for index in range(10)]
    for entry in batch:
        ledger.record(entry)
    for entry in batch:
        ledger.record(entry)
    assert ledger.count() == 10


def test_a_receipt_round_trips(ledger):
    entry = receipt(payload={"nested": {"a": [1, 2]}, "n": 3})
    ledger.record(entry)
    assert ledger.get(entry.receipt_id) == entry


def test_an_absent_receipt_returns_none(ledger):
    assert ledger.get(DIGEST_PREFIX + "0" * 64) is None


def test_a_tampered_receipt_id_is_refused():
    good = receipt()
    with pytest.raises(LedgerError, match="does not match canonical content"):
        ReceiptV1(
            kind=good.kind,
            subject=good.subject,
            payload=good.payload,
            receipt_id=DIGEST_PREFIX + "f" * 64,
        )


# --------------------------------------------------------------------------
# Refusals
# --------------------------------------------------------------------------


def test_the_kind_vocabulary_is_the_three_the_epic_names():
    assert RECEIPT_KINDS == {
        "OPERAD_EVALUATION",
        "GATE_CHECK",
        "CANDIDATE_DISPATCH",
    }


@pytest.mark.parametrize("kind", sorted(RECEIPT_KINDS))
def test_every_declared_kind_is_accepted(ledger, kind):
    """The vocabulary must admit all of what it declares."""
    assert ledger.record(receipt(kind=kind)) is True


def test_an_unknown_kind_is_refused():
    with pytest.raises(LedgerError, match="UNKNOWN_KIND"):
        receipt(kind="VIBES")


def test_an_empty_subject_is_refused():
    with pytest.raises(LedgerError, match="BAD_SUBJECT"):
        receipt(subject="")


def test_a_non_mapping_payload_is_refused():
    with pytest.raises(LedgerError, match="BAD_PAYLOAD"):
        receipt(payload=["not", "a", "mapping"])


def test_an_unserialisable_payload_is_refused():
    """NaN has no canonical JSON form; accepting it would break the digest."""
    with pytest.raises(LedgerError, match="UNSERIALISABLE_PAYLOAD"):
        receipt(payload={"value": float("nan")})


def test_recording_something_that_is_not_a_receipt_is_refused(ledger):
    with pytest.raises(LedgerError, match="BAD_RECEIPT"):
        ledger.record({"kind": "GATE_CHECK"})


def test_counting_an_unknown_kind_is_refused(ledger):
    with pytest.raises(LedgerError, match="UNKNOWN_KIND"):
        ledger.count("VIBES")


# --------------------------------------------------------------------------
# The hash chain -- Immutable Ledger Law
#
# Content addressing and chaining are different properties and the epic asks
# for both. The tests below are chosen so that content addressing alone cannot
# satisfy them -- several assert explicitly that every surviving row still
# hashes correctly, which is precisely why the chain has to exist.
# --------------------------------------------------------------------------


def test_an_empty_ledger_starts_at_genesis(ledger):
    assert ledger.head_digest() == CHAIN_GENESIS


def test_the_head_advances_with_each_distinct_receipt(ledger):
    seen = {ledger.head_digest()}
    for index in range(12):
        ledger.record(receipt(payload={"n": index}))
        head = ledger.head_digest()
        assert head not in seen, "the head repeated; the chain is not advancing"
        seen.add(head)
    assert len(seen) == 13


def test_a_replayed_receipt_does_not_advance_the_head(ledger):
    """Replay is recovery, not new history.

    If replaying moved the head, running recovery twice would produce two
    different chains for the same set of events, and neither could be checked
    against the other.
    """
    entry = receipt()
    ledger.record(entry)
    head = ledger.head_digest()
    assert ledger.record(entry) is False
    assert ledger.head_digest() == head


def test_the_chain_verifies_on_an_untouched_ledger(ledger):
    for index in range(25):
        ledger.record(receipt(payload={"n": index}))
    assert ledger.verify_chain() == ()


def test_the_head_depends_on_the_history_not_only_the_last_receipt(tmp_path):
    """Separates a chain from a star, which the advancing-head test does not.

    Written because a mutation survived. Linking every receipt to the genesis
    digest instead of to the running head still gives a distinct head per
    receipt -- the identities differ, so the folds differ -- so
    `test_the_head_advances_with_each_distinct_receipt` passes over a structure
    with no chain in it at all. What a star cannot reproduce is *this*: two
    ledgers ending on the identical receipt, differing only in what came
    before, must not agree on the head.
    """
    shared = receipt(payload={"final": True})

    short = ContentAddressedReceiptLedger(tmp_path / "short.db")
    short.record(receipt(payload={"n": 0}))
    short.record(shared)

    long = ContentAddressedReceiptLedger(tmp_path / "long.db")
    for index in range(4):
        long.record(receipt(payload={"n": index}))
    long.record(shared)

    last_of_short = short.connection.execute(
        "SELECT receipt_id FROM receipts ORDER BY seq DESC LIMIT 1"
    ).fetchone()["receipt_id"]
    last_of_long = long.connection.execute(
        "SELECT receipt_id FROM receipts ORDER BY seq DESC LIMIT 1"
    ).fetchone()["receipt_id"]
    assert last_of_short == last_of_long == shared.receipt_id, (
        "both ledgers must end on the same receipt, or the test proves nothing"
    )
    assert short.head_digest() != long.head_digest()
    short.close()
    long.close()


def test_the_first_entry_links_to_genesis(ledger):
    entry = receipt()
    ledger.record(entry)
    row = ledger.connection.execute(
        "SELECT prev_digest, chain_digest FROM receipts WHERE seq = 1"
    ).fetchone()
    assert row["prev_digest"] == CHAIN_GENESIS
    assert row["chain_digest"] == chain_step(CHAIN_GENESIS, entry.receipt_id)


def test_the_same_events_in_a_different_order_give_a_different_head(tmp_path):
    """Order is part of what the chain attests to.

    Content addressing cannot see this: both ledgers hold an identical *set* of
    receipts, each with an identical identity. The assertion on the two id sets
    is what makes that claim rather than assuming it.
    """
    forward = ContentAddressedReceiptLedger(tmp_path / "a.db")
    backward = ContentAddressedReceiptLedger(tmp_path / "b.db")
    entries = [receipt(payload={"n": index}) for index in range(6)]
    for entry in entries:
        forward.record(entry)
    for entry in reversed(entries):
        backward.record(entry)

    assert forward.count() == backward.count() == 6
    ids_forward = {
        row["receipt_id"]
        for row in forward.connection.execute("SELECT receipt_id FROM receipts")
    }
    ids_backward = {
        row["receipt_id"]
        for row in backward.connection.execute("SELECT receipt_id FROM receipts")
    }
    assert ids_forward == ids_backward, "the two ledgers must hold the same set"
    assert forward.head_digest() != backward.head_digest()
    forward.close()
    backward.close()


def _tamper(path, statement, trigger):
    """Damage a ledger from outside, the way the chain assumes a forger would.

    The triggers stop tampering through the ledger's own connection, so a test
    of the chain has to go around them -- otherwise it would only be re-testing
    the triggers and the chain could be removed without any test noticing.
    """
    raw = sqlite3.connect(str(path))
    raw.execute(f"DROP TRIGGER {trigger}")
    raw.execute(statement)
    raw.commit()
    raw.close()


def test_deleting_a_middle_receipt_breaks_the_chain(tmp_path):
    """The tamper content addressing is blind to."""
    path = tmp_path / "gapped.db"
    ledger = ContentAddressedReceiptLedger(path)
    for index in range(8):
        ledger.record(receipt(payload={"n": index}))
    ledger.close()

    _tamper(
        path,
        "DELETE FROM receipts WHERE seq = 4",
        "receipts_are_append_only_no_delete",
    )

    reopened = ContentAddressedReceiptLedger(path)
    assert reopened.count() == 7
    for row in reopened.connection.execute(
        "SELECT kind, subject, payload_json, schema_version, receipt_id FROM receipts"
    ):
        rebuilt = ReceiptV1(
            kind=row["kind"],
            subject=row["subject"],
            payload=json.loads(row["payload_json"]),
            schema_version=row["schema_version"],
        )
        assert rebuilt.receipt_id == row["receipt_id"], (
            "content addressing still verifies every surviving row -- "
            "which is exactly why the chain is needed"
        )
    assert reopened.verify_integrity() == (), "the file itself is undamaged"
    problems = reopened.verify_chain()
    assert problems, "deleting a receipt must break the chain"
    assert any("prev_digest" in problem for problem in problems)
    with pytest.raises(LedgerError) as excinfo:
        reopened.assert_healthy()
    assert excinfo.value.code == "CHAIN_BROKEN"
    reopened.close()


def test_editing_a_recorded_payload_breaks_the_chain(tmp_path):
    path = tmp_path / "edited.db"
    ledger = ContentAddressedReceiptLedger(path)
    for index in range(5):
        ledger.record(receipt(payload={"n": index}))
    ledger.close()

    _tamper(
        path,
        "UPDATE receipts SET payload_json = '{\"n\":99}' WHERE seq = 2",
        "receipts_are_append_only_no_update",
    )

    reopened = ContentAddressedReceiptLedger(path)
    problems = reopened.verify_chain()
    assert any("does not match its receipt_id" in problem for problem in problems)
    reopened.close()


def test_rewriting_a_chain_digest_alone_is_caught(tmp_path):
    """A forger who edits only the chain column, leaving content untouched."""
    path = tmp_path / "forged.db"
    ledger = ContentAddressedReceiptLedger(path)
    for index in range(4):
        ledger.record(receipt(payload={"n": index}))
    ledger.close()

    _tamper(
        path,
        "UPDATE receipts SET chain_digest = '"
        + DIGEST_PREFIX
        + "e" * 64
        + "' WHERE seq = 2",
        "receipts_are_append_only_no_update",
    )

    reopened = ContentAddressedReceiptLedger(path)
    problems = reopened.verify_chain()
    assert any("not the fold of its inputs" in problem for problem in problems)
    reopened.close()


def test_chain_step_is_order_sensitive():
    """Fold arguments are not interchangeable, or a swap would go unnoticed."""
    first, second = DIGEST_PREFIX + "1" * 64, DIGEST_PREFIX + "2" * 64
    assert chain_step(first, second) != chain_step(second, first)


def test_chain_step_length_prefixing_prevents_a_collision():
    """Without length prefixes, ("ab", "c") and ("a", "bc") would agree."""
    assert chain_step("ab", "c") != chain_step("a", "bc")


# --------------------------------------------------------------------------
# Append-only is enforced by the store, not by the writer refraining
# --------------------------------------------------------------------------


def test_deleting_through_the_ledger_connection_is_refused(ledger):
    ledger.record(receipt())
    with pytest.raises(sqlite3.IntegrityError, match="append-only"):
        ledger.connection.execute("DELETE FROM receipts")


def test_updating_through_the_ledger_connection_is_refused(ledger):
    ledger.record(receipt())
    with pytest.raises(sqlite3.IntegrityError, match="append-only"):
        ledger.connection.execute("UPDATE receipts SET subject = 'other'")


def test_the_refusal_leaves_the_row_intact(ledger):
    """A refused delete must not be a partial delete."""
    ledger.record(receipt())
    with pytest.raises(sqlite3.IntegrityError):
        ledger.connection.execute("DELETE FROM receipts")
    assert ledger.count() == 1
    assert ledger.verify_chain() == ()


def test_both_triggers_exist_in_the_schema(ledger):
    names = {
        row["name"]
        for row in ledger.connection.execute(
            "SELECT name FROM sqlite_master WHERE type = 'trigger'"
        )
    }
    assert names == {
        "receipts_are_append_only_no_update",
        "receipts_are_append_only_no_delete",
    }


# --------------------------------------------------------------------------
# The receipt hash, and the estate's disagreement about it
# --------------------------------------------------------------------------


def test_receipt_identities_are_blake3_as_the_epic_asks():
    """Acceptance criterion 3 says BLAKE3, so the digest is checked against it.

    Recomputed here from the primitive rather than from the module's own
    helper, so that changing the helper to some other function would fail this
    rather than move with it.
    """
    entry = receipt()
    assert entry.receipt_id.startswith(DIGEST_PREFIX)
    hasher = blake3.blake3()
    for part in (
        RECEIPT_SCHEMA_V1.encode("utf-8"),
        entry.kind.encode("utf-8"),
        entry.subject.encode("utf-8"),
        entry.canonical_payload().encode("utf-8"),
    ):
        hasher.update(len(part).to_bytes(8, "little"))
        hasher.update(part)
    assert entry.receipt_id == DIGEST_PREFIX + hasher.hexdigest()


def test_the_identity_names_its_own_algorithm():
    """BLAKE3 and SHA-256 both print 64 hex characters.

    An unprefixed digest is genuinely ambiguous, so the prefix is part of the
    identity rather than decoration on it.
    """
    algorithm, _, hexdigest = receipt().receipt_id.partition(":")
    assert algorithm == "blake3"
    assert len(hexdigest) == 64
    assert set(hexdigest) <= set("0123456789abcdef")


def test_a_blake3_digest_is_not_the_sha256_of_the_same_bytes():
    """Guards against the prefix becoming a label on the wrong function."""
    entry = receipt()
    body = entry.canonical_payload().encode("utf-8")
    assert entry.receipt_id.split(":", 1)[1] != hashlib.sha256(body).hexdigest()


def test_the_estates_canonical_helper_disagrees_with_the_epic():
    """The disagreement, pinned rather than silently resolved.

    The epic asks for BLAKE3. `digest_payload` -- the estate's canonical receipt
    digest -- moved to `research_digest` and remains SHA-256. Exercise the helper
    imported by research packets against independently specified bytes, not its
    former definition location. The format validator rejects tagged BLAKE3
    identities; bare 64-character hex alone cannot identify either algorithm.
    Which algorithm wins is a decision for a human, not this test.
    """
    from omega_engine_pfp.domain.entities import research_packets
    from omega_engine_pfp.domain.shared_kernel import research_digest

    payload = {"z": [2, 1], "a": "\u00e9"}
    expected_bytes = b'{"a":"\xc3\xa9","z":[2,1]}'
    sha256_digest = hashlib.sha256(expected_bytes).hexdigest()
    blake3_digest = blake3.blake3(expected_bytes).hexdigest()

    assert research_packets.digest_payload is research_digest.digest_payload
    assert research_packets.canonical_bytes(payload) == expected_bytes
    actual = research_packets.digest_payload(payload)
    assert actual == sha256_digest
    assert actual != blake3_digest
    assert research_packets._require_sha256(actual, "fixture") is None
    with pytest.raises(ValueError, match="fixture must be a lowercase SHA-256 digest"):
        research_packets._require_sha256(DIGEST_PREFIX + blake3_digest, "fixture")


def test_the_filesystem_receipt_store_accepts_either_hash():
    """The other half of the split: a store with no rule about which.

    `prompt_receipt_store` reads `receipt_blake3` or `receipt_sha256`,
    whichever is present, and nothing says which a writer should emit.
    """
    source = (
        pathlib.Path(__file__).resolve().parents[2]
        / "omega_engine"
        / "crates"
        / "runtime"
        / "prompt_receipt_store.py"
    ).read_text(encoding="utf-8")
    assert 'payload.get("receipt_blake3") or payload.get("receipt_sha256")' in source

"""Pre-rename Woland bout records stay readable, byte for byte (review of #1628).

The fixture is a receipt the Python engine wrote before the 2026-11-12
AUTHORIZED -> CHECK_PASSED rename, taken from the frozen complete-bout fixture
as it stood before the repin. AuthorityEffect: None.
"""

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.legacy_bout_wire import (
    CURRENT,
    OUTCOME_SCHEMA,
    PRE_RENAME,
    admit_live_outcome_schema,
    bout_wire,
    read_bout_receipt,
)
from omega_engine_woland.domain.models import WolandBoutOutcomeV1

FIXTURE = Path(__file__).parent / "fixtures" / "legacy_bout_wire" / "receipt_pre_rename_v1.json"
FIXTURE_SHA256 = "ee9dd4d925a67797bf3f6ac11e3384ec136166e96d73a5a353c0bae3d00ebd35"


def test_a_pre_rename_receipt_reads_back_without_changing_a_byte():
    raw = FIXTURE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FIXTURE_SHA256
    read = read_bout_receipt(raw)
    assert read.wire == PRE_RENAME
    assert read.original_bytes == raw and read.original_sha256 == FIXTURE_SHA256
    assert read.receipt.status == "CHECK_PASSED"
    assert read.receipt.check_evidence == json.loads(raw)["authorization_evidence"]
    assert "dda_actions_sha256" in read.unmodelled_keys
    assert FIXTURE.read_bytes() == raw


def test_a_current_receipt_reads_as_current():
    view = json.loads(FIXTURE.read_bytes())
    view["status"] = "CHECK_PASSED"
    view["check_evidence"] = view.pop("authorization_evidence")
    read = read_bout_receipt(json.dumps(view).encode("utf-8"))
    assert read.wire == CURRENT and read.receipt.status == "CHECK_PASSED"


def test_unmodelled_keys_name_the_original_fields_not_the_translated_view():
    record = json.loads(FIXTURE.read_bytes())
    record["is_authorized"] = True
    read = read_bout_receipt(json.dumps(record).encode("utf-8"))
    assert "is_authorized" in read.unmodelled_keys
    assert "is_check_passed" not in read.unmodelled_keys


def test_a_record_that_mixes_both_wires_is_refused():
    view = json.loads(FIXTURE.read_bytes())
    view["check_evidence"] = view["authorization_evidence"]
    with pytest.raises(ValueError, match="MIXED_BOUT_WIRE"):
        read_bout_receipt(json.dumps(view).encode("utf-8"))
    with pytest.raises(ValueError, match="MIXED_BOUT_WIRE"):
        bout_wire({"status": "AUTHORIZED", "is_check_passed": True})


def test_the_live_outcome_wire_is_v2_and_a_stale_v1_binary_is_refused():
    assert WolandBoutOutcomeV1.__dataclass_fields__["schema_version"].default == OUTCOME_SCHEMA
    admit_live_outcome_schema({"schema_version": OUTCOME_SCHEMA, "is_check_passed": False})
    with pytest.raises(ValueError, match="WOLAND_NATIVE_OUTCOME_STALE"):
        admit_live_outcome_schema({"schema_version": "omega.woland.bout-outcome.v1",
                                   "is_authorized": False})
    with pytest.raises(ValueError, match="pre-rename names"):
        admit_live_outcome_schema({"schema_version": OUTCOME_SCHEMA, "is_authorized": False})


@pytest.mark.parametrize("member", [
    '"status": "REFUSED",',
    '"status": "CHECK_PASSED",',
    '"ablation_flags": {"mode": false, "mode": true},',
])
def test_duplicate_members_cannot_hide_conflicting_receipt_facts(member):
    raw = FIXTURE.read_bytes()
    ambiguous = b"{" + member.encode("utf-8") + raw[1:]
    with pytest.raises(ValueError, match="DUPLICATE_RECEIPT_KEY"):
        read_bout_receipt(ambiguous)


def test_duplicate_members_are_refused_in_nested_objects():
    raw = FIXTURE.read_bytes().replace(
        b'"ablation_flags": {}', b'"ablation_flags": {"mode": false, "mode": true}')
    with pytest.raises(ValueError, match="DUPLICATE_RECEIPT_KEY"):
        read_bout_receipt(raw)


@pytest.mark.parametrize("status", [[], {}, 1, True])
def test_live_outcome_schema_refuses_non_string_status_with_a_value_error(status):
    with pytest.raises(ValueError, match="BOUT_STATUS_INVALID"):
        admit_live_outcome_schema({"schema_version": OUTCOME_SCHEMA, "status": status})

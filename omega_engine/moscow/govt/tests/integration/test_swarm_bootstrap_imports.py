from __future__ import annotations

import hashlib
import importlib.util
import subprocess
import sys
from datetime import UTC, datetime
from typing import Any

import pytest

from omega_engine_governance.domain.swarm_control import (
    BootstrapDeviationSpecV1,
    OperatorPolicyAdoptionReceiptV1,
)
from omega_engine_governance.domain.swarm_control.bootstrap_v1 import (
    BootstrapContractError,
    CompensatingControlV1,
    ExternalEvidenceBindingV1,
    MissingAutomationV1,
    bootstrap_record_sha256,
    canonical_bootstrap_json_bytes,
    parse_bootstrap_deviation_spec_v1,
    parse_operator_policy_adoption_receipt_v1,
    verify_operator_policy_adoption_binding,
)

POLICY_BYTES = b"policy-v2.1\n"
T0_BYTES = b"T0-01 through T0-15\n"
SCHEMA_BYTES = b"bootstrap-schema-bundle-v1\n"
EVIDENCE_BYTES = b"independent-observation\n"
EVIDENCE_LOCATOR = "https://evidence.example/observations/k0-b"
REPOSITORY = "dbccpage/anomalonpy"
BASE_OID = "1" * 40
ADOPTER = "human-policy-owner"
LANDING_OPERATOR = "serial-landing-operator"
OBSERVER = "independent-observer"
NOW = datetime(2026, 8, 10, tzinfo=UTC)
T0_IDS = tuple(f"T0-{number:02d}" for number in range(1, 16))


def _sha256(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _deviation(**updates: Any) -> BootstrapDeviationSpecV1:
    fields: dict[str, Any] = {
        "repository": REPOSITORY,
        "base_oid": BASE_OID,
        "proposed_policy_sha256": _sha256(POLICY_BYTES),
        "proposed_t0_sha256": _sha256(T0_BYTES),
        "scope_paths": ("README.md", "omega_engine_governance/contracts"),
        "missing_automation": (
            MissingAutomationV1(
                automation_id="OEPL-CHECK",
                description="Required Omega policy check is not automated.",
            ),
            MissingAutomationV1(
                automation_id="WORKSPACE-BROKER",
                description="Brokered repository isolation is not implemented.",
            ),
        ),
        "compensating_controls": (
            CompensatingControlV1(
                control_id="MANUAL-POLICY",
                description="A human verifies the exact policy inputs.",
                covers_automation_ids=("OEPL-CHECK",),
            ),
            CompensatingControlV1(
                control_id="SERIAL-WRITER",
                description="Exactly one temporary repository writer is designated.",
                covers_automation_ids=("WORKSPACE-BROKER",),
            ),
        ),
        "issued_at": "2026-08-01T00:00:00Z",
        "expires_at": "2026-09-01T00:00:00Z",
        "retirement_condition": "Retire after OEPL and broker isolation qualify.",
    }
    fields.update(updates)
    return BootstrapDeviationSpecV1(**fields)


def _receipt(
    deviation: BootstrapDeviationSpecV1 | None = None, **updates: Any
) -> OperatorPolicyAdoptionReceiptV1:
    deviation = deviation or _deviation()
    fields: dict[str, Any] = {
        "repository": REPOSITORY,
        "adopted_base_oid": BASE_OID,
        "policy_sha256": _sha256(POLICY_BYTES),
        "t0_sha256": _sha256(T0_BYTES),
        "schema_bundle_sha256": _sha256(SCHEMA_BYTES),
        "deviation_sha256": bootstrap_record_sha256(deviation),
        "external_evidence": ExternalEvidenceBindingV1(
            locator=EVIDENCE_LOCATOR, sha256=_sha256(EVIDENCE_BYTES)
        ),
        "adopter": ADOPTER,
        "proposed_landing_operator": LANDING_OPERATOR,
        "adopted_t0_control_ids": T0_IDS,
        "issued_at": "2026-08-01T00:00:01Z",
        "expires_at": "2026-09-01T00:00:00Z",
        "independent_observer": OBSERVER,
    }
    fields.update(updates)
    return OperatorPolicyAdoptionReceiptV1(**fields)


def _binding_args(
    deviation: BootstrapDeviationSpecV1 | None = None,
    receipt: OperatorPolicyAdoptionReceiptV1 | None = None,
    **updates: Any,
) -> dict[str, Any]:
    deviation = deviation or _deviation()
    receipt = receipt or _receipt(deviation)
    fields: dict[str, Any] = {
        "receipt_bytes": canonical_bootstrap_json_bytes(receipt),
        "deviation_bytes": canonical_bootstrap_json_bytes(deviation),
        "policy_bytes": POLICY_BYTES,
        "t0_bytes": T0_BYTES,
        "schema_bundle_bytes": SCHEMA_BYTES,
        "external_evidence_locator": EVIDENCE_LOCATOR,
        "external_evidence_bytes": EVIDENCE_BYTES,
        "expected_repository": REPOSITORY,
        "expected_base_oid": BASE_OID,
        "expected_adopter": ADOPTER,
        "expected_landing_operator": LANDING_OPERATOR,
        "expected_observer": OBSERVER,
        "now": NOW,
    }
    fields.update(updates)
    return fields


def _verify(**updates: Any) -> OperatorPolicyAdoptionReceiptV1:
    return verify_operator_policy_adoption_binding(**_binding_args(**updates))


def _assert_binding_refused(**updates: Any) -> str:
    with pytest.raises(BootstrapContractError) as caught:
        verify_operator_policy_adoption_binding(**_binding_args(**updates))
    assert caught.value.code == "BINDING_MISMATCH"
    return caught.value.code


def test_contracts_root_import_does_not_eager_import_omega_engine() -> None:
    script = """
import sys
import omega_engine_governance.contracts
assert 'omega_engine' not in sys.modules
assert 'omega_contracts' not in sys.modules
"""
    completed = subprocess.run(
        [sys.executable, "-c", script],
        check=False,
        capture_output=True,
        text=True,
    )
    assert completed.returncode == 0, completed.stderr


def test_swarm_contracts_import_via_canonical_namespace() -> None:
    assert BootstrapDeviationSpecV1.__module__.endswith("swarm_control.bootstrap_v1")
    assert OperatorPolicyAdoptionReceiptV1.__module__.endswith("swarm_control.bootstrap_v1")


def test_deleted_omega_contracts_namespace_is_not_reintroduced() -> None:
    assert importlib.util.find_spec("omega_contracts") is None


def test_adoption_receipt_verifies_exact_policy_bytes() -> None:
    receipt = _receipt()
    assert _verify() == receipt


def test_adoption_receipt_refuses_changed_policy_bytes() -> None:
    assert _assert_binding_refused(policy_bytes=POLICY_BYTES + b"changed") == "BINDING_MISMATCH"


def test_adoption_receipt_refuses_wrong_repository_base_and_operator() -> None:
    mutations = (
        {"expected_repository": "dbccpage/other"},
        {"expected_base_oid": "2" * 40},
        {"expected_adopter": "other-adopter"},
        {"expected_landing_operator": "other-landing"},
        {"expected_observer": "other-observer"},
    )
    for mutation in mutations:
        assert _assert_binding_refused(**mutation) == "BINDING_MISMATCH"


def test_adoption_receipt_refuses_external_evidence_mismatch() -> None:
    assert (
        _assert_binding_refused(
            external_evidence_locator="https://evidence.example/observations/other"
        )
        == "BINDING_MISMATCH"
    )


def test_bootstrap_records_round_trip_through_canonical_module() -> None:
    deviation = _deviation()
    receipt = _receipt(deviation)
    assert (
        parse_bootstrap_deviation_spec_v1(canonical_bootstrap_json_bytes(deviation))
        == deviation
    )
    assert (
        parse_operator_policy_adoption_receipt_v1(
            canonical_bootstrap_json_bytes(receipt)
        )
        == receipt
    )


def test_adoption_receipt_refuses_changed_t0_bytes() -> None:
    assert _assert_binding_refused(t0_bytes=T0_BYTES + b"changed") == "BINDING_MISMATCH"


def test_adoption_receipt_refuses_changed_schema_bundle_bytes() -> None:
    assert _assert_binding_refused(schema_bundle_bytes=SCHEMA_BYTES + b"changed") == "BINDING_MISMATCH"


def test_adoption_receipt_refuses_changed_deviation_record() -> None:
    changed = _deviation(retirement_condition="A changed exact retirement condition.")
    assert _assert_binding_refused(deviation=changed, receipt=_receipt()) == "BINDING_MISMATCH"


def test_adoption_receipt_refuses_changed_external_evidence_bytes() -> None:
    assert _assert_binding_refused(external_evidence_bytes=EVIDENCE_BYTES + b"changed") == "BINDING_MISMATCH"


def test_machine_records_are_authority_null() -> None:
    deviation = _deviation()
    receipt = _receipt(deviation)
    for record in (deviation, receipt):
        dumped = record.model_dump(by_alias=True)
        assert dumped["authority_effect"] is None
        assert dumped["creates_execution_authority"] is False
        assert not any(
            field in dumped
            for field in ("merge", "authorize", "policy_waiver", "effect")
        )

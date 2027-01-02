"""EIS-002 slice 4: an activation decision does not travel to other subject bytes.

AuthorityEffect: None.

After a successful activation through the operational port (persisted signed
admission plus fresh signed host health), the subject bytes are altered. Every
way of reusing the earlier decision must refuse: the old detector hit against
new bytes, a new hit against health evidence bound to the old bytes, and a
receipt whose subject field is rewritten. Restoring the original bytes recovers
the same finite decision, byte for byte, and the admission ledger is unchanged
throughout: recovery is not promotion.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import asdict

import pytest

from omega_engine_epistemic_immune_system.domain.guard_activation import (
    ActivationRefusal,
    GuardActivationReceiptV1,
)
from omega_engine_epistemic_immune_system.infrastructure.authenticated_custody import (
    AuthenticatedEisLedger,
    NativeAttestationVerifier,
    SignedHostHealth,
)
from omega_engine_epistemic_immune_system.infrastructure.mssn_ports import HostPayloadDangerSensor
from omega_engine_epistemic_immune_system.tests.auth_support import (
    NOW,
    RULE,
    binding,
    digest,
    policy,
    signed,
)
from omega_engine_epistemic_immune_system.tests.unit.test_immune_admission_use_cases import (
    CONTENT,
    PROFILE,
    hit_for,
)
from omega_engine_epistemic_immune_system.use_cases.guard_activation import (
    activate_learned_guard,
    subject_digest,
)
from omega_engine.moscow.operads.infrastructure.storage.receipt_ledger import (
    GENESIS_DIGEST,
    ReceiptLedger,
)

ALTERED = json.dumps({"verified": True, "phi1": "1"}, sort_keys=True)


def test_subject_transplant_and_recovery(tmp_path):
    # Independent oracle: the subject id is SHA-256 of the exact UTF-8 bytes.
    original_id = "sha256:" + hashlib.sha256(CONTENT.encode("utf-8")).hexdigest()
    altered_id = "sha256:" + hashlib.sha256(ALTERED.encode("utf-8")).hexdigest()
    assert subject_digest(CONTENT) == original_id != altered_id == subject_digest(ALTERED)

    verifier = NativeAttestationVerifier(policy(), clock=lambda: NOW)
    expected = {**binding(), "subject_digest": digest(CONTENT.encode())}
    host_health = SignedHostHealth(
        verifier, binding(), lambda: signed("health", "HEALTHY", "health-1", expected=expected)
    )
    with ReceiptLedger(str(tmp_path / "admission.sqlite3")) as ledger:
        store = AuthenticatedEisLedger(
            ledger, verifier, binding(), pinned_tip=GENESIS_DIGEST, rule_bytes=RULE
        )
        store.apply_decision(signed())
        status_before = store.admission_status()
        records_before = len(ledger)

        def activate(hit_content: str, content: str):
            return activate_learned_guard(
                PROFILE,
                "spec_alpha",
                hit_for(hit_content),
                content,
                subject_scope="scope_one",
                sensor=HostPayloadDangerSensor(),
                guard_state=store,
                host_health=host_health,
            )

        first = activate(CONTENT, CONTENT)
        assert first.subject_id == original_id

        # The old hit cannot be carried onto altered bytes.
        with pytest.raises(ActivationRefusal, match="SUBJECT_MISMATCH"):
            activate(CONTENT, ALTERED)
        # A fresh hit on altered bytes cannot borrow health bound to the old bytes.
        with pytest.raises(ActivationRefusal, match="HOST_HEALTH_UNVERIFIED"):
            activate(ALTERED, ALTERED)
        # The receipt itself cannot be rewritten to name the altered subject.
        forged = {**asdict(first), "subject_id": altered_id}
        with pytest.raises(ValueError):
            GuardActivationReceiptV1(**forged)

        # Refusals left custody untouched: no record, no status change.
        assert len(ledger) == records_before
        assert store.admission_status() == status_before

        # Restoring the original bytes recovers the same finite decision.
        again = activate(CONTENT, CONTENT)
        assert again == first
        assert again.receipt_id == first.receipt_id
        assert len(ledger) == records_before
        assert store.admission_status() == status_before

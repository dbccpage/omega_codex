from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.universal_transport_receipt import (
    MutationShape,
    TransportReceiptError,
    TransportReceiptStatus,
    UniversalTransportReceipt,
    create_transport_receipt,
)


def test_transport_receipt_forbids_not_applicable_on_relocation() -> None:
    with pytest.raises(TransportReceiptError, match="cannot be marked NOT_APPLICABLE"):
        UniversalTransportReceipt(
            receipt_id="rec_001",
            source_path="old/path.py",
            destination_path="new/path.py",
            mutation_shape=MutationShape.PATH_ONLY,
            source_digest="hash1",
            destination_digest="hash1",
            status=TransportReceiptStatus.NOT_APPLICABLE,
        )


def test_create_transport_receipt_path_only_move() -> None:
    receipt = create_transport_receipt(
        receipt_id="rec_002",
        source_path="old/path.py",
        destination_path="new/path.py",
        source_digest="hash_same",
        destination_digest="hash_same",
    )
    assert receipt.mutation_shape == MutationShape.PATH_ONLY
    assert receipt.status == TransportReceiptStatus.VERIFIED


def test_create_transport_receipt_content_changed() -> None:
    receipt = create_transport_receipt(
        receipt_id="rec_003",
        source_path="same/path.py",
        destination_path="same/path.py",
        source_digest="hash_old",
        destination_digest="hash_new",
    )
    assert receipt.mutation_shape == MutationShape.CONTENT_CHANGED
    assert receipt.status == TransportReceiptStatus.VERIFIED


def test_create_transport_receipt_deleted() -> None:
    receipt = create_transport_receipt(
        receipt_id="rec_004",
        source_path="dead/path.py",
        destination_path=None,
        source_digest="hash_dead",
        destination_digest=None,
        is_deleted=True,
    )
    assert receipt.mutation_shape == MutationShape.DELETED
    assert receipt.status == TransportReceiptStatus.VERIFIED

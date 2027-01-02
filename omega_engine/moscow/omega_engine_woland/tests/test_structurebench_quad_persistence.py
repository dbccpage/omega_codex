"""StructureBench Relational Contract Compliance Suite for Woland Bout Persistence.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine.moscow.operads.structurebench.evaluator import (
    ConstraintOutcome,
)
from omega_engine_woland.domain.models import WolandBoutReceiptV1


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


def _assert_non_pass_bundle_sound(report) -> None:
    """Every constraint that applies is satisfied; nothing is violated or unverifiable.

    A COMPOSTED bout carries no PASS_TO_MASTER obligations, so StructureBench
    reports that constraint NOT_APPLICABLE and, by design, never calls such a
    bundle "clean". The honest assertion is the one below.
    """
    assert report.by_outcome(ConstraintOutcome.VIOLATED) == (), report.render()
    assert report.by_outcome(ConstraintOutcome.UNVERIFIABLE) == (), report.render()
    not_applicable = [r.constraint_id for r in report.by_outcome(ConstraintOutcome.NOT_APPLICABLE)]
    assert not_applicable == ["C3_PASS_TO_MASTER_OBLIGATIONS"], report.render()
    decided, declared = report.coverage()
    assert (decided, declared) == (10, 11)
    assert len(report.by_outcome(ConstraintOutcome.SATISFIED)) == 10


def test_receipt_is_clean_requires_lowercase_sha256_syntax() -> None:
    clean = WolandBoutReceiptV1(
        task_key="digest_syntax",
        receipt_id="receipt_digest_syntax",
        status="REFUSED",
        selected_candidate_id="candidate_digest_syntax",
        novella_sha256="0" * 64,
        ddc_sha256="a" * 64,
        summary_sha256="f" * 64,
    )
    assert clean.is_clean() is True

    non_hex = WolandBoutReceiptV1(
        **{**clean.to_dict(), "novella_sha256": "x" * 64}
    )
    uppercase = WolandBoutReceiptV1(
        **{**clean.to_dict(), "summary_sha256": "A" * 64}
    )
    assert non_hex.is_clean() is False
    assert uppercase.is_clean() is False

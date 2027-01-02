"""Port for QA receipt construction. Protocol only: no woland types.

omega_engine_woland production already imports omega_engine_operations, so
operations must not import omega_engine.moscow.woland.domain.qa_evidence. The concrete
SoftwareQaReceiptV1 stays in that package. A composition root outside both
inward layers injects an adapter that satisfies this Protocol.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Protocol


class QaLabeled(Protocol):
    """Enum-like label exposing a canonical string value."""

    value: str


class QaAuditSummary(Protocol):
    """Soviet audit counts the runner reads back after construction."""

    soviet_veto_status: QaLabeled
    class_0_mock_ornaments_detected: int
    silent_skips_detected: int
    bare_returns_detected: int
    blanket_exceptions_detected: int
    ast_boundary_violations: int
    auto_repair_rounds_used: int
    veto_reasons: tuple[str, ...]


class QaLandauTest(Protocol):
    """One Landau inventory row rendered into the receipt report."""

    test_node_id: str
    landau_class: int
    classification_name: str
    status: str
    duration_ms: float


class QaMutationEvidence(Protocol):
    """Mutation custody row the runner aggregates and renders."""

    mutant_id: str
    target: str
    anchor: str
    status: str
    failures: tuple[str, ...]
    tests_run: tuple[str, ...]


class QaRedGreenTransition(Protocol):
    """RED/GREEN digest transition the runner renders."""

    mutant_id: str
    baseline_passed: bool
    mutated_failed: bool
    restored_passed: bool
    digest_before: str
    digest_restored: str


class QaSoftwareReceipt(Protocol):
    """Sealed receipt surface the runner writes and reports."""

    receipt_id: str
    timestamp: str
    commit_sha: str
    tree_dirty: bool
    authority_effect: str
    target_scopes: tuple[str, ...]
    status: QaLabeled
    soviet_audit: QaAuditSummary
    landau_tests: tuple[QaLandauTest, ...]
    mutations: tuple[QaMutationEvidence, ...]
    red_green_transitions: tuple[QaRedGreenTransition, ...]
    tree_state_sha256: str
    receipt_content_sha256: str

    def compute_content_sha256(self) -> str:
        """Digest of the canonical receipt payload."""

    def to_canonical_json(self) -> str:
        """Sorted-key JSON of the sealed receipt."""


class QaReceiptPort(Protocol):
    """Factory port. Not a re-export of the woland receipt classes."""

    journal_error: type[BaseException]
    rollback_error: type[BaseException]
    not_killed_veto: type[BaseException]

    def veto_status_clean(self) -> QaLabeled:
        """Return the clean Soviet veto label."""

    def veto_status_vetoed(self) -> QaLabeled:
        """Return the vetoed Soviet label."""

    def receipt_status_passed(self) -> QaLabeled:
        """Return the passed receipt label."""

    def receipt_status_refused(self) -> QaLabeled:
        """Return the refused receipt label."""

    def audit_summary(
        self,
        *,
        soviet_veto_status: QaLabeled,
        class_0_mock_ornaments_detected: int,
        silent_skips_detected: int,
        bare_returns_detected: int,
        blanket_exceptions_detected: int,
        ast_boundary_violations: int,
        auto_repair_rounds_used: int,
        veto_reasons: tuple[str, ...] = (),
    ) -> QaAuditSummary:
        """Build one audit summary."""

    def landau_test(
        self,
        *,
        test_node_id: str,
        landau_class: int,
        classification_name: str,
        status: str,
        duration_ms: float,
        detail: str = "",
    ) -> QaLandauTest:
        """Build one Landau test record."""

    def mutation_evidence(
        self,
        *,
        mutant_id: str,
        intent: str,
        target: str,
        anchor: str,
        applied: str,
        expectation: str,
        status: str,
        failures: tuple[str, ...] = (),
        tests_run: tuple[str, ...] = (),
        restored: bool = True,
        detail: str = "",
    ) -> QaMutationEvidence:
        """Build one mutation custody record."""

    def red_green_transition(
        self,
        *,
        mutant_id: str,
        baseline_passed: bool,
        mutated_failed: bool,
        restored_passed: bool,
        witness_tests_fired: tuple[str, ...],
        digest_before: str,
        digest_mutated: str,
        digest_restored: str,
    ) -> QaRedGreenTransition:
        """Build one RED/GREEN transition."""

    def software_qa_receipt(
        self,
        *,
        receipt_id: str,
        timestamp: str,
        commit_sha: str,
        tree_dirty: bool,
        target_scopes: tuple[str, ...],
        status: QaLabeled,
        soviet_audit: QaAuditSummary,
        landau_tests: tuple[QaLandauTest, ...],
        mutations: tuple[QaMutationEvidence, ...],
        red_green_transitions: tuple[QaRedGreenTransition, ...],
        tree_state_sha256: str,
        schema_version: str = "omega.software-qa-receipt.v1",
        authority_effect: str = "None",
        receipt_content_sha256: str = "",
    ) -> QaSoftwareReceipt:
        """Build one software QA receipt."""

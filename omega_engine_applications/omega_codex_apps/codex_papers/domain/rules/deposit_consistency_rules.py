"""Deposit-consistency rules (claim ledger, open gaps, links, host paths, licenses, custody counts, narration, manifest counts, fail-open verifiers). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from typing import Tuple

from .base_rule import BasePaperRule, NativePaperRule


class ClaimLedgerEvidenceResolvesRule(NativePaperRule):
    RULE_ID = "R_CLAIM_LEDGER_EVIDENCE_RESOLVES"


class OpenGapResolutionProseRule(NativePaperRule):
    RULE_ID = "R_OPEN_GAP_RESOLUTION_PROSE"


class DepositRelativeLinksResolveRule(NativePaperRule):
    RULE_ID = "R_DEPOSIT_RELATIVE_LINKS_RESOLVE"


class NoAbsoluteHostPathsRule(NativePaperRule):
    RULE_ID = "R_NO_ABSOLUTE_HOST_PATHS"


class LicenseDeclarationConsistencyRule(NativePaperRule):
    RULE_ID = "R_LICENSE_DECLARATION_CONSISTENCY"


class NoFloorAssertionsOnCustodyCountsRule(NativePaperRule):
    RULE_ID = "R_NO_FLOOR_ASSERTIONS_ON_CUSTODY_COUNTS"


class NoSessionNarrationInManuscriptRule(NativePaperRule):
    RULE_ID = "R_NO_SESSION_NARRATION_IN_MANUSCRIPT"


class ManifestCountProseMatchesRule(NativePaperRule):
    RULE_ID = "R_MANIFEST_COUNT_PROSE_MATCHES"


class VerifierNoFailOpenRule(NativePaperRule):
    RULE_ID = "R_VERIFIER_NO_FAIL_OPEN"


DEPOSIT_CONSISTENCY_RULES: Tuple[type[BasePaperRule], ...] = (
    ClaimLedgerEvidenceResolvesRule,
    OpenGapResolutionProseRule,
    DepositRelativeLinksResolveRule,
    NoAbsoluteHostPathsRule,
    LicenseDeclarationConsistencyRule,
    NoFloorAssertionsOnCustodyCountsRule,
    NoSessionNarrationInManuscriptRule,
    ManifestCountProseMatchesRule,
    VerifierNoFailOpenRule,
)


__all__ = [
    "ClaimLedgerEvidenceResolvesRule",
    "OpenGapResolutionProseRule",
    "DepositRelativeLinksResolveRule",
    "NoAbsoluteHostPathsRule",
    "LicenseDeclarationConsistencyRule",
    "NoFloorAssertionsOnCustodyCountsRule",
    "NoSessionNarrationInManuscriptRule",
    "ManifestCountProseMatchesRule",
    "VerifierNoFailOpenRule",
    "DEPOSIT_CONSISTENCY_RULES",
]

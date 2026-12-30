"""Supplement review and republication rules (PO-000 remediation checks C01-C17). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from typing import Tuple

from .base_rule import BasePaperRule, NativePaperRule


class BoundPremiseSingleSourceRule(NativePaperRule):
    RULE_ID = "R_BOUND_PREMISE_SINGLE_SOURCE"


class CoreWitnessReplayRule(NativePaperRule):
    RULE_ID = "R_CORE_WITNESS_REPLAY"


class CertificateSubcheckConjunctionRule(NativePaperRule):
    RULE_ID = "R_CERTIFICATE_SUBCHECK_CONJUNCTION"


class ModelBoundComparativeBenchmarkRule(NativePaperRule):
    RULE_ID = "R_MODEL_BOUND_BENCHMARK"


class StrictZipInDynamicsRule(NativePaperRule):
    RULE_ID = "R_STRICT_ZIP_DYNAMICS"


class LowerBoundNotPromotedToEnclosureRule(NativePaperRule):
    RULE_ID = "R_LOWER_BOUND_NOT_ENCLOSURE"


class QuantumCarrierAdmissionRule(NativePaperRule):
    RULE_ID = "R_QUANTUM_CARRIER_ADMISSION"


class CalibrationFieldCompletenessRule(NativePaperRule):
    RULE_ID = "R_CALIBRATION_FIELD_COMPLETENESS"


class ExactMatrixCoordinateValidationRule(NativePaperRule):
    RULE_ID = "R_EXACT_MATRIX_BOUNDS"


class LowestSupportedDependencyRule(NativePaperRule):
    RULE_ID = "R_LOWEST_SUPPORTED_DEPENDENCY"


class ExactScalarWhitelistRule(NativePaperRule):
    RULE_ID = "R_EXACT_SCALAR_WHITELIST"


class ObserverWitnessIntegrityRule(NativePaperRule):
    RULE_ID = "R_OBSERVER_WITNESS_INTEGRITY"


class FiniteFamilyContractRule(NativePaperRule):
    RULE_ID = "R_FINITE_FAMILY_CONTRACT"


class CapabilityInvariantPreservationRule(NativePaperRule):
    RULE_ID = "R_CAPABILITY_INVARIANT_PRESERVATION"


class DerivativeNormAdmissionRule(NativePaperRule):
    RULE_ID = "R_DERIVATIVE_NORM_ADMISSION"


class ArtifactOutputSeparationRule(NativePaperRule):
    RULE_ID = "R_ARTIFACT_OUTPUT_SEPARATION"


class DualCaseFactorizationRule(NativePaperRule):
    RULE_ID = "R_DUAL_CASE_FACTORIZATION"


SUPPLEMENT_REVIEW_RULES: Tuple[type[BasePaperRule], ...] = (
    BoundPremiseSingleSourceRule,
    CoreWitnessReplayRule,
    CertificateSubcheckConjunctionRule,
    ModelBoundComparativeBenchmarkRule,
    StrictZipInDynamicsRule,
    LowerBoundNotPromotedToEnclosureRule,
    QuantumCarrierAdmissionRule,
    CalibrationFieldCompletenessRule,
    ExactMatrixCoordinateValidationRule,
    LowestSupportedDependencyRule,
    ExactScalarWhitelistRule,
    ObserverWitnessIntegrityRule,
    FiniteFamilyContractRule,
    CapabilityInvariantPreservationRule,
    DerivativeNormAdmissionRule,
    ArtifactOutputSeparationRule,
    DualCaseFactorizationRule,
)


__all__ = [
    "BoundPremiseSingleSourceRule",
    "CoreWitnessReplayRule",
    "CertificateSubcheckConjunctionRule",
    "ModelBoundComparativeBenchmarkRule",
    "StrictZipInDynamicsRule",
    "LowerBoundNotPromotedToEnclosureRule",
    "QuantumCarrierAdmissionRule",
    "CalibrationFieldCompletenessRule",
    "ExactMatrixCoordinateValidationRule",
    "LowestSupportedDependencyRule",
    "ExactScalarWhitelistRule",
    "ObserverWitnessIntegrityRule",
    "FiniteFamilyContractRule",
    "CapabilityInvariantPreservationRule",
    "DerivativeNormAdmissionRule",
    "ArtifactOutputSeparationRule",
    "DualCaseFactorizationRule",
    "SUPPLEMENT_REVIEW_RULES",
]

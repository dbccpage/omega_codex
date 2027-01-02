"""Authority firewall for certificate promotion in Python omega_contracts."""

from __future__ import annotations
from pydantic import ConfigDict



from pydantic.dataclasses import dataclass
from enum import Enum


class PromotionVerdict(Enum):
    EVIDENCE_ONLY = "evidence_only"
    REQUIRES_HUMAN_AUTHORITY = "requires_human_authority"
    FORBIDDEN = "forbidden"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class PromotionDecision:
    verdict: PromotionVerdict
    reason_code: str
    message: str

    @property
    def authority_granted(self) -> bool:
        return False


def evaluate_certificate_promotion(authority_effect: str | None) -> PromotionDecision:
    """Decide what a declared authority effect licenses locally.

    The comparison goes through `parse_authority_effect` because the corpus
    spells this field eight different ways. This previously compared against
    lowercase "none" only, so the 99 contracts using the kernel-correct "None"
    fell through to REQUIRES_HUMAN_AUTHORITY instead of EVIDENCE_ONLY. Both
    verdicts carry `authority_granted == False`, so the firewall held -- which
    is why the misclassification survived unnoticed.

    An unrecognised spelling raises rather than defaulting. Treating a typo as
    "no authority" is the one direction this must never fail in.
    """
    from omega_engine_governance.contracts.authority_effect import (
        AuthorityEffectValue,
        parse_authority_effect,
    )

    parsed = parse_authority_effect(authority_effect)
    if parsed in (AuthorityEffectValue.NONE, AuthorityEffectValue.EVIDENCE_ONLY):
        return PromotionDecision(
            PromotionVerdict.EVIDENCE_ONLY,
            "NO_LOCAL_PROMOTION",
            "Local Python evidence cannot mint authority.",
        )
    return PromotionDecision(
        PromotionVerdict.REQUIRES_HUMAN_AUTHORITY,
        "EXTERNAL_AUTH_REQUIRED",
        "Promotion requires authenticated external authority from Jeremy/ooutwire.",
    )


__all__ = ["PromotionVerdict", "PromotionDecision", "evaluate_certificate_promotion"]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs
# Rust sha256: f8f118154b018d681fcda50aacd231cad3cc62934378186f138ecfe650ff8709
# Structural parity only; no behavioral or authority claim.
from pydantic.dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


# The Rust value is intentionally not guessed by the structural mirror.
CHECKED_PACKET_CERTIFICATE_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
RECEIPT_DAG_VERIFICATION_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
AUTHORITY_WITNESS_ATTESTATION_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
HUMAN_PROMOTION_EVENT_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
AUTHORIZED_LOCAL_RESULT_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
PUBLISHED_PROJECTION_SCHEMA_VERSION: Any = None


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class CheckedPacketCertificateMaterialV1(_RustSurfaceObject):
    """Structural mirror of Rust ``CheckedPacketCertificateMaterialV1``."""

    schema_version: Any = None
    packet_id: Any = None
    packet_replay_hash: Any = None
    terminal: Any = None
    descent_witness: Any = None
    is_auth: Any = None
    evidence_ceiling: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "packet_id",
            "packet_replay_hash",
            "terminal",
            "descent_witness",
            "is_auth",
            "evidence_ceiling",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "CheckedPacketCertificateMaterialV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class CheckedPacketCertificateV1(_RustSurfaceObject):
    """Structural mirror of Rust ``CheckedPacketCertificateV1``."""

    material: Any = None
    certificate_sha256: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("material", "certificate_sha256")
        if len(args) > len(names):
            raise TypeError(
                "CheckedPacketCertificateV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::validate"
    )


def terminal(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``terminal``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::terminal"
    )


def packet_id(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``packet_id``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::packet_id"
    )


def packet_replay_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``packet_replay_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::packet_replay_hash"
    )


def witness(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``witness``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::witness"
    )


def is_auth(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_auth``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::is_auth"
    )


def evidence_ceiling(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``evidence_ceiling``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::evidence_ceiling"
    )


def authority_effect(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``authority_effect``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::authority_effect"
    )


def seal_checked_packet_certificate_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``seal_checked_packet_certificate_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::seal_checked_packet_certificate_v1"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class DeterministicReceiptDagVerificationV1(_RustSurfaceObject):
    """Structural mirror of Rust ``DeterministicReceiptDagVerificationV1``."""

    schema_version: Any = None
    certificate_sha256: Any = None
    receipt_dag_sha256: Any = None
    receipt_count: Any = None
    verified_receipt_count: Any = None
    acyclic: Any = None
    rank_ordered: Any = None
    dependencies_complete: Any = None
    evidence_ceiling: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "certificate_sha256",
            "receipt_dag_sha256",
            "receipt_count",
            "verified_receipt_count",
            "acyclic",
            "rank_ordered",
            "dependencies_complete",
            "evidence_ceiling",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "DeterministicReceiptDagVerificationV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class AuthorityWitnessAttestationV1(_RustSurfaceObject):
    """Structural mirror of Rust ``AuthorityWitnessAttestationV1``."""

    schema_version: Any = None
    attestation_id: Any = None
    certificate_sha256: Any = None
    receipt_dag_sha256: Any = None
    producer_identity_id: Any = None
    independent_evaluator_identity_id: Any = None
    authority_witness_identity_id: Any = None
    identities_independent: Any = None
    promotion_conditions_satisfied: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "attestation_id",
            "certificate_sha256",
            "receipt_dag_sha256",
            "producer_identity_id",
            "independent_evaluator_identity_id",
            "authority_witness_identity_id",
            "identities_independent",
            "promotion_conditions_satisfied",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "AuthorityWitnessAttestationV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


HumanPromotionDecisionV1 = Enum(
    "HumanPromotionDecisionV1", {"Promote": "Promote", "Reject": "Reject"}, type=str
)
HumanPromotionDecisionV1.__doc__ = (
    "Structural mirror of Rust ``HumanPromotionDecisionV1`` variants."
)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class HumanPromotionEventV1(_RustSurfaceObject):
    """Structural mirror of Rust ``HumanPromotionEventV1``."""

    schema_version: Any = None
    decision_id: Any = None
    recorded_by_host_id: Any = None
    human_actor_id: Any = None
    policy_epoch: Any = None
    certificate_sha256: Any = None
    receipt_dag_sha256: Any = None
    scope: Any = None
    decision: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "decision_id",
            "recorded_by_host_id",
            "human_actor_id",
            "policy_epoch",
            "certificate_sha256",
            "receipt_dag_sha256",
            "scope",
            "decision",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "HumanPromotionEventV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class HostPromotionCapabilityV1(_RustSurfaceObject):
    """Structural mirror of Rust ``HostPromotionCapabilityV1``."""

    authenticated_host_id: Any = None
    authenticated_human_actor_id: Any = None
    policy_epoch: Any = None
    _seal: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "authenticated_host_id",
            "authenticated_human_actor_id",
            "policy_epoch",
            "_seal",
        )
        if len(args) > len(names):
            raise TypeError(
                "HostPromotionCapabilityV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class AuthorizedLocalResultV1(_RustSurfaceObject):
    """Structural mirror of Rust ``AuthorizedLocalResultV1``."""

    schema_version: Any = None
    certificate_sha256: Any = None
    receipt_dag_sha256: Any = None
    authority_witness_attestation_id: Any = None
    human_decision_id: Any = None
    scope: Any = None
    evidence_ceiling: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "certificate_sha256",
            "receipt_dag_sha256",
            "authority_witness_attestation_id",
            "human_decision_id",
            "scope",
            "evidence_ceiling",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError(
                "AuthorizedLocalResultV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def certificate_sha256(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``certificate_sha256``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::certificate_sha256"
    )


def receipt_dag_sha256(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``receipt_dag_sha256``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::receipt_dag_sha256"
    )


def scope(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``scope``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::scope"
    )


def promote_authorized_local_result_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``promote_authorized_local_result_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::promote_authorized_local_result_v1"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class PublishedProjectionV1(_RustSurfaceObject):
    """Structural mirror of Rust ``PublishedProjectionV1``."""

    bytes: Any = None
    projection_sha256: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("bytes", "projection_sha256")
        if len(args) > len(names):
            raise TypeError(
                "PublishedProjectionV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def bytes(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``bytes``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::bytes"
    )


def projection_sha256(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``projection_sha256``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::projection_sha256"
    )


def verify_self_digest(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``verify_self_digest``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::verify_self_digest"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class DeterministicPublisher(_RustSurfaceObject):
    """Structural mirror of Rust ``DeterministicPublisher``."""

    authorized: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("authorized",)
        if len(args) > len(names):
            raise TypeError(
                "DeterministicPublisher received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


# The Rust value is intentionally not guessed by the structural mirror.
fn: Any = None


def publish(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``publish``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/certificate_promotion.rs::publish"
    )


CertificatePromotionContractError = Enum(
    "CertificatePromotionContractError",
    {
        "Json": "Json",
        "ProjectionDigestMismatch": "ProjectionDigestMismatch",
        "SchemaMismatch": "SchemaMismatch",
        "EmptyField": "EmptyField",
        "InvalidHash": "InvalidHash",
        "AuthorityExpansion": "AuthorityExpansion",
        "TerminalMismatch": "TerminalMismatch",
        "ReplayMismatch": "ReplayMismatch",
        "CertificateHashMismatch": "CertificateHashMismatch",
        "CertificateBindingMismatch": "CertificateBindingMismatch",
        "ReceiptDagBindingMismatch": "ReceiptDagBindingMismatch",
        "ReceiptDagIncomplete": "ReceiptDagIncomplete",
        "ReceiptDagUnverified": "ReceiptDagUnverified",
        "EvidenceCeilingMismatch": "EvidenceCeilingMismatch",
        "WitnessIndependenceFailed": "WitnessIndependenceFailed",
        "AuthorityWitnessRefused": "AuthorityWitnessRefused",
        "HumanPromotionRefused": "HumanPromotionRefused",
        "HostCapabilityMismatch": "HostCapabilityMismatch",
        "Authority": "Authority",
    },
    type=str,
)
CertificatePromotionContractError.__doc__ = (
    "Structural mirror of Rust ``CertificatePromotionContractError`` variants."
)


# END GENERATED RUST SURFACE





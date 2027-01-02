"""Evidence-only artifact policy helpers for the Python contract mirror."""

from __future__ import annotations
from pydantic import ConfigDict



from pydantic.dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping


class ArtifactPolicyVerdict(Enum):
    ACCEPT = "accept"
    REJECT = "reject"
    REVIEW = "review"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class ArtifactPolicyDecision:
    verdict: ArtifactPolicyVerdict
    reason_code: str
    message: str

    @property
    def ok(self) -> bool:
        return self.verdict is ArtifactPolicyVerdict.ACCEPT


def evaluate_authority_effect(data: Mapping[str, Any]) -> ArtifactPolicyDecision:
    effect = data.get("authority_effect", "none")
    if effect in (None, "none"):
        return ArtifactPolicyDecision(
            ArtifactPolicyVerdict.ACCEPT,
            "NO_AUTHORITY_EFFECT",
            "Artifact declares no authority effect.",
        )
    if effect == "evidence_only":
        return ArtifactPolicyDecision(
            ArtifactPolicyVerdict.REVIEW,
            "EVIDENCE_ONLY",
            "Artifact is evidence-only and cannot authorize promotion.",
        )
    return ArtifactPolicyDecision(
        ArtifactPolicyVerdict.REJECT,
        "AUTHORITY_EFFECT_REQUIRES_FIREWALL",
        f"Authority effect requires external authorization: {effect!r}",
    )


__all__ = [
    "ArtifactPolicyVerdict",
    "ArtifactPolicyDecision",
    "evaluate_authority_effect",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs
# Rust sha256: 4c8eb5b5c825b5e92c3c8d722e7dc05db0bc8f6a47ce6191943909c23b3cf2d1
# Structural parity only; no behavioral or authority claim.
from pydantic.dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402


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
ARTIFACT_POLICY_SCHEMA_V1: Any = None


VisibilityClassV1 = Enum(
    "VisibilityClassV1",
    {
        "Public": "Public",
        "Internal": "Internal",
        "Private": "Private",
        "Proprietary": "Proprietary",
    },
    type=str,
)
VisibilityClassV1.__doc__ = "Structural mirror of Rust ``VisibilityClassV1`` variants."


RetentionClassV1 = Enum(
    "RetentionClassV1",
    {"Ephemeral": "Ephemeral", "Project": "Project", "Archive": "Archive"},
    type=str,
)
RetentionClassV1.__doc__ = "Structural mirror of Rust ``RetentionClassV1`` variants."


ArtifactRouteV1 = Enum(
    "ArtifactRouteV1",
    {
        "InternalModel": "InternalModel",
        "ExternalModel": "ExternalModel",
        "Log": "Log",
        "Memory": "Memory",
        "Publication": "Publication",
    },
    type=str,
)
ArtifactRouteV1.__doc__ = "Structural mirror of Rust ``ArtifactRouteV1`` variants."


ArtifactLicenseV1 = Enum(
    "ArtifactLicenseV1",
    {"Licensed": "Licensed", "Unlicensed": "Unlicensed", "Unknown": "Unknown"},
    type=str,
)
ArtifactLicenseV1.__doc__ = "Structural mirror of Rust ``ArtifactLicenseV1`` variants."


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class ArtifactPolicyV1(_RustSurfaceObject):
    """Structural mirror of Rust ``ArtifactPolicyV1``."""

    schema_version: Any = None
    artifact_id: Any = None
    visibility: Any = None
    retention: Any = None
    permitted_observers: Any = None
    permitted_routes: Any = None
    license: Any = None
    provenance_sha256: Any = None
    expires_at_epoch_seconds: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "schema_version",
            "artifact_id",
            "visibility",
            "retention",
            "permitted_observers",
            "permitted_routes",
            "license",
            "provenance_sha256",
            "expires_at_epoch_seconds",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError("ArtifactPolicyV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::validate"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class PolicyArtifactV1(_RustSurfaceObject):
    """Structural mirror of Rust ``PolicyArtifactV1``."""

    artifact_id: Any = None
    bytes: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("artifact_id", "bytes")
        if len(args) > len(names):
            raise TypeError("PolicyArtifactV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class RedactionRuleV1(_RustSurfaceObject):
    """Structural mirror of Rust ``RedactionRuleV1``."""

    literal: Any = None
    replacement: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("literal", "replacement")
        if len(args) > len(names):
            raise TypeError("RedactionRuleV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class RedactionReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``RedactionReceiptV1``."""

    artifact_id: Any = None
    input_sha256: Any = None
    output_sha256: Any = None
    rule_count: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "artifact_id",
            "input_sha256",
            "output_sha256",
            "rule_count",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError("RedactionReceiptV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def artifact_id(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``artifact_id``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::artifact_id"
    )


def input_sha256(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``input_sha256``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::input_sha256"
    )


def output_sha256(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``output_sha256``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::output_sha256"
    )


# The Rust value is intentionally not guessed by the structural mirror.
fn: Any = None


def authority_effect(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``authority_effect``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::authority_effect"
    )


def redact_artifact_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``redact_artifact_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::redact_artifact_v1"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class RouteReceiptV1(_RustSurfaceObject):
    """Structural mirror of Rust ``RouteReceiptV1``."""

    artifact_id: Any = None
    artifact_sha256: Any = None
    route: Any = None
    observer_id: Any = None
    redaction_receipt_sha256: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "artifact_id",
            "artifact_sha256",
            "route",
            "observer_id",
            "redaction_receipt_sha256",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError("RouteReceiptV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def gate_artifact_route_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``gate_artifact_route_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::gate_artifact_route_v1"
    )


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class PublicationArtifactV1(_RustSurfaceObject):
    """Structural mirror of Rust ``PublicationArtifactV1``."""

    artifact_id: Any = None
    artifact_sha256: Any = None
    provenance_sha256: Any = None
    license_identifier: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "artifact_id",
            "artifact_sha256",
            "provenance_sha256",
            "license_identifier",
        )
        if len(args) > len(names):
            raise TypeError(
                "PublicationArtifactV1 received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False, config=ConfigDict(arbitrary_types_allowed=True))
class PublicationPlanV1(_RustSurfaceObject):
    """Structural mirror of Rust ``PublicationPlanV1``."""

    artifacts: Any = None
    human_promotion_recorded: Any = None
    publication_performed: Any = None
    authority_effect: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "artifacts",
            "human_promotion_recorded",
            "publication_performed",
            "authority_effect",
        )
        if len(args) > len(names):
            raise TypeError("PublicationPlanV1 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def build_publication_plan_v1(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``build_publication_plan_v1``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/artifact_policy.rs::build_publication_plan_v1"
    )


ArtifactPolicyError = Enum(
    "ArtifactPolicyError",
    {
        "SchemaVersion": "SchemaVersion",
        "InvalidPolicy": "InvalidPolicy",
        "ArtifactPolicyMismatch": "ArtifactPolicyMismatch",
        "AuthorityExpansion": "AuthorityExpansion",
        "Expired": "Expired",
        "RouteRefused": "RouteRefused",
        "PrivateExternalRoute": "PrivateExternalRoute",
        "RedactionRequired": "RedactionRequired",
        "InvalidRedaction": "InvalidRedaction",
        "RedactionDidNotApply": "RedactionDidNotApply",
        "RedactionReceiptMismatch": "RedactionReceiptMismatch",
        "Unlicensed": "Unlicensed",
        "UnknownLicense": "UnknownLicense",
        "HumanPromotionRequired": "HumanPromotionRequired",
        "Json": "Json",
    },
    type=str,
)
ArtifactPolicyError.__doc__ = (
    "Structural mirror of Rust ``ArtifactPolicyError`` variants."
)


# END GENERATED RUST SURFACE





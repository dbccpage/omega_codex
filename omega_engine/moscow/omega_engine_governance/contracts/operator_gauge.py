"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/operator_gauge.rs
Rust SHA-256: d8a410004eec4538da3b9c955878b21fc4b5f1b14636d1d8fe7e0b2caf1093ee
"""

from __future__ import annotations
from pydantic import ConfigDict



from dataclasses import field
from pydantic.dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/operator_gauge.rs"
RUST_SOURCE_SHA256 = "d8a410004eec4538da3b9c955878b21fc4b5f1b14636d1d8fe7e0b2caf1093ee"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class OperatorOperationV1(Enum):
    CanonicalJsonEcho = "CanonicalJsonEcho"
    CarrierLift = "CarrierLift"


class OperatorCapabilityV1(Enum):
    CanonicalJson = "CanonicalJson"
    CarrierTransition = "CarrierTransition"
    DeterministicReplay = "DeterministicReplay"
    ModelProfile = "ModelProfile"


class OperatorPermissionV1(Enum):
    ReadFixture = "ReadFixture"
    WriteReceipt = "WriteReceipt"


class OperatorWitnessRequirementV1(Enum):
    Producer = "Producer"
    IndependentEvaluator = "IndependentEvaluator"
    AuthorityWitness = "AuthorityWitness"


class ModelProviderV1(Enum):
    Codex = "Codex"


class RuntimeGaugeV1(Enum):
    Fixture = "Fixture"
    ModelProfile = "ModelProfile"


class GaugeExecutionModeV1(Enum):
    DeterministicFixture = "DeterministicFixture"
    ModelFixtureReplay = "ModelFixtureReplay"


class OperatorRegistryContractError(Enum):
    found = "found"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class GaugeBindingV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class ModelGaugeProfileV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class OperatorInputV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class OperatorManifestV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class OperatorOutputV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class OperatorRegistryV1:
    fields: Mapping[str, Any] = field(default_factory=dict)


def binding(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::binding"
    )


def manifest(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::manifest"
    )


def require_nonempty_map(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_nonempty_map"
    )


def require_nonempty_sorted_paths(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_nonempty_sorted_paths"
    )


def require_nonempty_sorted_texts(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_nonempty_sorted_texts"
    )


def require_relative_file_path(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_relative_file_path"
    )


def require_schema(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_schema"
    )


def require_sha256(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_sha256"
    )


def require_sorted_texts(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_sorted_texts"
    )


def require_text(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::require_text"
    )


def validate(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::validate"
    )


def validate_substitution(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/operator_gauge.rs::validate_substitution"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "OperatorOperationV1",
        "detail": {"variants": ["CanonicalJsonEcho", "CarrierLift"]},
    },
    {
        "kind": "enum",
        "name": "OperatorCapabilityV1",
        "detail": {
            "variants": [
                "CanonicalJson",
                "CarrierTransition",
                "DeterministicReplay",
                "ModelProfile",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "OperatorPermissionV1",
        "detail": {"variants": ["ReadFixture", "WriteReceipt"]},
    },
    {
        "kind": "enum",
        "name": "OperatorWitnessRequirementV1",
        "detail": {
            "variants": ["Producer", "IndependentEvaluator", "AuthorityWitness"]
        },
    },
    {"kind": "enum", "name": "ModelProviderV1", "detail": {"variants": ["Codex"]}},
    {
        "kind": "enum",
        "name": "RuntimeGaugeV1",
        "detail": {"variants": ["Fixture", "ModelProfile"]},
    },
    {
        "kind": "enum",
        "name": "GaugeExecutionModeV1",
        "detail": {"variants": ["DeterministicFixture", "ModelFixtureReplay"]},
    },
    {
        "kind": "enum",
        "name": "OperatorRegistryContractError",
        "detail": {"variants": ["found"]},
    },
    {"kind": "struct", "name": "GaugeBindingV1", "detail": {}},
    {"kind": "struct", "name": "ModelGaugeProfileV1", "detail": {}},
    {"kind": "struct", "name": "OperatorInputV1", "detail": {}},
    {"kind": "struct", "name": "OperatorManifestV1", "detail": {}},
    {"kind": "struct", "name": "OperatorOutputV1", "detail": {}},
    {"kind": "struct", "name": "OperatorRegistryV1", "detail": {}},
    {"kind": "function", "name": "binding", "detail": {}},
    {"kind": "function", "name": "manifest", "detail": {}},
    {"kind": "function", "name": "require_nonempty_map", "detail": {}},
    {"kind": "function", "name": "require_nonempty_sorted_paths", "detail": {}},
    {"kind": "function", "name": "require_nonempty_sorted_texts", "detail": {}},
    {"kind": "function", "name": "require_relative_file_path", "detail": {}},
    {"kind": "function", "name": "require_schema", "detail": {}},
    {"kind": "function", "name": "require_sha256", "detail": {}},
    {"kind": "function", "name": "require_sorted_texts", "detail": {}},
    {"kind": "function", "name": "require_text", "detail": {}},
    {"kind": "function", "name": "validate", "detail": {}},
    {"kind": "function", "name": "validate_substitution", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_engine_governance/contracts/src/operator_gauge.rs
# Rust sha256: d8a410004eec4538da3b9c955878b21fc4b5f1b14636d1d8fe7e0b2caf1093ee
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
OPERATOR_MANIFEST_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
GAUGE_BINDING_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
OPERATOR_REGISTRY_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
OPERATOR_INPUT_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
OPERATOR_OUTPUT_SCHEMA_VERSION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
OPERATOR_REGISTRY_MAX_OPERATORS: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
OPERATOR_REGISTRY_MAX_BINDINGS: Any = None


# END GENERATED RUST SURFACE






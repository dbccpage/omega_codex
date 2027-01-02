"""Python contract binding audit API mirroring `src/binding.rs`.

This is a semantic Python port for the pieces used by the Python QA rail.
It preserves the Rust authority firewall intent: descriptors can be audited,
but audits do not mint authority.
"""

from __future__ import annotations
from pydantic import ConfigDict



from dataclasses import field
from pydantic.dataclasses import dataclass
from typing import Any, Optional, Type

from omega_engine_governance.contracts import (
    AuthorityEffect,
    ComponentRole,
    ContractCategory,
    ContractStatus,
    SchemaHash,
)

RUST_SOURCE_PATH = "src/binding.rs"
RUST_SOURCE_SHA256 = "e5d8e83767e0f4cd3a79c55183b28deffca3176461c7e2afdb03731b3419c1d8"
PORT_STATUS = "semantic_python_port_partial"


class LawBinding:
    def __init__(self, value: Optional[Any] = None) -> None:
        self.value = value

    def is_required(self) -> bool:
        return self.value is not None

    def is_forbidden(self) -> bool:
        return self.value is None

    @classmethod
    def required(cls, value: Any) -> "LawBinding":
        return cls(value)

    @classmethod
    def forbidden(cls) -> "LawBinding":
        return cls(None)

    def __eq__(self, other: Any) -> bool:
        return isinstance(other, LawBinding) and self.value == other.value

    def __repr__(self) -> str:
        return f"Required({self.value!r})" if self.is_required() else "Forbidden"


class TypeBinding:
    def __init__(
        self, concrete_type: Optional[Type[Any]] = None, name: Optional[str] = None
    ) -> None:
        self.concrete_type = concrete_type
        self.name = name

    def is_concrete(self) -> bool:
        return self.concrete_type is not None

    def is_not_applicable(self) -> bool:
        return self.concrete_type is None and self.name == "NotApplicable"

    def is_forbidden(self) -> bool:
        return self.concrete_type is None and self.name == "Forbidden"

    @classmethod
    def concrete(cls, concrete_type: Type[Any], name: str) -> "TypeBinding":
        return cls(concrete_type, name)

    @classmethod
    def not_applicable(cls) -> "TypeBinding":
        return cls(None, "NotApplicable")

    @classmethod
    def forbidden(cls) -> "TypeBinding":
        return cls(None, "Forbidden")

    def __eq__(self, other: Any) -> bool:
        return (
            isinstance(other, TypeBinding)
            and self.concrete_type == other.concrete_type
            and self.name == other.name
        )

    def __repr__(self) -> str:
        return (
            f"Concrete({self.concrete_type.__name__}, {self.name!r})"
            if self.concrete_type is not None
            else str(self.name)
        )


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class ContractDescriptor:
    id: str
    category: ContractCategory
    role: ComponentRole
    status: ContractStatus
    authority_effect: AuthorityEffect
    phi_law: LawBinding = field(default_factory=LawBinding.forbidden)
    structure_law: LawBinding = field(default_factory=LawBinding.forbidden)
    effect_law: LawBinding = field(default_factory=LawBinding.forbidden)
    input_type: TypeBinding = field(default_factory=TypeBinding.not_applicable)
    output_type: TypeBinding = field(default_factory=TypeBinding.not_applicable)
    subject_type: TypeBinding = field(default_factory=TypeBinding.not_applicable)
    runtime_state_type: TypeBinding = field(default_factory=TypeBinding.not_applicable)
    evidence_requirements: list[str] = field(default_factory=list)
    forbidden_authority: list[AuthorityEffect] = field(default_factory=list)
    schema_hash: SchemaHash = field(default_factory=lambda: SchemaHash(bytes([0] * 32)))


class BoundContract:
    DESCRIPTOR: Optional[ContractDescriptor] = None
    Input: Type[Any] = type(None)
    Output: Type[Any] = type(None)
    Subject: Type[Any] = type(None)
    RuntimeState: Type[Any] = type(None)


class ImplementsContract:
    @classmethod
    def contract_descriptor(cls) -> ContractDescriptor:
        raise NotImplementedError


class ContractAuditError(Exception):
    pass


def _descriptor_id(descriptor: ContractDescriptor | None) -> str:
    return descriptor.id if descriptor is not None else "Unknown"


def _ensure_type_eq(
    descriptor: ContractDescriptor,
    field_name: str,
    expected: TypeBinding,
    actual_type: Type[Any],
) -> None:
    if expected.is_forbidden() or expected.is_not_applicable():
        if actual_type is not type(None):
            raise ContractAuditError(
                f"CONTRACT VIOLATION [{descriptor.id}] {field_name} type identity mismatch, schema_hash={descriptor.schema_hash}"
            )
    elif expected.is_concrete() and actual_type != expected.concrete_type:
        raise ContractAuditError(
            f"CONTRACT VIOLATION [{descriptor.id}] {field_name} type identity mismatch, schema_hash={descriptor.schema_hash}"
        )


def audit_contract_type_bindings(
    contract_cls: Type[BoundContract],
) -> ContractDescriptor:
    descriptor = contract_cls.DESCRIPTOR
    if descriptor is None:
        raise ContractAuditError("Contract has no DESCRIPTOR defined")
    _ensure_type_eq(descriptor, "input_type", descriptor.input_type, contract_cls.Input)
    _ensure_type_eq(
        descriptor, "output_type", descriptor.output_type, contract_cls.Output
    )
    _ensure_type_eq(
        descriptor, "subject_type", descriptor.subject_type, contract_cls.Subject
    )
    _ensure_type_eq(
        descriptor,
        "runtime_state_type",
        descriptor.runtime_state_type,
        contract_cls.RuntimeState,
    )
    if descriptor.authority_effect in descriptor.forbidden_authority:
        raise ContractAuditError(
            f"CONTRACT VIOLATION [{descriptor.id}] forbidden authority effect {descriptor.authority_effect}"
        )
    return descriptor


def audit_contract(contract_cls: Type[BoundContract]) -> ContractDescriptor:
    return audit_contract_type_bindings(contract_cls)


def audit_implementation(
    impl_cls: Type[ImplementsContract], contract_cls: Type[BoundContract]
) -> ContractDescriptor:
    descriptor = impl_cls.contract_descriptor()
    if descriptor is not contract_cls.DESCRIPTOR:
        raise ContractAuditError(
            f"CONTRACT VIOLATION [{_descriptor_id(contract_cls.DESCRIPTOR)}] implementation descriptor mismatch with bound contract"
        )
    return audit_contract_type_bindings(contract_cls)


class GeneratedContractImage:
    pass


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


__all__ = [
    "LawBinding",
    "TypeBinding",
    "ContractDescriptor",
    "BoundContract",
    "GeneratedContractImage",
    "ImplementsContract",
    "ContractAuditError",
    "audit_contract_type_bindings",
    "audit_contract",
    "audit_implementation",
    "source_identity",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs
# Rust sha256: e5d8e83767e0f4cd3a79c55183b28deffca3176461c7e2afdb03731b3419c1d8
# Structural parity only; no behavioral or authority claim.
from pydantic.dataclasses import dataclass  # noqa: E402
from typing import TypeAlias  # noqa: E402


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


def of(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``of``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::of"
    )


def name(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``name``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::name"
    )


EvidenceRequirement: TypeAlias = Any


def id(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``id``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::id"
    )


def category(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``category``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::category"
    )


def role(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``role``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::role"
    )


def status(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``status``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::status"
    )


def authority_effect(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``authority_effect``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::authority_effect"
    )


def phi_law(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``phi_law``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::phi_law"
    )


def structure_law(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``structure_law``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::structure_law"
    )


def effect_law(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``effect_law``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::effect_law"
    )


def input_type(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``input_type``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::input_type"
    )


def output_type(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``output_type``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::output_type"
    )


def subject_type(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``subject_type``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::subject_type"
    )


def runtime_state_type(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``runtime_state_type``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::runtime_state_type"
    )


def schema_hash(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``schema_hash``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_engine_governance/contracts/src/binding.rs::schema_hash"
    )


# END GENERATED RUST SURFACE





"""Pure DDD Value Objects and enums for Aleph IR.

AuthorityEffect: None.

Every Value Object is an immutable frozen dataclass with invariant validation
and exact-type equality (`type(self) is not type(other)`). `ReconstructionLevel`
and `FailureClass` align with `documentation/lfir_rf_mapping.md`.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from enum import Enum

_HEX64 = re.compile(r"^[0-9a-f]{64}$")


@dataclass(frozen=True, eq=False)
class ModuleIdentity:
    """Canonical structured Lean module identity (e.g. `Aleph.«0.8.1.0.9.MarkedPartition»`)."""

    canonical: str

    def __post_init__(self) -> None:
        if type(self.canonical) is not str or not self.canonical.strip():
            raise ValueError(f"ModuleIdentity requires non-empty str, got {self.canonical!r}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.canonical == other.canonical

    def __hash__(self) -> int:
        return hash((type(self), self.canonical))


@dataclass(frozen=True, eq=False)
class Sha256Digest:
    """Exact 64-character lowercase hexadecimal SHA-256 digest."""

    hex_value: str

    def __post_init__(self) -> None:
        if type(self.hex_value) is not str or not _HEX64.fullmatch(self.hex_value):
            raise ValueError(
                f"Sha256Digest requires 64 lowercase hex chars, got {self.hex_value!r}"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.hex_value == other.hex_value

    def __hash__(self) -> int:
        return hash((type(self), self.hex_value))


@dataclass(frozen=True, eq=False)
class NodeKey:
    """Stable content-addressed key for an expression DAG node."""

    digest: str

    def __post_init__(self) -> None:
        if type(self.digest) is not str or not self.digest.strip():
            raise ValueError(f"NodeKey requires non-empty str, got {self.digest!r}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.digest == other.digest

    def __hash__(self) -> int:
        return hash((type(self), self.digest))


@dataclass(frozen=True, eq=False)
class ToolchainVersion:
    """Explicit Lean compiler version string (never conflates pinned vs checked)."""

    version: str

    def __post_init__(self) -> None:
        if type(self.version) is not str or not self.version.strip():
            raise ValueError(f"ToolchainVersion requires non-empty str, got {self.version!r}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.version == other.version

    def __hash__(self) -> int:
        return hash((type(self), self.version))


@dataclass(frozen=True, eq=False)
class DemandContract:
    """Named demand and the explicit terms under which a result has force."""

    name: str
    terms: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if type(self.name) is not str or not self.name.strip():
            raise ValueError(f"DemandContract requires non-empty name, got {self.name!r}")
        if type(self.terms) is not tuple or not all(type(t) is str for t in self.terms):
            raise ValueError(f"DemandContract terms must be tuple[str, ...], got {self.terms!r}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.name, self.terms) == (other.name, other.terms)

    def __hash__(self) -> int:
        return hash((type(self), self.name, self.terms))


class ReconstructionLevel(str, Enum):
    """LFIR reconstruction levels R0–R5 (`documentation/lfir_rf_mapping.md`)."""

    R0_INDEXED = "R0"
    R1_CLASSIFIED = "R1"
    R2_STRUCTURALLY_DECOMPOSED = "R2"
    R3_DEFINITIONALLY_RECONSTRUCTED = "R3"
    R4_MATHEMATICALLY_RECONSTRUCTED = "R4"
    R5_FOUNDATION_RELATIVE = "R5"


class FailureClass(str, Enum):
    """LFIR failure taxonomy F01–F14 (`documentation/lfir_rf_mapping.md`).

    Fence: F04, F06, and F07 never establish F10.
    """

    F01_SOURCE_PARSE = "F01"
    F02_ELABORATION = "F02"
    F03_MISSING_ENV = "F03"
    F04_UNSUPPORTED_EXPR = "F04"
    F05_MISSING_CLASSIFICATION = "F05"
    F06_MISSING_DECOMPOSITION_RULE = "F06"
    F07_MISSING_RECONSTRUCTION_RULE = "F07"
    F08_RECONSTRUCTION_MISMATCH = "F08"
    F09_MISSING_ASSUMPTION = "F09"
    F10_CANDIDATE_MISSING_PRIMITIVE = "F10"
    F11_AMBIGUOUS_DECOMPOSITION = "F11"
    F12_RESOURCE_EXHAUSTION = "F12"
    F13_UNRESOLVED_EQUIVALENCE = "F13"
    F14_UNACCOUNTED_HOST_COMMITMENT = "F14"

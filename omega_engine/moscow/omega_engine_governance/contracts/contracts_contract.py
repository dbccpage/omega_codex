"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/contracts_contract.rs
Rust SHA-256: eea2b81b0a0783ecffcc9c641498e1fe94f06d2dbb8e72d06e86e3e64fd17695
"""

from __future__ import annotations
from pydantic import ConfigDict



from dataclasses import field
from pydantic.dataclasses import dataclass
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/contracts_contract.rs"
RUST_SOURCE_SHA256 = "eea2b81b0a0783ecffcc9c641498e1fe94f06d2dbb8e72d06e86e3e64fd17695"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class SubjectKind(Enum):
    BaseType = "BaseType"
    Lambda = "Lambda"
    Reducer = "Reducer"
    Transform = "Transform"
    Adapter = "Adapter"
    AlgebraLaw = "AlgebraLaw"
    Engine = "Engine"
    MetaRule = "MetaRule"
    AnalysisUnit = "AnalysisUnit"
    Pipeline = "Pipeline"
    PolicyArtifact = "PolicyArtifact"
    ActionExecutor = "ActionExecutor"
    TraceArtifact = "TraceArtifact"
    ValidationUnit = "ValidationUnit"
    Validation = "Validation"
    Runtime = "Runtime"


class Boundary(Enum):
    UbiquitousSheaf = "UbiquitousSheaf"
    Domain = "Domain"
    DomainCodomain = "DomainCodomain"
    SourceTarget = "SourceTarget"
    Carrier = "Carrier"


class Guarantee(Enum):
    Deterministic = "Deterministic"
    Pure = "Pure"
    ReadOnly = "ReadOnly"
    SameDomain = "SameDomain"
    PhiNonIncreasing = "PhiNonIncreasing"
    Idempotent = "Idempotent"
    BoundedComputation = "BoundedComputation"


class Prohibition(Enum):
    NoSearch = "NoSearch"
    NoMutation = "NoMutation"
    NoHiddenState = "NoHiddenState"
    NoRuntimeExecution = "NoRuntimeExecution"
    NoExternalEffects = "NoExternalEffects"
    NoHeuristics = "NoHeuristics"
    NoTraversal = "NoTraversal"
    NoOptimization = "NoOptimization"
    NoOperatorSimulation = "NoOperatorSimulation"
    NoImplicitCoercion = "NoImplicitCoercion"
    NoPolicyInference = "NoPolicyInference"


class Totality(Enum):
    Total = "Total"
    Partial = "Partial"


class ConversionSemantics(Enum):
    Preserving = "Preserving"
    Lossy = "Lossy"
    Partial = "Partial"


class PhiBehavior(Enum):
    Preserving = "Preserving"
    DeclaredChange = "DeclaredChange"
    Undefined = "Undefined"


class EqualityNotion(Enum):
    Structural = "Structural"
    Semantic = "Semantic"


class AssociativityMode(Enum):
    Strict = "Strict"
    OrderedOnly = "OrderedOnly"
    NotApplicable = "NotApplicable"


class ClosureMode(Enum):
    Typed = "Typed"
    Partial = "Partial"
    ForbiddenAcrossBoundary = "ForbiddenAcrossBoundary"


class NormalizationStatus(Enum):
    None_ = "None"
    Exists = "Exists"


class PhiCompatibility(Enum):
    NonIncreasing = "NonIncreasing"
    StrictlyReducing = "StrictlyReducing"
    PreservedAcrossAdapter = "PreservedAcrossAdapter"
    MonotoneBound = "MonotoneBound"
    Constrained = "Constrained"
    Unconstrained = "Unconstrained"
    NotApplicable = "NotApplicable"


class ObjectKind(Enum):
    BasisOperator = "BasisOperator"
    Adapter = "Adapter"
    StateSignature = "StateSignature"
    Other = "Other"


class MorphismKind(Enum):
    TypedMorphism = "TypedMorphism"
    Operator = "Operator"
    Adapter = "Adapter"
    Signature = "Signature"
    Other = "Other"


class CompositionRule(Enum):
    StrictTyping = "StrictTyping"
    AdapterMediated = "AdapterMediated"
    ForbiddenAcrossBoundary = "ForbiddenAcrossBoundary"


class AlgebraFailureMode(Enum):
    LawNotSatisfied = "LawNotSatisfied"
    SignatureMismatch = "SignatureMismatch"
    NonComposablePair = "NonComposablePair"
    MissingIdentity = "MissingIdentity"
    BoundaryViolation = "BoundaryViolation"
    PhiLawViolation = "PhiLawViolation"


class TransformParameterConstraint(Enum):
    CanonicalIdentityExclusion = "CanonicalIdentityExclusion"


class ReducerParameterConstraint(Enum):
    ExcludesTerminalCollapse = "ExcludesTerminalCollapse"


class LambdaParameterConstraint(Enum):
    PreservesFiberDimension = "PreservesFiberDimension"


class ContractDetails(Enum):
    None_ = "None"
    Adapter = "Adapter"
    Algebra = "Algebra"
    Transform = "Transform"
    Reducer = "Reducer"
    Lambda = "Lambda"


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class AdapterDetails:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class Admissibility:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class AlgebraLawDescriptor:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class BoundaryLaw:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class Carrier:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class ContractInstance:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class DomainConstraint:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class ImplementationRef:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class LambdaDetails:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class LossProfile:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class MorphismType:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class ReducerDetails:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class SemanticBasis:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class Signature:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class TransformDetails:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class TypeRef:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class WitnessRef:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class RustKeyword_with:
    fields: Mapping[str, Any] = field(default_factory=dict)


class GeneratedContractMetadata:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class RustKeyword_is:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "SubjectKind",
        "detail": {
            "variants": [
                "BaseType",
                "Lambda",
                "Reducer",
                "Transform",
                "Adapter",
                "AlgebraLaw",
                "Engine",
                "MetaRule",
                "AnalysisUnit",
                "Pipeline",
                "PolicyArtifact",
                "ActionExecutor",
                "TraceArtifact",
                "ValidationUnit",
                "Validation",
                "Runtime",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "Boundary",
        "detail": {
            "variants": [
                "UbiquitousSheaf",
                "Domain",
                "DomainCodomain",
                "SourceTarget",
                "Carrier",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "Guarantee",
        "detail": {
            "variants": [
                "Deterministic",
                "Pure",
                "ReadOnly",
                "SameDomain",
                "PhiNonIncreasing",
                "Idempotent",
                "BoundedComputation",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "Prohibition",
        "detail": {
            "variants": [
                "NoSearch",
                "NoMutation",
                "NoHiddenState",
                "NoRuntimeExecution",
                "NoExternalEffects",
                "NoHeuristics",
                "NoTraversal",
                "NoOptimization",
                "NoOperatorSimulation",
                "NoImplicitCoercion",
                "NoPolicyInference",
            ]
        },
    },
    {"kind": "enum", "name": "Totality", "detail": {"variants": ["Total", "Partial"]}},
    {
        "kind": "enum",
        "name": "ConversionSemantics",
        "detail": {"variants": ["Preserving", "Lossy", "Partial"]},
    },
    {
        "kind": "enum",
        "name": "PhiBehavior",
        "detail": {"variants": ["Preserving", "DeclaredChange", "Undefined"]},
    },
    {
        "kind": "enum",
        "name": "EqualityNotion",
        "detail": {"variants": ["Structural", "Semantic"]},
    },
    {
        "kind": "enum",
        "name": "AssociativityMode",
        "detail": {"variants": ["Strict", "OrderedOnly", "NotApplicable"]},
    },
    {
        "kind": "enum",
        "name": "ClosureMode",
        "detail": {"variants": ["Typed", "Partial", "ForbiddenAcrossBoundary"]},
    },
    {
        "kind": "enum",
        "name": "NormalizationStatus",
        "detail": {"variants": ["None", "Exists"]},
    },
    {
        "kind": "enum",
        "name": "PhiCompatibility",
        "detail": {
            "variants": [
                "NonIncreasing",
                "StrictlyReducing",
                "PreservedAcrossAdapter",
                "MonotoneBound",
                "Constrained",
                "Unconstrained",
                "NotApplicable",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "ObjectKind",
        "detail": {"variants": ["BasisOperator", "Adapter", "StateSignature", "Other"]},
    },
    {
        "kind": "enum",
        "name": "MorphismKind",
        "detail": {
            "variants": ["TypedMorphism", "Operator", "Adapter", "Signature", "Other"]
        },
    },
    {
        "kind": "enum",
        "name": "CompositionRule",
        "detail": {
            "variants": ["StrictTyping", "AdapterMediated", "ForbiddenAcrossBoundary"]
        },
    },
    {
        "kind": "enum",
        "name": "AlgebraFailureMode",
        "detail": {
            "variants": [
                "LawNotSatisfied",
                "SignatureMismatch",
                "NonComposablePair",
                "MissingIdentity",
                "BoundaryViolation",
                "PhiLawViolation",
            ]
        },
    },
    {
        "kind": "enum",
        "name": "TransformParameterConstraint",
        "detail": {"variants": ["CanonicalIdentityExclusion"]},
    },
    {
        "kind": "enum",
        "name": "ReducerParameterConstraint",
        "detail": {"variants": ["ExcludesTerminalCollapse"]},
    },
    {
        "kind": "enum",
        "name": "LambdaParameterConstraint",
        "detail": {"variants": ["PreservesFiberDimension"]},
    },
    {
        "kind": "enum",
        "name": "ContractDetails",
        "detail": {
            "variants": ["None", "Adapter", "Algebra", "Transform", "Reducer", "Lambda"]
        },
    },
    {"kind": "struct", "name": "AdapterDetails", "detail": {}},
    {"kind": "struct", "name": "Admissibility", "detail": {}},
    {"kind": "struct", "name": "AlgebraLawDescriptor", "detail": {}},
    {"kind": "struct", "name": "BoundaryLaw", "detail": {}},
    {"kind": "struct", "name": "Carrier", "detail": {}},
    {"kind": "struct", "name": "ContractInstance", "detail": {}},
    {"kind": "struct", "name": "DomainConstraint", "detail": {}},
    {"kind": "struct", "name": "ImplementationRef", "detail": {}},
    {"kind": "struct", "name": "LambdaDetails", "detail": {}},
    {"kind": "struct", "name": "LossProfile", "detail": {}},
    {"kind": "struct", "name": "MorphismType", "detail": {}},
    {"kind": "struct", "name": "ReducerDetails", "detail": {}},
    {"kind": "struct", "name": "SemanticBasis", "detail": {}},
    {"kind": "struct", "name": "Signature", "detail": {}},
    {"kind": "struct", "name": "TransformDetails", "detail": {}},
    {"kind": "struct", "name": "TypeRef", "detail": {}},
    {"kind": "struct", "name": "WitnessRef", "detail": {}},
    {"kind": "struct", "name": "with", "detail": {}},
    {"kind": "trait", "name": "GeneratedContractMetadata", "detail": {}},
    {"kind": "trait", "name": "is", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }






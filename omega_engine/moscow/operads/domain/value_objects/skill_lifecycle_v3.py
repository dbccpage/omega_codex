from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from ..errors import DomainInvariantError
from .admission_facet import AdmissionFacet
from .content_digest import ContentDigest
from .declaration_facet import DeclarationFacet
from .executor_binding_facet import ExecutorBindingFacet
from .schema_binding_facet import SchemaBindingFacet
from .terms_facet import TermsFacet
from .validation_facet import ValidationFacet


@dataclass(frozen=True, slots=True)
class SkillLifecycleV3:
    """Skill lifecycle state value object representing orthogonal lifecycle facets."""

    declaration: DeclarationFacet
    schema_binding: SchemaBindingFacet
    executor_binding: ExecutorBindingFacet
    validation: ValidationFacet
    admission: AdmissionFacet | TermsFacet
    schema_digest: Optional[ContentDigest] = None
    executor_digest: Optional[ContentDigest] = None

    def __post_init__(self) -> None:
        if not isinstance(self.declaration, DeclarationFacet):
            raise TypeError(
                f"declaration must be a DeclarationFacet, got {type(self.declaration).__name__}"
            )
        if not isinstance(self.schema_binding, SchemaBindingFacet):
            raise TypeError(
                f"schema_binding must be a SchemaBindingFacet, got {type(self.schema_binding).__name__}"
            )
        if not isinstance(self.executor_binding, ExecutorBindingFacet):
            raise TypeError(
                f"executor_binding must be a ExecutorBindingFacet, got {type(self.executor_binding).__name__}"
            )
        if not isinstance(self.validation, ValidationFacet):
            raise TypeError(
                f"validation must be a ValidationFacet, got {type(self.validation).__name__}"
            )
        if isinstance(self.admission, TermsFacet):
            object.__setattr__(self, "admission", AdmissionFacet(self.admission.to_legacy_name()))
        elif not isinstance(self.admission, AdmissionFacet):
            raise TypeError(
                f"admission must be an AdmissionFacet or TermsFacet, got {type(self.admission).__name__}"
            )
        if self.schema_digest is not None and not isinstance(self.schema_digest, ContentDigest):
            raise TypeError(
                f"schema_digest must be ContentDigest or None, got {type(self.schema_digest).__name__}"
            )
        if self.executor_digest is not None and not isinstance(self.executor_digest, ContentDigest):
            raise TypeError(
                f"executor_digest must be ContentDigest or None, got {type(self.executor_digest).__name__}"
            )

        # Explicitly declare and enforce valid facet combinations
        if self.validation == ValidationFacet.FAILED and self.admission == AdmissionFacet.ADMITTED:
            raise DomainInvariantError(
                code="INVALID_LIFECYCLE_COMBINATION",
                message="A failed validation cannot be in Held/Admitted status",
                locus="SkillLifecycleV3.__post_init__",
            )
        if self.declaration == DeclarationFacet.ABSTRACT and self.admission == AdmissionFacet.ADMITTED:
            raise DomainInvariantError(
                code="INVALID_LIFECYCLE_COMBINATION",
                message="An abstract declaration cannot be in Held/Admitted status",
                locus="SkillLifecycleV3.__post_init__",
            )

    @classmethod
    def with_terms(
        cls,
        declaration: DeclarationFacet,
        schema_binding: SchemaBindingFacet,
        executor_binding: ExecutorBindingFacet,
        validation: ValidationFacet,
        terms: TermsFacet,
        schema_digest: Optional[ContentDigest] = None,
        executor_digest: Optional[ContentDigest] = None,
    ) -> SkillLifecycleV3:
        if not isinstance(terms, TermsFacet):
            raise TypeError(f"terms must be a TermsFacet, got {type(terms).__name__}")
        return cls(
            declaration=declaration,
            schema_binding=schema_binding,
            executor_binding=executor_binding,
            validation=validation,
            admission=terms,
            schema_digest=schema_digest,
            executor_digest=executor_digest,
        )

    @property
    def terms(self) -> TermsFacet:
        return TermsFacet.from_legacy_name(self.admission.value)

    @property
    def is_held(self) -> bool:
        return self.is_executable

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.declaration == other.declaration
            and self.schema_binding == other.schema_binding
            and self.executor_binding == other.executor_binding
            and self.validation == other.validation
            and self.admission == other.admission
            and self.schema_digest == other.schema_digest
            and self.executor_digest == other.executor_digest
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.declaration,
                self.schema_binding,
                self.executor_binding,
                self.validation,
                self.admission,
                self.schema_digest,
                self.executor_digest,
            )
        )

    @property
    def is_executable(self) -> bool:
        """Determines metadata execution eligibility."""
        return (
            self.declaration is DeclarationFacet.DECLARED
            and self.schema_binding is SchemaBindingFacet.BOUND
            and self.executor_binding is ExecutorBindingFacet.BOUND
            and self.validation is ValidationFacet.VALIDATED
            and self.admission is AdmissionFacet.ADMITTED
            and isinstance(self.schema_digest, ContentDigest)
            and isinstance(self.executor_digest, ContentDigest)
            and self.schema_digest != ContentDigest.sha256("0" * 64)
            and self.executor_digest != ContentDigest.sha256("0" * 64)
        )


SkillLifecycleState = SkillLifecycleV3

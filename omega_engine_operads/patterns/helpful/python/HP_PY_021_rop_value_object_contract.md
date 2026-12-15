---
pattern_id: HP_PY_021
name: rop_value_object_contract
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_021_bare_untyped_domain_exceptions
language: python
authority_effect: None
---

# Helpful Pattern: ROP Domain Value Object Contract (`HP_PY_021`)

## Description

Domain value objects provide both an explicit factory method returning typed ROP `Result[Self, DomainInvariantError]` and a static `validate(...) -> Result[None, DomainInvariantError]`. Domain error classes inherit from standard `ValueError` (`OeopDomainError(ValueError)`) and define structured metadata (`code`, `message`, `locus`, `details`), allowing seamless compatibility with standard exception catchers and typed railway compositions.

## Implementation Pattern

```python
from __future__ import annotations

from dataclasses import dataclass
from typing import Self
from omega_engine_operads.domain.errors.domain_invariant_error import DomainInvariantError
from omega_engine_operads.domain.operad.errors import Err, Ok, Result


@dataclass(frozen=True)
class MyValueObject:
    field: str

    @staticmethod
    def validate(field: str) -> Result[None, DomainInvariantError]:
        if not field:
            return Err(DomainInvariantError("FIELD_REQUIRED", "field cannot be empty"))
        return Ok(None)

    @classmethod
    def create(cls, field: str) -> Result[Self, DomainInvariantError]:
        validation = cls.validate(field)
        if isinstance(validation, Err):
            return validation
        return Ok(cls(field=field))

    def __post_init__(self) -> None:
        validation = self.validate(self.field)
        if isinstance(validation, Err):
            raise validation.error
```

## Benefits

- Unifies Railway-Oriented Programming (`Result[T, E]`) with standard dataclass validation.
- Preserves structured error attributes (`code`, `message`, `locus`, `details`) on exceptions.
- Backward compatibility: inherits from `ValueError`, allowing standard try/except blocks to catch domain errors.

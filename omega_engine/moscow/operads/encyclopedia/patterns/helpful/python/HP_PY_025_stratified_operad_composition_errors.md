---
pattern_id: HP_PY_025
name: stratified_operad_composition_errors
category: helpful_pattern
operad_type: Morphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: AP_PY_025_conflated_operad_error_taxonomy
language: python
authority_effect: None
---

# Helpful Pattern: Stratified Operad Composition Errors (`HP_PY_025`)

## Description

Operadic composition pipelines stratify domain errors by algebraic stage:
1. Input parameter type & range validation produces `ArityMismatchError` with specific codes (`INDEX_TYPE_INVALID`, `INDEX_OUT_OF_BOUNDS`).
2. Single-step composition type compatibility produces `IllTypedCompositionError` with code `ILL_TYPED_COMPOSITION`.
3. Multi-step bracketing comparison produces `OperadAssociativityError` with code `OPERAD_ASSOCIATIVITY_ERROR` only when axiomatic associativity fails or bracketing compositions fail verification.

All error types inherit from common `OperadDomainError`, maintaining clean polymorphism in callers while providing granular error semantics.

## Implementation Pattern

```python
from __future__ import annotations

from .colour_signature import ColourSignature
from .errors import (
    ArityMismatchError,
    Err,
    IllTypedCompositionError,
    Ok,
    OperadAssociativityError,
    OperadDomainError,
    Result,
)


def compose_colour_signatures(
    f: ColourSignature,
    g: ColourSignature,
    index: int,
) -> Result[ColourSignature, OperadDomainError]:
    """Compose colour signatures at slot index."""
    if type(index) is not int:
        return Err(ArityMismatchError(code="INDEX_TYPE_INVALID", message=f"index must be an exact int, got {type(index).__name__}"))
    if not 0 <= index < f.arity:
        return Err(ArityMismatchError(code="INDEX_OUT_OF_BOUNDS", message=f"index {index} out of bounds for arity {f.arity}"))
    if g.target != f.source[index]:
        return Err(
            IllTypedCompositionError(
                code="ILL_TYPED_COMPOSITION",
                message=f"composition ill-typed at {index}: expected {f.source[index]}, got {g.target}",
            )
        )
    return Ok(
        ColourSignature(
            source=f.source[:index] + g.source + f.source[index + 1 :],
            target=f.target,
        )
    )


def verify_sequential_associativity(
    f, g, h, i: int, j: int
) -> Result[TreeCompositionWitness, OperadAssociativityError]:
    left = _left_bracketing(f.signature, g.signature, h.signature, i, j)
    if left.is_err:
        return Err(OperadAssociativityError(f"left bracketing refused: {left.error.message}"))
    right = _right_bracketing(f.signature, g.signature, h.signature, i, j)
    if right.is_err:
        return Err(OperadAssociativityError(f"right bracketing refused: {right.error.message}"))
    if left.unwrap() != right.unwrap():
        return Err(OperadAssociativityError("bracketings disagree"))
    ...
```

## Benefits

- Prevents false-positive axiomatic failure reporting in diagnostic telemetry.
- Allows callers to distinguish between mismatched input types, boundary violations, and actual algebraic non-associativity.
- Conforms to Clean Architecture error taxonomy and Railway-Oriented Programming (ROP) principles.

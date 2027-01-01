---
pattern_id: AP_PY_021
name: bare_untyped_domain_exceptions
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_021_rop_value_object_contract
language: python
authority_effect: None
---

# Anti-Pattern: Bare Untyped Domain Exceptions (`AP_PY_021`)

## Description

Raising unstructured generic exceptions (`Exception`, `RuntimeError`, or untyped `ValueError`) during domain model instantiation or validation strips structured error codes, prevents Railway-Oriented Programming (ROP) pipeline composition, and forces callers to rely on string-matching exception messages.

## Detection Signature

- AST Pattern: Raising bare `ValueError("...")` without error code, locus, or details in domain value object constructors.
- Lack of `create(...) -> Result[Self, E]` factory methods on domain value objects.

## Hazard & Failure Mode

- Bypasses ROP contract pipelines (`Result[T, E]`), breaking typed railway composition across service layers.
- Causes API adapters to return unmapped 500 errors instead of structured refusals.
- Violates domain error taxonomy standards where exceptions must provide typed properties (`code`, `message`, `locus`, `details`).

## Dual Healthy Pattern

See [HP_PY_021_rop_value_object_contract](../../helpful/python/HP_PY_021_rop_value_object_contract.md).

---
pattern_id: AP_PY_025
name: conflated_operad_error_taxonomy
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Code"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_PY_025_stratified_operad_composition_errors
language: python
authority_effect: None
---

# Anti-Pattern: Conflated Operad Error Taxonomy (`AP_PY_025`)

## Description

Returning or raising higher-order axiomatic failure errors (`OperadAssociativityError`) during basic partial operadic composition ($f \circ_i g$) when the actual failure is a localized index out-of-bounds or an input-output colour type mismatch conflates algebraic composition typing with axiomatic associativity verification.

## Detection Signature

- AST Pattern: Raising or returning `OperadAssociativityError` inside `compose_colour_signatures` or single-step composition splices for `g.target != f.source[index]` or `index >= f.arity`.
- Using associativity error codes (`OPERAD_ASSOCIATIVITY_ERROR`) when no bracketing comparison has been performed.

## Hazard & Failure Mode

- Obscures the true failure cause in algebraic solvers, proof assistant traces, and diagnostic telemetry.
- Falsely reports that associativity failed ($f \circ_i (g \circ_j h) \neq (f \circ_i g) \circ_{i+j} h$) when the operations simply had incompatible input/output colours.
- Violates domain error taxonomy principles where errors must pinpoint exact failure loci and semantics.

## Dual Healthy Pattern

See [HP_PY_025_stratified_operad_composition_errors](../../helpful/python/HP_PY_025_stratified_operad_composition_errors.md).

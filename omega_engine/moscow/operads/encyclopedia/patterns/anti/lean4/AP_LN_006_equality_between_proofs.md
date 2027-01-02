---
pattern_id: AP_LN_006
name: equality_between_proofs
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Proof"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_LN_006_laws_on_data
language: lean4
authority_effect: None
---

# Anti-Pattern: Equality Between Proofs (`AP_LN_006`)

## Description

A theorem equates two terms whose type is a proposition. Proof irrelevance makes any two proofs equal, so the theorem holds for every definition of the operation and cannot support a law about it.

## Detection Signature

`lean --run omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/StatementCensus.lean MODULE...` reads elaborated types and flags a conclusion `a = b` whose type is a `Prop`.

## Hazard & Failure Mode

Associativity and identity laws for protected paths were claimed from three such theorems (ANM-074). The paths were propositions, so their steps had already been forgotten.

## Limits

A library may state such a lemma for rewriting. That is no defect while no text calls it a law.

## Regression Case

`test_lean_statement_shapes.py::test_census_flags_each_shape`; the benign twin is the same law on a type that keeps the steps.

## Dual Healthy Pattern

See [HP_LN_006_laws_on_data](../../helpful/lean4/HP_LN_006_laws_on_data.md).

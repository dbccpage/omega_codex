---
pattern_id: AP_LN_007
name: iff_named_implication
category: anti_pattern
operad_type: AntiMorphism
operad_source_colours: ["Proof"]
operad_target_colour: "Witness"
operad_arity: 1
operad_residual: "contractive"
dual_pattern: HP_LN_007_both_directions_cited
language: lean4
authority_effect: None
---

# Anti-Pattern: Implication Named As An Equivalence (`AP_LN_007`)

## Description

A theorem name ends in `_iff` while its conclusion holds no `↔` and no `=`. Readers and ledgers then cite one direction as an exact criterion.

## Detection Signature

`lean --run omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/StatementCensus.lean MODULE...` flags the name when the elaborated conclusion contains neither.

## Hazard & Failure Mode

`closed_pair_iff` was cited for "closed pairs are the fixed points" and proves one direction (ANM-001).

## Limits

An implication whose conclusion contains some other equation is not flagged. The check is about names, so it says nothing about strength.

## Regression Case

`test_lean_statement_shapes.py::test_census_flags_each_shape`; the benign twin has the `↔`.

## Dual Healthy Pattern

See [HP_LN_007_both_directions_cited](../../helpful/lean4/HP_LN_007_both_directions_cited.md).

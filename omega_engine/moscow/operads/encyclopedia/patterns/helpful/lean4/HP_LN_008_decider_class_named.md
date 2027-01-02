---
pattern_id: HP_LN_008
name: decider_class_named
category: healthy_pattern
operad_type: ColoredOp
operad_source_colours: ["Proof"]
operad_target_colour: "Proof"
operad_arity: 1
operad_residual: "zero"
dual_pattern: AP_LN_008_undecidability_over_all_functions
language: lean4
authority_effect: None
---

# Healthy Pattern: Decider Class Named (`HP_LN_008`)

## Description

An undecidability statement names the class of functions that is meant, such as the computable ones, and the reduction shows that the class is closed under the encoding.

## Remediation & Implementation

See `AuditRepairs.reach_not_in_class_of_halting`. With Mathlib, use `ComputablePred`. Test each hypothesis for a model before citing the conclusion.

## Dual Anti-Pattern

See [AP_LN_008_undecidability_over_all_functions](../../anti/lean4/AP_LN_008_undecidability_over_all_functions.md).

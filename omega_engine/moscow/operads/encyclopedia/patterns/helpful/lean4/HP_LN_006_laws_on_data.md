---
pattern_id: HP_LN_006
name: laws_on_data
category: healthy_pattern
operad_type: ColoredOp
operad_source_colours: ["Proof"]
operad_target_colour: "Proof"
operad_arity: 1
operad_residual: "zero"
dual_pattern: AP_LN_006_equality_between_proofs
language: lean4
authority_effect: None
---

# Healthy Pattern: Laws On Data (`HP_LN_006`)

## Description

State composition laws on a type that keeps what is composed, and show that the type has two different elements with the same ends.

## Remediation & Implementation

`AuditRepairs.Trace` keeps its steps. `comp_assoc`, `id_comp` and `comp_id` are proved on it, `not_subsingleton` shows they say something, and `nonempty_iff` ties it to the old proposition.

## Dual Anti-Pattern

See [AP_LN_006_equality_between_proofs](../../anti/lean4/AP_LN_006_equality_between_proofs.md).

---
pattern_id: HP_LN_007
name: both_directions_cited
category: healthy_pattern
operad_type: ColoredOp
operad_source_colours: ["Proof"]
operad_target_colour: "Proof"
operad_arity: 1
operad_residual: "zero"
dual_pattern: AP_LN_007_iff_named_implication
language: lean4
authority_effect: None
---

# Healthy Pattern: Both Directions Cited (`HP_LN_007`)

## Description

A sentence with "exactly when" cites a declaration whose elaborated type is an equivalence, or two declarations, one for each direction.

## Remediation & Implementation

Prove the converse, or weaken the sentence. If the name is already in use, keep it and cite the new theorem beside it, as `AuditRepairs.closed_pair_iff_maximal_rectangle` does.

## Dual Anti-Pattern

See [AP_LN_007_iff_named_implication](../../anti/lean4/AP_LN_007_iff_named_implication.md).

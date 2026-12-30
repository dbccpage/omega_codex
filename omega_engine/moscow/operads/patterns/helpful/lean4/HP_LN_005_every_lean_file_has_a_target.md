---
pattern_id: HP_LN_005
name: every_lean_file_has_a_target
category: healthy_pattern
operad_type: ColoredOp
operad_source_colours: ["Proof"]
operad_target_colour: "Proof"
operad_arity: 1
operad_residual: "zero"
dual_pattern: AP_LN_005_lean_file_outside_build_targets
language: lean4
authority_effect: None
---

# Healthy Pattern: Every Lean File Has A Target (`HP_LN_005`)

## Description

Each Lean file is built by a Lake target. A file that cannot be built is named in the package README with the reason, and no claim rests on it.

## Remediation & Implementation

Add the module to `roots`. When a file needs Mathlib and its package does not, add a child package with `srcDir = ".."` in place of moving the file. `atlas/000-ANOMALON/lean4/mathlib` is an example.

## Dual Anti-Pattern

See [AP_LN_005_lean_file_outside_build_targets](../../anti/lean4/AP_LN_005_lean_file_outside_build_targets.md).

---
name: techne-code-lean4-anti-patterns
description: "Audit Lean 4 sources for sorry claims, unconstrained Lake rebuilds, unbuilt files, and statements weaker than their names."
operad_source_colours: ["Code"]
operad_target_colour: "Audit"
operad_arity: 1
operad_residual: neutral
families: [techne, quality, lean4]
---

# Techne Code Lean 4 Anti-Patterns

**Status:** canonical-candidate
**AuthorityEffect:** None

Specialist skill for the Lean 4 catalog at `omega_engine_operads/patterns/anti/lean4/`. OEAUTOP calls this package on every run.

## Canonical Anti-Patterns

| ID | Anti-Pattern | Hazard | Dual Healthy Pattern |
|---|---|---|---|
| `AP_LN_001` | Unmechanized `sorry` in Lean source | A proof claim that the kernel did not check | [`HP_LN_001`](../../patterns/helpful/lean4/HP_LN_001_zero_sorry_axiom_allowlist.md) |
| `AP_LN_002` | `lake build` or `lake update` without `lake exe cache get` in the same shell script | Uncached Mathlib rebuild | [`HP_LN_002`](../../patterns/helpful/lean4/HP_LN_002_scoped_target_cache_build.md) |
| `AP_LN_003` | `theorem` naming `thermodynamic_limit` without a finite envelope on that line | Unhedged infinite-limit claim | [`HP_LN_003`](../../patterns/helpful/lean4/HP_LN_003_finite_difference_envelope.md) |
| `AP_LN_005` | Lean file that no Lake target builds | A green build says nothing about a cited file | [`HP_LN_005`](../../patterns/helpful/lean4/HP_LN_005_every_lean_file_has_a_target.md) |
| `AP_LN_006` | Conclusion equates two proofs of a proposition | A law that holds for every definition | [`HP_LN_006`](../../patterns/helpful/lean4/HP_LN_006_laws_on_data.md) |
| `AP_LN_007` | Name ends in `_iff`, conclusion has no `↔` or `=` | One direction cited as an exact criterion | [`HP_LN_007`](../../patterns/helpful/lean4/HP_LN_007_both_directions_cited.md) |
| `AP_LN_008` | Conclusion denies that any Boolean function decides a predicate | Hypotheses that cannot all hold | [`HP_LN_008`](../../patterns/helpful/lean4/HP_LN_008_decider_class_named.md) |

`sorry` inside a `--` comment or a `/- -/` block is not `AP_LN_001`.

## Auditor

```bash
py -3.12 omega_engine_operads/skills/techne-code-lean4-anti-patterns/scripts/lean4_anti_pattern_auditor.py --path . --check
py -3.12 omega_engine_operads/skills/techne-code-lean4-anti-patterns/scripts/lean4_anti_pattern_auditor.py --path . --report-out runs/lean4_anti_pattern_receipt.json
```

`--check` exits 1 when any finding is present. AuthorityEffect stays None.

Add `--package <folder>` for `AP_LN_005`. `AP_LN_006` to `AP_LN_008` read elaborated types, so build the
modules first, then run with the package's `LEAN_PATH`:

```bash
lake env lean --run <scripts>/StatementCensus.lean Module.One Module.Two
```

Exit 0 is no finding, 1 is a finding, 2 is a module that could not be loaded. A finding is a lead: read the
cited sentence against the elaborated type, then prove the missing part or correct the sentence. Clean output
does not show that a statement matches its paper.

## Integration

[`auto-oe-autop`](../auto-oe-autop/SKILL.md) calls this skill with the other `*anti-pattern*` packages. [`auto-code-anti-pattern-hunter`](../auto-code-anti-pattern-hunter/SKILL.md) names it as the Lean 4 specialist.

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

Specialist skill for the Lean 4 catalogs. `AP_LN_001` to `AP_LN_004` are in `omega_engine_operads/patterns/anti/lean4/`.
`AP_LN_005` and later are in `omega_engine/moscow/operads/encyclopedia/patterns/anti/lean4/`. The healthy patterns are in the
`helpful/lean4/` folder beside each. OEAUTOP calls this package on every run.

## Canonical Anti-Patterns

| ID | Anti-Pattern | Hazard | Dual Healthy Pattern |
|---|---|---|---|
| `AP_LN_001` | Unmechanized `sorry` in Lean source | A proof claim that the kernel did not check | `HP_LN_001` |
| `AP_LN_002` | `lake build` or `lake update` without `lake exe cache get` in the same shell script | Uncached Mathlib rebuild | `HP_LN_002` |
| `AP_LN_003` | `theorem` naming `thermodynamic_limit` without a finite envelope on that line | Unhedged infinite-limit claim | `HP_LN_003` |
| `AP_LN_005` | Lean file that no Lake target builds | A green build says nothing about a cited file | `HP_LN_005` |
| `AP_LN_006` | Conclusion equates two proofs of a proposition | A law that holds for every definition | `HP_LN_006` |
| `AP_LN_007` | Name ends in `_iff`, conclusion has no `↔` or `=` | One direction cited as an exact criterion | `HP_LN_007` |
| `AP_LN_008` | Conclusion denies that any Boolean function decides a predicate | Hypotheses that cannot all hold | `HP_LN_008` |

`sorry` inside a `--` comment or a `/- -/` block is not `AP_LN_001`.

## Auditor

```bash
py -3.12 omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/lean4_anti_pattern_auditor.py --path . --check
py -3.12 omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/lean4_anti_pattern_auditor.py --path . --report-out runs/lean4_anti_pattern_receipt.json
```

`--check` exits 1 when any finding is present. AuthorityEffect stays None.

Add `--package <folder>` for `AP_LN_005`. `AP_LN_006` to `AP_LN_008` read elaborated types, so build the
modules first, then run this in the package folder with the full path of the script:

```bash
lake env lean --run omega_engine/moscow/operads/skills/techne-code-lean4-anti-patterns/scripts/StatementCensus.lean Module.One Module.Two
```

Exit 0 is no finding, 1 is a finding, 2 is a module that could not be loaded. A finding is a lead: read the
cited sentence against the elaborated type, then prove the missing part or correct the sentence. Clean output
does not show that a statement matches its paper.

## Integration

`auto-oe-autop` calls this skill with the other `*anti-pattern*` packages. `auto-code-anti-pattern-hunter` names it as the Lean 4 specialist.

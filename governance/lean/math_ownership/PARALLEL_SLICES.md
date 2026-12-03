# Lean and Rust math consolidation, Slices 2–5

The common base for the three workers is `30f151150780ac0669f06fff0af41d65627da3ae`. It includes the five-library relocation, the PascalCase Math tree, the Fermat translator, the MUB math crate and its Lean–Rust comparison. New mathematical Lean sources belong in `fm/lean/Math`. The MUB program has its separately named home at `fm/lean/MUB`. Pure Rust providers belong in `code/rust/math`. [Base revision](https://github.com/dbccpage/omega_codex/commit/30f151150780ac0669f06fff0af41d65627da3ae) · [Lean ownership](README.md) · [Rust ownership](../../rust/math_ownership/README.md)

## Slice 2 closes the ownership review

All 3,702 Lean files in the original `lean4` inventory have a source-bound decision. At the common base, 3,599 have their original path and Git blob. Each of the other 103 has its original Git blob at its registered destination. The comparison found zero additional, missing or changed `lean4` sources. It verified every path against the saved catalog and Git. [Original review](https://github.com/dbccpage/omega_codex/pull/816) · [Original checkpoint](checkpoints/complete-ownership-summary.json) · [Current comparison](checkpoints/main-30f15115.json)

| Reviewed action | Original files | Already relocated at the common base | At original path |
| --- | ---: | ---: | ---: |
| Relocate an entire mathematical source | 1,187 | 65 | 1,122 |
| Reuse an existing mathematical source | 64 | 38 | 26 |
| Extract specified mathematics from a mixed source | 214 | 0 | 214 |
| Retain shared, application or fixture ownership, or preserve history | 2,237 | 0 | 2,237 |

The original scan recorded 639 stock-parser diagnostics and 2,730 files without a matching elaboration run. Keep these states visible when selecting a translation. An ownership decision says where an implementation belongs. Each migration still needs its own import, caller and evidence checks.

To reproduce the comparison with the original audit output directory:

```sh
python -B governance/lean/math_ownership/compare_moves.py \
  --checkpoint ../omega-math-ownership-parallel-report \
  --target 30f151150780ac0669f06fff0af41d65627da3ae --summary
```

Omit `--summary` to inspect the moved files individually. The [audit commands](README.md#run) describe how to regenerate the catalog at its pinned source revision.

## Three work orders

| Slice and owner | Exclusive first assignment | Evidence required to integrate |
| --- | --- | --- |
| **3 · Lean placement and compiler compatibility** | Cloud 1 owns the six `ProjectionObstruction.CAQD` module pairs in the original and canonical trees. Trace the public imports, declaration and proof bytes, existing Rust verifier and five historical receipts. | Compile the canonical closure and compare the named theorems and their axiom reports on the active compiler and the proposed 4.36.0 compiler. Record all callers and a tested replacement route before retiring an old source. [Reviewed rows](reviews/projection-obstruction.tsv) |
| **4 · Checked Lean-to-Rust translation** | Cloud 2 owns the public `lean_math` CLI and its scanner, exporter and tests. Implement deterministic declaration indexing against a Git revision and exercise it on the canonical Fermat source. | Bind each row to its source blob, path, declaration, span, imports and compiler. Identify partial parses and unsupported definitions. Repeated runs must agree and a changed input must be detected. Existing Fermat generation must still agree with the Lean reference values. [Generator contract](../../../code/rust/checks/checks_g02/lean_math/README.md) |
| **5 · Consolidate existing Rust math** | Cloud 3 owns finding `SCIENCES-76c7732b-e952-523a-b3a0-c4884fc30bb2-1`, the Stinespring fixture’s rational dot product and its caller tests. Use the existing exact-field matrix provider. | Compare the provider and prior caller on exact signed rational inputs, cancellations and the Gram calculation. Preserve shape and refusal behavior. Compile the actual physics consumer and bind the successor finding to both source paths. [Stinespring caller](../../../code/rust/sciences/physics/quantum_physics/verification/campaigns/stinespring.rs) |

The root and standalone Math packages share the five CAQD implementations and their eleven-query audit fixture under `fm/lean/Math/ProjectionObstruction/CAQD`. All six former paths resolve directly to their original bytes. The five historical theorem receipts still use their original paths. The inventory at `f881fb5bc576` accounts for all 3,702 original Lean files. It finds 3,593 at their original paths and 109 registered moves with identical Git blobs. [CAQD verification and module map](../../../fm/lean/Math/ProjectionObstruction/CAQD/README.md#physical-ownership-and-toolchain-migration)

The workers can start together. Slice 4 uses a module already in its canonical home, and Slice 5 uses an existing Rust provider with a direct Cargo dependency. Neither needs a configuration change from Slice 3. Cloud 1 coordinates shared Lake and Cargo manifests, CI selectors, DAG bindings and the build schedule. Each worker returns its base and commit, changed paths or finding IDs, exact commands, observed results and unresolved dependencies.

## Next 24 hours

| Elapsed time | Coordinator and workers |
| --- | --- |
| 0–4 hours | Verify the common base, reserve disjoint paths and produce the three first units. Review each unit against its own base. |
| 4–16 hours | Integrate passing units. Continue Slice 3 by import closure, Slice 4 by supported definition group and Slice 5 by provider and reverse consumer. Reuse a check only when its relevant inputs match. |
| 16–24 hours | Verify the combined revision, rebuild affected gates once, and publish counts for relocated sources, extracted definitions, generated symbols, unresolved elaborations and remaining ownership findings. Carry unfinished rows forward with their blockers. |

The base has 189,505 tracked `.lean` paths under `fm/lean/Math`, including its `lakefile.lean`, and 4,781 tracked `.rs` paths under `code/rust`. These are inventory counts. The initial generator covers checked `Nat → Nat` definitions in its documented fragment. Proofs, noncomputable definitions and unsupported executable definitions need appropriate catalog statuses and evidence.

The root and FM package currently use Lean 4.33.0. The standalone Math package declares 4.34.1. The staged single-version target from the original plan is 4.36.0. A global cutover needs matching dependency pins, required caller builds and renewed checks on that toolchain. The standalone OpenAI theorem build remains deferred. The existing cross-language baselines cover 24 Fermat values and both exact moments for all 462 MUB histograms. [Fermat verification](https://github.com/dbccpage/omega_codex/pull/814) · [MUB verification](https://github.com/dbccpage/omega_codex/pull/817)

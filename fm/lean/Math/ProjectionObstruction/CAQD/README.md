# Certified adaptive quantum dynamics

The five CAQD math modules and their axiom-audit fixture compiled from this directory with Lean 4.33.0 and 4.36.0 on Linux. All 15 theorems in the five historical receipts produced the same axiom sets on both compilers. The checked source edition is `30f151150780ac0669f06fff0af41d65627da3ae`. Each file’s SHA-256, each earlier receipt’s SHA-256, the compiler commits and the individual theorem results are in the [compatibility receipt](../../../../../governance/lean/math_ownership/caqd/verification.json).

## Mathematical scope

The model gives an abstract operator space natural-number-valued norms and an integer-valued pairing. A discrete trajectory supplies a Hölder bound for that pairing and a contractivity bound for its propagators. On those terms, `duhamel_observable_bound` bounds the absolute cumulative pairing by the observable norm times the sum of residual trace norms. [Core](Core.lean) · [Duhamel](Duhamel.lean)

When each trace norm is bounded by its local residual budget, `certificate_honesty` transfers the trajectory bound to the edge-rate certificate. A certificate within tolerance then bounds the measured pairing. Keeping the same edge count and lowering every edge rate can only lower the certificate. For one step, agreement of the supplied rates at time zero gives the stated equality between the certificate and the observable norm times the sum of those initial rates. [Local decomposition](LocalDecomposition.lean) · [Tolerance and refinement](ErrorBound.lean) · [One-step rates](ShortTimeRate.lean)

The five axiom-free theorems are the two zero-norm projections, `single_step_rate`, `sumEdgeRates_eq` and `leading_linear_rate_matches_defect_sum`. Each of the other ten uses exactly `propext` and `Quot.sound`. The package’s existing audit prints results for eleven of the fifteen. [Audit fixture](AxiomAudit.lean)

## Replay from this directory’s sources

Run the replay from the repository root with the paths to your installed Lean executables. The Linux run used these paths. [Replay script](../../../../../governance/lean/math_ownership/caqd/replay.py)

```sh
python governance/lean/math_ownership/caqd/replay.py \
  --lean /workspace/.toolchains/lean-4.33.0/bin/lean \
  --lean /workspace/.toolchains/lean-4.36.0/bin/lean
```

The script checks the reviewed hashes of all six files. It verifies the path and SHA-256 of each of the five historical receipts against the reviewed source edition before using its theorem list. It also checks each direct and transitive import hash. It copies those exact bytes into an empty directory for each compiler. Lean reads the module headers, compiles the chain from `Core` through `AxiomAudit`, and reports the dependencies of all fifteen theorems from the fresh compiled modules. `Init` is the only external import in that chain. [Original ownership reviews](../../../../../governance/lean/math_ownership/reviews/projection-obstruction.tsv) · [Core ownership review](../../../../../governance/lean/math_ownership/reviews.tsv)

## Physical ownership and toolchain migration

At the checked edition, the six files here are byte-identical to their counterparts in `lean4/ProjectionObstruction/CAQD`. The math package exposes this directory through its `projection_obstruction` library. The repository’s default `ProjectionObstruction` target still routes the public module names through `lean4`, and its umbrella imports the audit fixture. [Math package](../../lakefile.lean) · [Root package](../../../../../lakefile.toml) · [Umbrella imports](../../../../../lean4/ProjectionObstruction.lean)

The Rust PO receipt reader checks the original file first. When that file is missing, it resolves an explicit Lean-source registration and checks the replacement against the original SHA-256. For a receipt naming `lean4/ProjectionObstruction/CAQD/Core.lean`, strict verification still looks up `ProjectionObstruction/CAQD/Core.olean` and compares its timestamp with the selected source. Receipts naming a former snake_case math path resolve through the registered canonical source and use the same public compiled module. For both source layouts, strict verification compares the compiled file’s timestamp with that of the selected source. [Rust receipt reader](../../../../../code/rust/po/receipts.rs) · [Relocation map](../../../../../dag/derivations/lean_receipt_relocations.json)

The five reviewed math modules are `Core`, `Duhamel`, `LocalDecomposition`, `ErrorBound` and `ShortTimeRate`. Before retiring their `lean4` copies, register each old path against its byte-identical file here, route those original module names through the root Lake target, and rebind the five live DAG artifacts for TFQ-0606, TFQ-0610, TFQ-0679, TFQ-0680 and TFQ-0681. Verify that the umbrella and audit import the same declarations and that the frozen receipts pass with the old source files absent and the public compiled modules present. The existing ownership review retains `lean4/ProjectionObstruction/CAQD/AxiomAudit.lean` as the root verification fixture. Its caller must continue to reach all eleven checks when the five math implementations move. [Ownership decisions](../../../../../governance/lean/math_ownership/reviews/projection-obstruction.tsv) · [Core decision](../../../../../governance/lean/math_ownership/reviews.tsv) · [DAG source bindings](../../../../../dag/taxonomy/lean_source_bindings.tsv)

An isolated root Lake trial at `a7b6f5933d93a77d310c03d0774361175982d5d1` omitted the five original math files. A separate `ProjectionObstructionCAQDMath` library with `srcDir = "fm/lean/Math"` registered exactly `Core`, `Duhamel`, `LocalDecomposition`, `ErrorBound` and `ShortTimeRate` under their public `ProjectionObstruction.CAQD` names. The original `ProjectionObstruction` library used `roots = []` and the following globs.

```toml
globs = [
  "ProjectionObstruction", "ProjectionObstruction.CAQD.AxiomAudit",
  "ProjectionObstruction.Curvature.+", "ProjectionObstruction.DualWitness.+",
  "ProjectionObstruction.Factorization.+", "ProjectionObstruction.GaugeRigidity.+",
  "ProjectionObstruction.HigherCell.+", "ProjectionObstruction.OperatorNorm.+",
  "ProjectionObstruction.Presheaf.+"
]
```

With Lean 4.33.0, `lake query +ProjectionObstruction.CAQD.Core:lean` and the five analogous queries returned all five math paths under `fm/lean/Math` and the audit under `lean4`. A fresh `lake build ProjectionObstruction` completed all 49 jobs. A control retaining the old broad `ProjectionObstruction` root selected the five missing paths even after their explicit entries were removed. This trial supplies the Lake routing for the coordinated migration described above. The live root configuration still selects the original files.

The root package pins Lean 4.33.0. The nested math package pins Lean 4.34.1 and has its own external dependencies and patches. Its full build remains unverified by this replay. This replay establishes 4.36.0 compatibility for the six core-only CAQD modules. A shared 4.36.0 pin still requires compatible dependency revisions and package-level checks for the remaining libraries, their consumers and their receipts. [Root pin](../../../../../lean-toolchain) · [Math package pin](../../lean-toolchain)

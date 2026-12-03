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

The root Lake package builds the five public math modules and their audit fixture from this directory through `ProjectionObstructionCAQDMath`. The root umbrella imports `ProjectionObstruction.CAQD.AxiomAudit`. The standalone Math package includes that same source in its `projection_obstruction` library. Compiling the fixture runs its eleven queries. [Root configuration](../../../../../lakefile.toml) · [Umbrella](../../../../../lean4/ProjectionObstruction.lean) · [Audit fixture](AxiomAudit.lean)

| Public module under `ProjectionObstruction.CAQD` | Live DAG binding |
| --- | --- |
| `Core` | [TFQ-0606](../../../../../dag/v2/nodes/8a/tfq-0606.json) |
| `Duhamel` | [TFQ-0610](../../../../../dag/v2/nodes/2f/tfq-0610.json) |
| `LocalDecomposition` | [TFQ-0680](../../../../../dag/v2/nodes/d3/tfq-0680.json) |
| `ErrorBound` | [TFQ-0679](../../../../../dag/v2/nodes/c2/tfq-0679.json) |
| `ShortTimeRate` | [TFQ-0681](../../../../../dag/v2/nodes/71/tfq-0681.json) |

Each historical proof receipt records its original `lean4` path and SHA-256. The Rust reader follows that path’s direct relocation, checks the source bytes and, in strict mode, checks the public compiled module and its timestamp. A receipt naming the Math source directly uses the same public module path. To replay all five receipts in strict mode from the repository root, run the following commands. [Relocations](../../../../../dag/derivations/lean_receipt_relocations.json) · [Receipt reader](../../../../../code/rust/po/receipts.rs)

```sh
lake build ProjectionObstruction
OMEGA_REQUIRE_LEAN_ARTIFACTS=1 cargo test --offline --locked --manifest-path code/rust/Cargo.toml \
  -p omega_codex_kernels --test port_po canonical_caqd_sources_verify_the_historical_receipts
```

The placement replay at `d43b81f91093` compiled all six modules on the root package’s Lean 4.33.0 and on the standalone Math package’s Lean 4.34.1 with `autoImplicit=false`. Both reported the same 15 axiom sets. The standalone package’s external dependencies and patches require a separate full build. This replay establishes 4.36.0 compatibility for the six core-only CAQD modules. A shared 4.36.0 pin still requires compatible dependency revisions and package-level checks for the remaining libraries, their consumers and their receipts. [Root pin](../../../../../lean-toolchain) · [Math package pin](../../lean-toolchain)

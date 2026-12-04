# Quantum physics

This is the Lean home for the theory of finite quantum mechanics (TFQM) and for Gleason results about physical measurements. The corresponding Rust crates live under [quantum physics](../../../../../code/rust/sciences/physics/quantum_physics/).

The [TFQM Atlas](../../../../../atlas/reconstruction_tfqm.tsv) links the programme to its claims. The [Lean source register](../../../SourceTaxonomy.tsv) records where existing modules live and which source editions they represent.

Use `import GleasonRationalPlane` for the binary frame function on the rational plane. Its values sum to one on every orthogonal pair of nonzero vectors, and no rational quadratic form represents it. The Rust tests check each of the 168 nonzero integer vectors in `[-6, 6]²` against its perpendicular. At (1, 2) the binary function gives 1 and the forced quadratic form gives 3/5. [Lean proof](GleasonRationalPlane.lean) · [Rust tests](../../../../../code/rust/tests/finite_frame_and_quotient.rs)

In dimension three, `GleasonReal.gleason_real` and `GleasonComplex.gleason_complex` assume a frame function continuous away from zero. Each gives an orthonormal basis in which the function is a normalized diagonal quadratic form on nonzero vectors. The proofs live in `Math/QuantumInfo`. Use `import GleasonRealSphere` or `import GleasonComplexSphere` in the Lean 4.35.0 TFQM Born readout package. [Real theorem](../../../Math/QuantumInfo/GleasonRealSphere.lean) · [Complex theorem](../../../Math/QuantumInfo/GleasonComplexSphere.lean) · [Lake package](../../../../../lean4/TfqmBornReadout/lakefile.toml)

The Gaussian-rational bridge and Born density-matrix completion require uniform ray continuity. TFQ-1057 leaves open whether pointwise continuity supplies that term. The FM bridge reuses `GaussianTomography.hermCross`; the imported compiler receipt identifies the earlier coordinate-formula edition by its own digest. [FM bridge](../../../GleasonGaussianBridge.lean) · [Imported bridge](../../../../../lean4/GleasonGaussianBridge.lean) · [Born completion](../../../GleasonBornCompletion.lean) · [Quadratic frame calculation](../../../Math/QuantumInfo/Measurements/GleasonTheorem.lean)

The continuum shadow and development have Rust checks for finite examples, including nine-ray tomography and perturbation bounds. The separate Rust Lean audit checks the source pins and recorded compiler output. [Shadow](../../../GleasonContinuumShadow.lean) · [Development](../../../GleasonContinuumDevelopment.lean) · [Rust checks](../../../../../code/rust/sciences/physics/quantum_physics/verification/gleason_checks/) · [Compiler replay](../../../../../dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/replay.json)

From the repository root, replay the Rust audit against the archived Lean 4.35.0 output and the current locations of its 19 Lean sources. The audit checks 1,078 declaration reports and the original toolchain, Lake configuration and dependency manifest.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_gleason_checks -- \
  lean-audit verify --root . --lean-output \
  dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/lean_output.stdout.txt
```

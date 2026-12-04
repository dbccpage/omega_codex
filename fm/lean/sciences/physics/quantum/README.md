# Quantum physics

This is the Lean home for the theory of finite quantum mechanics (TFQM) and for Gleason results about physical measurements. The corresponding Rust crates live under [quantum physics](../../../../../code/rust/sciences/physics/quantum_physics/).

The [TFQM Atlas](../../../../../atlas/reconstruction_tfqm.tsv) links the programme to its claims. The [Lean source register](../../../SourceTaxonomy.tsv) records where existing modules live and which source editions they represent.

Use `import GleasonRationalPlane` for the binary frame function on the rational plane. Its values sum to one on every orthogonal pair of nonzero vectors, and no rational quadratic form represents it. The Rust tests check each of the 168 nonzero integer vectors in `[-6, 6]²` against its perpendicular. At (1, 2) the binary function gives 1 and the forced quadratic form gives 3/5. [Lean proof](GleasonRationalPlane.lean) · [Rust tests](../../../../../code/rust/tests/finite_frame_and_quotient.rs)

The [Gaussian-rational Gleason bridge](../../../GleasonGaussianBridge.lean) and [Born density-matrix completion](../../../GleasonBornCompletion.lean) carry the uniform ray-continuity term. The [quadratic frame calculation](../../../Math/QuantumInfo/Measurements/GleasonTheorem.lean) is the reusable mathematical result. Link or import its canonical source when building a physics application here.

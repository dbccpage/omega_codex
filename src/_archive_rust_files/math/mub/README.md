# MUB mathematics and verification in Rust

**AuthorityEffect:** None. Index of the consolidated `omega_mub` Rust crate and replay commands under `code/rust/math/mub/` ([ARCHITECTURE.md](../../ARCHITECTURE.md), [rust_file_inventory.md](../../rust_file_inventory.md), [DESIGN.md](DESIGN.md)).

The unified `omega_mub` crate under `code/rust/math/mub` owns the standalone exact kernels (`omega_mub` library, `n6_cover` module, and `omega_comparison` module) as well as the `omega_workspace` exact cyclotomic (`Cyc24`) verification suites and `mub_invariant_systems` command. All Rust sources live directly under [`src/`](src) and match `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust/` byte-for-byte. [Library root](src/lib.rs) · [CLI](src/mub_invariant_systems.rs) · [Earlier replay protocol](INVARIANT_SYSTEMS.md)

| Module | Input and result |
| --- | --- |
| [Agreement margin](src/agreement.rs) | Takes a rational lower bound for agreement, a reported tolerance and an additive per-entry error. It returns the signed gap between that lower bound and the ceiling allowed by all 18 readings. A positive gap excludes the proposed tolerance. |
| [Quaternionic quartet](src/quaternionic_quartet.rs) | Reconstructs Erlwein’s four bases over the exact twelfth cyclotomic field. It checks every entry of the four within-basis Gram matrices and all six cross-basis norm matrices. |
| [Two circulants](src/two_circulant.rs) | Builds the six-symbol Laurent exponent of each column of the signed two-circulant matrix and its transpose. For both balanced charges and every choice of three positive rows it checks each coefficient is zero. |
| [Sixth-root cube fibers](src/cube_fibers.rs) | Checks both power sums and both cube-fiber sums exactly in the twelfth cyclotomic field for every multiset of six sixth roots. |
| [Center locus](src/center_locus.rs) | Specializes Erlwein's center witness at primes 1009 and 1033. It checks a 132-by-1,048 jet of rank 132, kernel dimension 916, 36 rays, cubic rank 36 and quartic rank 90. Dropping a clock class, dropping a ray, or altering one coordinate is rejected. |
| [Frame potential](src/frame_potential.rs) | Evaluates the identity basis, the Fourier basis, its quadratic chirp, and Tao's matrix. The order-2 potential is 45, the ideal value is 36, and the defect is 9. The total lies above the Welch bound 192/7. A repeated Fourier basis, an altered identity entry, and a nonexistence reading are rejected. |
| [Isolated wall](src/isolated_wall.rs) and [published row margins](src/published_ratios.rs) | For the named complex triple, reconstructs the pure witness and mixed-state control, checks the polynomial identity and PSD certificate, then compares all 370 row margins exactly. The large matrix comes from Erlwein’s v1.3 deposit. |
| [Isolated equality locus](src/isolated_locus.rs) | Verifies the 72-ray orbit and Macaulay ranks 1,104, 734 and 1,470 using the certified wall matrix at primes 241 and 1201. |
| [Center Gram](src/t1_center_gram.rs) | Checks the exact value and first derivatives on 36 projective rays, jet rank 132, six positive Gram blocks and the correction inside the 916-dimensional jet kernel. |
| [Family extrema](src/family_bounds.rs) | Replays the boundary, maximum and minimum archives, including the hydrated LFS object, the chart partition, strict exterior bounds and endpoint joins. |
| [Quaternionic obstruction certificates](src/quaternionic_obstructions.rs) | Replays the fixed pair, 384 isolated boxes, 816 candidate edges, circle graph and phase checks. On the four equal-sign components of `v = iu` it checks five contiguous closed Cayley intervals spanning `[-1/200000, 1/200000]`. |
| [Dimension-six cover](src/n6_cover.rs) | Zero-float 256-bit outward-rounded interval and exact cover-tree engine (`mub_n6_cover` CLI). |
| [Comparison lane](src/omega_comparison.rs) | Standalone Apache-2.0 exact MUB(6) projector-polytope wall verifier, `mub_cover`, `verify_global_certificate`, and `d10_extension` receipts. |

Run these commands from the repository root with the Rust workspace cache available:

```sh
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- agreement-margin 6671528671451/39062500000000 1/40 1/1000
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- two-circulant
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- quaternionic-quartet
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- cube-fibers
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- center-locus
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --bin mub_invariant_systems -- frame-potential
cargo test --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --lib
```

The [paper](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper.md) explains the mathematics. The [job-by-job implementation plan](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper_change_log.md) tracks which December calculations still use the author's verifier. For the optional Lean library run `lake build MUB` from the repository root. [Formal source and migration index](../../../../fm/lean/Math/MUB/README.md)

## Replaying the deposited certificates

The Rust modules adapt Noah Erlwein’s verification software and proof data. The December package identifies his software under Apache-2.0 and his explanatory text under CC BY 4.0. The fixed-pair and v1.3 inputs carry their published notices. [December attribution and licenses](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/kits/one-equator-three-axes/LICENSE.md) · [v1.3 deposit](https://doi.org/10.5281/zenodo.24637309)

```sh
git lfs pull --include='**/kits/family-minimum.zip'
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub -- --test-threads=1
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --test published_deposit -- --ignored
lake build MUB
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub --test interval_lean -- --ignored
```

## Standalone Dual Home (`atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code`)

All `src/*.rs` files in `code/rust/math/mub/src/` (including `n6_cover` and the standalone exact kernels) are mirrored 1:1 by filename and SHA-256 into [atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust) with standalone manifest [atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/Cargo.toml](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/Cargo.toml) (zero workspace `engine_*` dependencies). Run standalone offline tests with:

```sh
cargo test --offline --locked --manifest-path atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/Cargo.toml
```

See [ARCHITECTURE.md](../../ARCHITECTURE.md) and [rust_file_inventory.md](../../rust_file_inventory.md) for the workspace-wide tiering roadmap.

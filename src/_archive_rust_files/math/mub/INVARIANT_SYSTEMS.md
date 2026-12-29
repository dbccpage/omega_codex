# Invariant Systems replay

The Rust crate replays the fixed June complex wall and the Omega Phase A
extension on the inputs below. The two experiment trees are pinned at
[`f9b51a1a0`](https://github.com/dbccpage/omega_codex/tree/f9b51a1a06efa1282602730abdc34a83fe64ab8a/experiments/noah_invariant_systems_mub).
The original experiment paths, published manifests, and receipts supply the
source terms for comparison.

| Result | Terms and checks |
| --- | --- |
| Direct product triple `T0` | For the 18 columns of the fixed canonical triple, a normalized rank-one Gram reproduces the June probability profile. The verifier reads the published polynomial Gram and complementary witness. It checks the exact polynomial identity, the kernel, strict diagonal dominance on the complement, and full span modulo a split prime. Together these checks give `max f = (88 + 3√6)/100` over complex unit vectors for that triple. |
| Indirect product triple `T1` | The June witness gives `f(v*) = (1163 + 38√3)/1265`. Rust checks its normalization, all 18 probabilities, and stationarity by comparing both coefficients in the published real radical expansion. |
| Product ceiling | The terms are a unit product state and a complete qubit MUB factor, with qutrit bases conditioned on the qubit outcome. Each conditional qutrit collision sum is at least `1/3`, and the complete qubit chain has total collision sum `2`. In the wall functional this bounds the product-state score by `4/5`. Rust checks both local chains, the composite MUB identities, and attaining rays including all six conditioned examples. |
| Exact quadrant cover | Fix the first coordinate to `1/√6`. In the first-quadrant cell for the remaining five coordinates, recompute the branch-and-bound exclusion of a common unbiased vector. The archived count is 177 visited boxes, 52 certified leaves and 37 off-torus leaves, with zero unresolved leaves. |
| Dimension-ten Phase A | Rebuild the three tensor-product bases in the shared cyclotomic field, polish a seeded critical ray at 460 decimal digits, and run the original 77 bounded integer-relation searches. The Clifford scan runs on the polished ray rounded to `f64`, using the archived `10⁻⁹` alignment tolerance. The global optimum and exact closed form remain open. |
| Transport | Check the archived transport receipt and its source bytes. The executable upper-bound replay independently expands the full identity. |

The witness checks use `engine_number_theory::Cyc24` and `Cyc120`. Phase A
uses the shared fixed-precision arithmetic and the math crate's relation
search. Vector covers use the existing rational interval representation.
The certificate's packed integers encode the published matrix and retain a
common denominator. The positive-complement sign check uses shared
quadratic arithmetic for ambiguous interval signs.

Run from the repository root with a complete copy of either experiment
directory. The published [v1.3 archive](https://zenodo.org/records/24637309)
contains `baseline/mub6-wall-artifacts-v1.zip`. Its `public-export/evidence`
contains the two exact Gram files named by the June manifest. Supply those
files in the replay copy. The executable reads and checks them as inputs.

```sh
cargo run --offline --locked --manifest-path code/rust/Cargo.toml \
  -p omega_mub --bin mub_invariant_systems -- all /path/to/experiment-copy
```

The executable also supports `manifest EXPERIMENT_ROOT`, `attainment`,
`indirect-attainment`, `product-ceilings`, `wall EVIDENCE_DIR`, `quadrant`,
`d10-census`, and `d10-phase [DIGITS]`. The standalone wall job verifies a
supplied certificate mathematically. The combined job also compares input
digests and the cover and Phase A results to the publication receipts.

```sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml \
  -p omega_mub --test invariant_systems_replay
```

The June companion archive also contains local-ball, orbit, Galois,
degree-six SOS, higher-dimensional lift, and Weyl-board research programs.
The current replay binds their source and receipt files through the
published manifest. Fresh native tests for those individual programs
remain separate work.

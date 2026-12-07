# Dimension-six MUB model and Fourier–Diţă cover

The `MUBN6Full` target in this package uses Lean and Mathlib 4.36.0. From the repository root, run:

```sh
cd fm/lean/Math/MUB
lake build MUBN6Full
```

## Module Inventory and Proved Statements

1. [`Model.lean`](Model.lean):
   - Defines `IsMUBFamily`, `Attainable`, `MatrixMUBFamily`, and `IsRawHadamard`.
   - `attainable_iff`: links `Attainable n` to `MatrixMUBFamily`.
   - `attainable_three : Attainable 3`: constructs three mutually unbiased bases in $\mathbb{C}^6$ via the tensor product of qubit (`2×2`) and qutrit (`3×3`) MUB triples.
   - `dephased_flat_of_unbiased_std` gives a flat representative up to a unit scalar. The two overlap lemmas identify normalized squared overlaps with one thirty-sixth of the unnormalized squared overlaps. Excluding unbiasedness requires a separate bound that rules out the unnormalized value 6.
2. [`IntervalSoundness.lean`](IntervalSoundness.lean):
   - Formalizes `RatInterval`, `ComplexRatBox`, integer-scaled `Span`, and `Rect`.
   - `cos_taylor_bound`, `sin_taylor_bound`, and `exp2PiIBox_mem`: certified rational Taylor polynomial enclosures for $\exp(2\pi i \theta)$ via Mathlib's `Complex.exp_bound'`.
   - `strict_overlap_exclusion_unnorm` and `strict_overlap_exclusion_norm`: strict interval exclusion of $|\langle h_c, v\rangle|^2 = 1/6$.
   - `Span.times_has`, `Span.square_has`, `Rect.times_has`, and `Rect.normSq_has`: soundness of fixed-scale integer arithmetic for pure-kernel `decide +kernel` checks.
3. [`CoverTreeSoundness.lean`](CoverTreeSoundness.lean):
   - `coverTree_sound`: zero-gap topological gluing for inductive binary-split `CoverTree k LeafData` over `RatBox k`.
   - `triangleExterior_sound`: refutes fundamental triangle membership `omegaFT a b` (`a ≤ 0 ∧ 0 ≤ a + b ∧ b - a ≤ 1/6`) on strict exterior boxes.
   - `fourierDita_perturbation_inCollarBox`: encloses any entrywise $L^\infty$ perturbation $|\Delta \operatorname{Re}|, |\Delta \operatorname{Im}| \le \varepsilon$ around $F^T(2\pi a, 2\pi b)$ inside `fourierDitaCollarBox`.
   - `certifiedRay_sound` and `quartetExclusion_sound`: soundness of the 5D `CircleArc` / `RayPlan` ray cover and 12-label bipartite 6-clique exclusion check (`checkBipartite6Clique`) for `¬ HasFourMUBExtension H`.
4. [`ReflectedSlices.lean`](ReflectedSlices.lean):
   - The source encodes the two-leaf geometry and checks the 36 entry enclosures by kernel reduction. The Rust verifier reads the JSON and checks the full five-dimensional ray cover.
   - `sliceTree_ok` and `sliceTree_exterior_discharged`: discharges the right `TriangleExterior` leaf (`margin = 1/384`) of the 2-leaf cover tree over `[-7/128, -5/96] × [11/96, 23/192]`.
   - `sliceHconj_ok` and `sliceHconj_correct`: certifies all 36 integer-scaled (`S = 1048576`) conjugate collar boxes for the active leaf `[-7/128, -5/96] × [11/96, 15/128]` with `eps = 3/2000`.
   - `cornerBoxExcluded_ok` and `slice_collar_excludes_corner_box`: excludes `|⟨col(scale H, 1), w⟩|^2 = 1/6` for every `H` in the reflected `±3/2000` collar and every standard-flat vector with phases $\varphi \in [0, 1/64]^5$.
   - `slice_collar_no_four_mub_of_ray_cover`: general bridge composing `sliceHconj_correct`, `sliceTree_exterior_discharged`, and `quartetExclusion_sound`.
   - Negative kernel `decide +kernel` controls: `neg_ctrl_false_triangle_exterior`, `neg_ctrl_out_of_bounds_split`, and `neg_ctrl_non_missing_overlap`.

## `#print axioms` Census

A separate `#print axioms` audit of all 133 public theorem and lemma declarations in the four modules and the smoke test found only `propext`, `Classical.choice` and `Quot.sound`. Selected results follow.

- `MUBN6Full.Smoke.complex_unit_normSq`: `[propext, Classical.choice, Quot.sound]`
   - `dephased_flat_of_unbiased_std` gives a flat representative up to a unit scalar. The two overlap lemmas identify normalized squared overlaps with one thirty-sixth of the unnormalized squared overlaps. Excluding unbiasedness requires a separate bound that rules out the unnormalized value 6.
- `MUBN6Full.RatInterval.mem_mul`, `RatInterval.mem_sq`, `ComplexRatBox.mem_dot`, `strict_overlap_exclusion_unnorm`, `strict_overlap_exclusion_norm`, `piRat_mem`, `cos_taylor_bound`, `sin_taylor_bound`, `exp2PiIBox_mem`, `Span.times_has`, `Span.square_has`, `Rect.times_has`, `Rect.normSq_has`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.coverTree_sound`, `triangleExterior_sound`, `fourierDita_perturbation_inCollarBox`, `hasFourMUBExtension_of_matrixFamily`, `certifiedRay_sound`, `quartetExclusion_sound`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.sliceTree_ok`, `sliceTree_exterior_discharged`, `sliceHconj_ok`, `sliceHconj_correct`, `cornerBoxExcluded_ok`, `slice_collar_excludes_corner_box`, `slice_collar_no_four_mub_of_ray_cover`, `neg_ctrl_false_triangle_exterior`, `neg_ctrl_out_of_bounds_split`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.neg_ctrl_non_missing_overlap`: `[propext]`

## Scope Boundary and Residual Frontier

- **Lean-kernel checked (`MUBN6Full`)**: `Attainable 3` ($N(6) \ge 3$), exact interval/Taylor/cover-tree/quartet-exclusion soundness theorems, the 2-leaf `sliceTree` discharge, the 36-entry `sliceHconj` collar (`eps = 3/2000`), and corner-box `[0, 1/64]^5` overlap exclusion.
- **Zero-float Rust checked (`code/rust/math/mub/n6_cover`)**: `dita_torus_global_cover.json` (`809` leaves across $\Omega_{\mathrm{FT}} \subset [-1/12, 0] \times [0, 1/6]$, `eps_cert = 3/2000`, `eps_target_box = 1/1000`, `min_margin = 15/549755813888`) and `dita_torus_lean_slice.json` (`2` leaves, `51` ray-cover labels, `6,181,527` 5D ray leaves) are verified by the standalone zero-float 256-bit Rust engine, not yet replayed inside Lean's kernel due to kernel reduction cost across 5D `CircleArc` and 51-label bitmask checks.
- **Quantitative Rust witness.** A fresh locked replay checks the full continuous ray-to-label traversal. A separate exact check on the same authenticated input proves a gap greater than $1/40000$ on each of 1,495,225 omitted cross edges. It returns two column indices from the assigned labels. The mathematical symmetry argument transports the gap over the closed Fourier parameter torus. [Pinned full-run receipt and selector](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscript/forced-rays/local-replacement/fourier-witness-replay.md)
- **Lean frontier.** Full kernel reflection of the 5D phase cubes and clique checks, instantiation of the symmetry transport in the concrete matrix model, and proof of the triple classification remain separate. The quantitative argument gives $N(6)=3$ on the imported Cárdenes Wuttig–Tindall classification terms. [Theorem and scope](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscript/forced-rays/local-replacement/fourier-witness.md)

import Gln.GaussianModel.MaassForms.Variety.StableHull.Defs

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [DecidableEq ι] {N : ∀ n, Sys (Ω n)}

variable (𝓕) in
def residues (s : Finset ι) (N X : ∀ n, Sys (Ω n)) : ℝ :=
  ⨅ Y : {Y // 𝓕.Bounded Y ∧ ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M)}, 𝓕.dimOver s (Y.1 * N) - 𝓕.dimOver s Y.1

variable (𝓕) in
structure AreFractions (N : ∀ n, Sys (Ω n)) (B : ℕ → ∀ n, Sys (Ω n)) : Prop where
  bounded (m) : 𝓕.Bounded (B m)
  dim_le (s) {X} (m : ℕ) : 𝓕.Bounded X → 𝓕.dimOver s (X * B m) ≤ 𝓕.dimOver s X + m * (𝓕.dimOver s (X * N) - 𝓕.dimOver s X)
  le_dim (s) {X} (m : ℕ) : 𝓕.Bounded X → m * 𝓕.residues s N X ≤ 𝓕.dimOver s (X * B m)
  gaps (s) {X N'} {m L : ℕ} (j : ℕ) : 𝓕.Bounded X → 𝓕.Bounded N' → 0 < m → 0 < L →
    𝓕.dimOver s (X * N) + j * 𝓕.residues s (N * N') X ≤ 𝓕.dimOver s (X * (N * N') ^ j) + ((m : ℝ)⁻¹ + (L : ℝ)⁻¹) * 𝓕.dimOver s (X * B m) +
      (1 - (L : ℝ)⁻¹) ^ j * 𝓕.dimOver s (X * N ^ m * N' ^ j)

end
end Maass.Varieties

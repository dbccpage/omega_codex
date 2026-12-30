import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)}

theorem hull_slow_box (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ V a (m : ℕ) Λ, (𝓕.scale k).Box V a → 0 ≤ Λ →
    letI L := (fun n => X n ^ k n) ^ m * V
    (𝓕.scale k).hull L Λ = min ((𝓕.scale k).vol ((𝓕.scale k).cls L)) Λ :=
  (Growth.coversLines x).mono fun _ h V a m _ v l => (h V a m v).hull_eq l

theorem inter_le_growth (d : Fintype.card ι = 2) (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ V a, (𝓕.scale k).Box V a → (∀ i, 0 < a i) →
    letI 𝓖 := 𝓕.scale k
    letI L := (fun n => X n ^ k n) * V
    ∀ Z (C Λ q : ℝ), 𝓕.Over Z → (∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank) → 𝓖.vol (𝓖.cls L) < Λ →
      (∃ᶠ t : ℕ in atTop, 𝓖.hull (L ^ t * Z) (Λ * t ^ 2) ≤ t ^ 2 * 𝓖.vol (𝓖.cls L) + t * q) → 𝓖.Rational Z ∧ 𝓖.inter (𝓖.cls L * 𝓖.cls Z) ≤ q := by
  filter_upwards [Growth.coversLines x, x.slow] with k lines y V a v p Z C Λ q z using Growth.inter_le_of_lines d y.rational v p lines z

end
end Maass.Varieties

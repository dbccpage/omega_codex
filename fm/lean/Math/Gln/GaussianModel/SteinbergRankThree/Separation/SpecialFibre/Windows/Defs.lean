import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SeparatingCharts

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations Filter

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K}

structure RealWindows (ch : 𝒞.Charts Unit) (good : Val K → CMPoint → Prop) : Prop where
  clear : ∃ δ > 0, ∀ᶠ R in atTop, ∀ P y, good P y → ∀ u, ∀ v ∈ shell, δ ≤ 𝒞.meanGap P R 𝒞.ruler y y (re u) (re u + re v)
  flat {N : ℕ} {ε : ℝ} : N ≠ 0 → 0 < ε → ∃ d > 0, ∀ κ B, ∀ᶠ ρ in atTop, ∃ R₀, ∀ P y, good P y → ∀ r > 0, ∀ g : Addr → ℝ, Continuous g → (∀ u, |g u| ≤ B) →
    ch.Apart P (fun _ => y) (levelCell N r) κ (fun u u' => mean ρ (fun t => g (u' () + t)) + d ≤ mean ρ fun t => g (u () + t)) →
      ∃ m, ∀ R ≥ R₀, ∀ u, |mean R (fun t => g (re u + t)) - m| ≤ ε

end SteinbergRankThree.Separation.Coords

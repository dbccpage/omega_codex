import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Conclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Existence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand (IsPolytope)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

attribute [local instance] Prime.Settled.field

open Grand.Limit in
theorem decides (G : Given) : ∃ Θ : Choices G → Robustness.Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, letI Θ := Θ C
    ∀ [C.HasGrids], C.IsTiedTower → C.total.NearlyContainsPolytopes → ∀ {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull), g.change = C.base.hom.change →
    ∀ S : C.Shared 𝔸, S.B.AbsorbsExponent → ∀ (s : ℚ) a, ∀ᶠ δ in dials, ∀ m ≥ 0, ∀ h ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ r : ℝ in atTop,
    ∀ least > 0, ∀ᶠ k in 𝓝[>] 0, ∀ α > 0, ∀ᶠ j in atTop, ∃ offer : C.Offer, ∀ (wish : C.Wish) n₁ R₁, IsPolytope R₁ → R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant →
    ∀ {r₁} (π : TestConstants C.dim r₁), π.α = α ∧ π.k = k ∧ ((2 ^ π.Δ.i : ℕ) / π.q : ℚ≥0) = h → ∀ K ≥ 1, ∀ᶠ cost in atTop, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ letters in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ size,
    ∀ᶠ j₂ in atTop, ∀ n R, IsPolytope R → R ∘ C.total.val n ∈ Set.Icc 0 majorant → ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
    ∀ (F : C.Frame ![C.polytope Θ r j₂ + R ∘ C.total.val n, C.polytope Θ r j + R₁ ∘ C.total.val n₁] H) (e : F.frame.r₁ = r₁), F.frame.IsFull → ∀ᶠ κ in atTop,
    ∀ {y} (𝔅 : AssembledFrameData F g κ a (e ▸ π) size letters y K ε cost η) (P : 𝔅.Placing δ m), P.terms s = offer.terms wish k →
    ∀ c ≥ least, ∀ w : Prime.Weight C.Λ, 𝔅.stand.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) →
      (∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → P.Decides S s c w :=
  Internal.decides_of G <| (Prime.Strong.eventually_tailored (G := G)).mono fun _ tailored _ _ => Internal.exists_decides tailored

end FormsAsCovers.Summit.Main

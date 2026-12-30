import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Presentation

namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Set
open scoped NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup Ω n) {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d)
  [Variety.Consts (Legs c) X.self.Fn]

variable {c X} in
inductive Input.Sheet.IsBuilt {N T m} {far : Bool} {E : Scene c X N far} {D : Input E T m} : D.Sheet → Prop
  | intro {k l l' 𝓓 u w η} {Y : Scheme c.R k l} {slow : Y.IsSlow c T u w η} {s : Scheme.Size k l l' 𝓓} (B : D.Built slow s) : IsBuilt B.sheet

def Blurs : Prop := ∃ (A : ℕ) (C : ℝ), ∀ ⦃N : ℕ⦄ ⦃τ u : ℚ⦄ ⦃ε : ℝ⦄ ⦃cell : Set c.𝔾⦄ (K : ℝ), 0 < N → N < τ → 0 < u → 0 < ε → cell ∈ 𝓝 1 →
  ∃ w > 0, ∀ᶠ v in 𝓝[>] (0 : ℚ), ∃ κ : ℝ≥0, ∀ a ∈ Icc 0 v, ∀ m, ∀ T ∈ Icc 0 (w / 2), ∀ w₂ > 0, ∀ τ₂, ∀ δ₂ > 0, ∃ K₂, ∃ η > 0, ∀ 𝓐, ∃ r > (0 : ℝ), ∃ ν > 0,
  ∀ ⦃far⦄ (E : Scene c X N far) (D : Input E T m), (∀ j, D.IsInner j K w τ (A * v) a) → ∃ (S : D.Sheet) (B : Bool → Formal c.R S.k), letI mod := S.reading.mod E.terms
    S.IsBuilt ∧ S.IsSound ∧
    (∃ t₀ ∈ Icc w τ, ∀ j, (B j).Fits (sections _) u ∧ ∃ R, letI M := E.terms.lift ⟨0, (B j).gen, R⟩; (B j).IsCore R ∧ S.IsProduct M ∧ S.LengthBoundedModThick M j a t₀ (r * κ) δ₂) ∧
    (∀ j, Ranks.IsFit E.T.𝒰 N (mod (B j)) ∧ ∀ (σ : Bool → _) (s : Bool → ℝ), (∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) → s true + s false ≤ ε →
      (∀ g ∈ cell, ∀ M, S.Alike M ν j g a w₂ τ₂ δ₂ K₂ η 𝓐 → ∀ e ∈ Icc 0 u, ∀ i, letI M' : Formal _ S.k := ⟨e - a, M.gen, M.rel⟩
        |ν * σ i (Subs.sp (S.reading.top M') (S.reading.bot M')) - s i| ≤ ε) → ∀ i, σ i (mod (B j)) ≤ r * (s i + C * ε))

end FormsAsCovers.Summit.Robustness.Middle

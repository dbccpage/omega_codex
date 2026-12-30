import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.LinearTerms

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Topology Diagonal Far.Halves.Kept
open Grand.Variety (late)
open FormsAsCovers.Blur.ModuleRanks (Setup)
open Robustness.Bridge.Terms (seq good)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {P P' I : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {c : Setup L n} [Variety.Consts (Op (Blur.True.ground c.𝓖).k.lin) X'.self.Fn] {far} (Z : Robustness.Bridge.Widths X' far) (Q : ℕ → P' → ℝ)
  (f : c.M.X.F →ₒ X'.self.Fn) (g : c.𝔾) (𝓐 : Finset (Op (Sht (matrices L) n))) (e₀ : ℚ) (l : Filter I) {A : I → Native X}
  (φ : ∀ i, X'.self.Fn × X'.self.Fn →+* Module.End (A i).R (A i).N) (term : I → ℕ) (δ : ℝ≥0∞) (D : ℚ)

local notation "𝐥" => Robustness.Bridge.Terms.lim f

def HasRatios (U W : ∀ i, (A i).Sub) : Prop := ∀ e ∈ Set.Ioc 0 e₀, ∀ a, (∃ x ∈ 𝓐, ‖a - x‖ ≤ e₀) → ∀ s ∈ (good Z Q f).sec e, ∀ s' ∈ (good Z Q f).sec e,
  ∀ r ∈ (good Z Q f).sec (D + e), ∀ r' ∈ (good Z Q f).sec (D + e), ‖Robustness.origin c D * fam c a * 𝐥 s - 𝐥 r‖ ≤ e → IsUnit (𝐥 s) → Commute (𝐥 s) (fam c a) →
    𝐥 s' = .map late (c.M.acts.hom g) (𝐥 s) → 𝐥 r' = .map late (c.M.acts.hom g) (𝐥 r) → ∀ᶠ i in l, letI x := (f (c.M.acts.hom g (letter D a)), f (letter D a))
      ParametrisedFamilies.gauge _ ((U i).map (φ i x)) (W i ⊔ (φ i (x * (seq f s' (term i), seq f s (term i)) - (seq f r' (term i), seq f r (term i)))).range) ≤ δ

end FormsAsCovers.Summit.Robustness.Join

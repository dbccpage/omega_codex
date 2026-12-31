import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Defs

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open QuaternionForms (Gauge consts)
open Grand.Variety (ev)

def Joint.MixesInside {K Λ : Type} [OpField K] [Ring Λ] {d k : ℕ} {X : Polarised K Unit d} (J : Joint X.Lim Λ k) (G : Gauge Λ) (a : ℚ) (θ : X.Lim) (F : Set (Letter X.Lim))
    (ν δ : ℝ) : Prop :=
  ∃ (μ : ScaledLengthModel X) (n : ℕ) (r : ℚ → Fin k) (z : ℚ → Fin k → consts X.Lim), (n + 1) * μ.ν = ν ∧ θ ∈ μ.𝓡.sec a ∧ (∀ j r i, J.q j r i ∈ μ.𝓡.sec (J.deg r)) ∧
    (∀ t i, μ.π t t 1 * z t i = z t i) ∧ ∀ p ∈ F, p ∈ μ.𝓡.letters ∧ p.src + a ≤ μ.τ ∧ p.tgt + a ≤ μ.τ ∧
      Linked G (fun a b s => J.const (μ.π a b (ev s))) (fun j t => (Layer.rel J.const μ.π J.deg (J.q j) (coeffs (J.side true)) (t + a)).comap (J.const (μ.π t (t + a) (ev θ))))
        (fun t => (coeffs (J.side true) (r t)).map (Layer.lin J.const (z t))) (.ofReal (μ.ν * δ)) p

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n)

def DoubleSmoothing : Prop := ∃ (A : ℕ) (C : ℝ), ∀ ⦃𝓓 : Finset ℚ⦄ ⦃τ u : ℚ⦄ ⦃ε : ℝ⦄ ⦃β : Set c.𝔾⦄ (K : ℝ), 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Ioo 0 τ) → 0 < u → 0 < ε → β ∈ 𝓝 1 →
  ∃ w > 0, ∀ᶠ v in 𝓝[>] (0 : ℚ), ∀ δ₁ > (0 : ℝ), ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 (τ - v) ∧ p.tgt ∈ Ioc 0 (τ - v)) ∧
  ∃ δ > (0 : ℝ), ∃ ν > (0 : ℚ), ∃ r > (0 : ℝ), ∀ a ∈ Icc 0 v, ∀ m₀ k, ∃ η > 0, ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (J : Joint c.R Λ (k + 1)), letI M := J.side
    (∀ j, IsSlow c G w m₀ η (M j) ∧ IsInner c (M j) G K w τ (A * v) (interior c (M j) a)) → ∃ P : Bool → Formal c.R (k + 1),
    (∀ j, (P j).Fits (sections _) u ∧ (∀ x ∈ (P j).gen, x.src = none) ∧ ∀ σ, IsBracket (M j) G 𝓓 u σ → (∀ i, IsTaut (M j) G 𝓓 u (σ i)) →
      HasSmallDefect c σ β u ε (interior c (M j) a) → ∀ i, σ i (P j) ≤ r * (σ i (interior c (M j) a) + C * ε)) ∧
    (J.MixesInside G a (c.Θ a) F ν δ → ∀ σ, IsTaut (M true) G 𝓓 u σ → |σ (P true) - σ (P false)| ≤ r * δ₁)

end FormsAsCovers.Summit.Robustness

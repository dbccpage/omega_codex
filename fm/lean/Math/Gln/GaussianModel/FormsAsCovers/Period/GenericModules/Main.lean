import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Mean
import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Curve

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}
variable {τ : Ω.Sub Unit → Ω.Sub Unit → ℝ}

namespace Box
theorem eq_integral (c : Continuous f) (a : B.IsAdditive τ) (k : B.IsContinuous τ) (d : B.HasDensity τ f) (h : B.IsMod P' P) :
    τ P' P = ∫ σ, f σ ∂B.length P' P := a.unique (isAdditive_mean c) k (isContinuous_mean c) d hasDensity_mean h

variable (B) in
theorem integral_spec (c : Continuous f) : let τ P' P := ∫ σ, f σ ∂B.length P' P; B.IsAdditive τ ∧ B.IsContinuous τ ∧ B.HasDensity τ f :=
  ⟨isAdditive_mean c, isContinuous_mean c, hasDensity_mean⟩

theorem near (c : Continuous f) (a : B.IsAdditive τ) (k : B.IsContinuous τ) (d : B.HasDensity τ f) (h : B.IsMod P' P) (p : IsProfile φ)
    (le : φ ≤ B.ψ) (kills : B.K φ ≤ P') {r : ℝ} (n : ∀ σ, φ σ ≠ 0 → |f σ - r| ≤ ε) : |τ P' P - r * B.len P' P| ≤ ε * B.len P' P :=
  eq_integral c a k d h ▸ h.integral_near Rules.IsOpenProfile.zero.profile p B.profile.1 le kills (by simp) c fun σ e => n σ e.symm

end Box

theorem narrow (c : Continuous f) (σ : Z) (pos : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {A : Type} (B : Box Ω Z A),
    (∀ z, B.ψ z ≠ 0 → dist z σ < δ) → ∀ τ, B.IsAdditive τ → B.IsContinuous τ → B.HasDensity τ f →
    ∀ P' P, B.IsMod P' P → |τ P' P - f σ * B.len P' P| ≤ ε * B.len P' P :=
  (Metric.continuous_iff.1 c σ ε pos).imp fun _ h => ⟨h.1, fun B n _ a k d _ _ m =>
    Box.near c a k d m B.profile le_rfl (by simp) fun z e => (h.2 z (n z e)).le⟩

end FormsAsCovers.Period.Pieces

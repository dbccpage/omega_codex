import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.ExtensionComparison

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {P B B' : Multi} {n : ℕ} [NeZero n] {u : ℕ → ℕ}

theorem curve_le_of_hull (top : Tendsto u (hyperfilter ℕ) atTop) {p : P.Hom B} {p' : P.Hom B'} {X X' Γ} (x : (B.scaled u n).Rational X) (x' : (B'.scaled u n).Rational X')
    (h : ∀ᶠ i in hyperfilter ℕ, ∀ M : Sys _, M.Over (P.var n).const (P.var n).field → ∀ Λ ≥ 0,
      (p'.sys M * X' i).hull (B'.var n).const Λ ≤ (p.sys M * X i).hull (B.var n).const Λ) (c : Γ ∈ P.curves u n) : Γ ⟨B', p', X'⟩ ≤ Γ ⟨B, p, X⟩ := by
  refine closure_minimal (t := {Γ : P.Test n → ℝ | Γ ⟨B', p', X'⟩ ≤ Γ ⟨B, p, X⟩}) (fun Γ c => ?_) (isClosed_le (continuous_apply _) (continuous_apply _)) c
  induction c using Submodule.span_induction with
  | mem _ m => obtain ⟨Z, z, rfl⟩ := m; exact Growth.inter_le top x x' h z
  | zero => exact le_refl (0 : ℝ)
  | add _ _ _ _ a b => exact add_le_add a.out b.out
  | smul t _ _ a => exact mul_le_mul_of_nonneg_left a.out t.2

end RankTwoForms.Hybrid

import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Defs
import Gln.AbelianVarieties.ThetaHeight.JacobiReduction
import Gln.AbelianVarieties.ThetaHeight.SymplecticGenerators
import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Main
import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Symplectic
import Gln.AbcConjecture.NumberFields.Preliminaries.Matrix.JacobiReduced

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.N
open AbcNumberFields.ThetaHeights Matrix Complex

variable {g : ℕ}

theorem corner {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem exists_shift (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : Pt g, symplecticAction γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [symplecticAction, symplecticNumerator, symplecticDenominator]

theorem exists_isJacobiReduced_act (τ : Pt g) (hτ : τ ∈ siegel g) : ∃ γ : Sp g, IsJacobiReduced (act γ.1 τ) := by
  have hA := symplecticActionSiegel_holds g
  obtain ⟨γ₀, m₀, hmax⟩ := imagDetMaximum_holds g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, j1, j2, j3, j4, j5, j6⟩ := ThetaHeightTheory.Fresh.jacobi_holds g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := ThetaHeightTheory.Fresh.unimodular_holds g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := exists_shift (Matrix.of fun i j => -round (symplecticAction (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (symplecticAction (γ₂ * (γ₁ * γ₀)) τ).map im = ThetaHeightTheory.Fresh.congr U ((symplecticAction γ₀ τ).map im) := by
    have f₁ : symplecticAction (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [ThetaHeightTheory.Fresh.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(symplecticAction (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, j1, j2, j3, j4, j5, fun i hi => ?_, i₂.trans j6⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := ThetaHeightTheory.Fresh.inversion_holds g
  have h1 := det_im_mobius m₃ s₂
  rw [show (mobiusDenom γ₃ (symplecticAction (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((symplecticAction (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((symplecticAction γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, ThetaHeightTheory.Fresh.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (symplecticAction (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (corner d j1 j2 rfl).symm.trans (congrFun (congrFun (i₂.trans j6) 0) 0).symm
  have h6 := abs_le.1 (r₂ 0 0)
  have h7 := j4 0
  rw [← h3] at h2
  change ((mobius γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (symplecticAction (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 h6
  have h8 : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem reduced_of_isJacobiReduced {τ : Pt g} (h : IsJacobiReduced τ) : Reduced (1 / red g) τ := by
  obtain ⟨hs, hr, ν, d, j1, j2, j3, j4, j5, j0, j6⟩ := h
  obtain ⟨b1, b2, b3⟩ := AbcNumberFields.Preliminaries₃.JacobiReduced.bounds_of_jacobiDenom ⟨ν, d, j1, j2, j3, j4, j5, j6⟩
  have e : 1 / (red g : ℝ) = 1 / (AbcNumberFields.Preliminaries₃.jacobiDenom g : ℝ) / 2 := by
    rw [show red g = 2 * AbcNumberFields.Preliminaries₃.jacobiDenom g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (AbcNumberFields.Preliminaries₃.jacobiDenom g : ℝ) := by positivity
  rw [e]
  generalize 1 / (AbcNumberFields.Preliminaries₃.jacobiDenom g : ℝ) = c at b1 b2 b3 hp
  simp only [Matrix.map_apply] at b1 b2 b3
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun j6 _) _).trans (corner d j1 j2 rfl)
    have := b2 ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [j0 ⟨0, i.pos⟩ rfl]
  · nlinarith [b3 i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [b1 m, mul_nonneg hp h0]

theorem jacobi_reduction_holds : SiegelReductionExplicit := fun _ => ⟨exists_isJacobiReduced_act, fun _ => reduced_of_isJacobiReduced⟩

end SiegelZilberPink.N

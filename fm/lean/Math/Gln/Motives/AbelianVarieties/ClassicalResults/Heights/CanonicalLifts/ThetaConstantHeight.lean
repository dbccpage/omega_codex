import Gln.AbelianVarieties.EffectiveTheta.Theta.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ThetaConstantDescent

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix NumberField Module ThetaBound

variable {g : ℕ}

theorem siegel_matrix_of_mem_siegel {τ : SiegelFamily.sym g} (h : τ ∈ SiegelFamily.siegel g) : AnalyticThetaSeries.K.InSiegelHalfSpace₂ (Matrix.of τ.1) := by
  have s : ∀ i j, τ.1 i j = τ.1 j i := τ.2
  refine ⟨Matrix.ext fun i j => s j i, .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simp [s i j]) fun a ha => ?_⟩
  simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using h a ha

theorem eq_th (τ : SiegelFamily.sym g) (a : HomologyBasisIndex g → ℚ) :
    SiegelHeight τ a = AnalyticThetaSeries.K.ThetaSeriesValue (Matrix.of τ.1) (fun i => (a (.inl i) : ℝ), fun i => (a (.inr i) : ℝ)) := by
  rw [← jet_none (Ω := Matrix.of τ.1) (Matrix.ext fun i j => τ.2 j i), jet, SiegelHeight, CanonicalThetaHeight.cst, ← tsum_mul_right]
  refine tsum_congr fun l => ?_
  rw [Option.elim_none, one_mul, ex, AnalyticThetaSeries.K.ex, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, mulVec, AnalyticThetaSeries.K.cx, of_apply, Complex.ofReal_ratCast, Finset.mul_sum, mul_add, neg_div, mul_neg,
    Finset.sum_div, ← Finset.sum_neg_distrib, add_assoc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

theorem sum_error_le {G : ℕ → ℕ} {s a : ℕ} {d l δ : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l) (hδ : 0 ≤ δ) :
    a * d + ∑ n ∈ Finset.range s, d * (G n * ((1 + l) ^ G n + δ)) ≤
      d * ((a + ∑ n ∈ Finset.range s, G n : ℕ) * ((1 + l) ^ (a + ∑ n ∈ Finset.range s, G n) + δ)) := by
  have h1 : 1 ≤ 1 + l := by linarith
  rw [← Finset.mul_sum, mul_comm, ← mul_add, Nat.cast_add, add_mul, Nat.cast_sum, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((one_le_pow₀ h1).trans (le_add_of_nonneg_right hδ))) (Finset.sum_le_sum fun n hn => ?_)) hd
  have := Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) hn
  gcongr
  omega

theorem sZ (h : GaussLog) : CanonicalLiftFirstCondition := fun g => by
  obtain ⟨G, h⟩ := h
  obtain ⟨N, c, -, -, hN⟩ := tangentBoundEff
  obtain ⟨N0, N8, hI, hH⟩ := hN g
  refine ⟨N g * (degree G (equationBound g (N g)) g (N g)).factorial,
    Nat.mul_pos (Nat.pos_of_ne_zero N0) (Nat.factorial_pos _), fun M M0 hM => ?_⟩
  generalize hs : FibrePower.bound G (size (equationBound g (N g)) g (N g)) = s
  refine ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun τ hτ k _ y hζ ⟨κ, hκ, hy⟩ => ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hl : 0 ≤ Real.log (finrank ℚ k) := Real.log_natCast_nonneg _
  have hδ : 0 ≤ Real.log |(discr k : ℝ)| / finrank ℚ k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  let ch := (Equiv.sumArrowEquivProdArrow (Fin g) (Fin g) (Fin M)).symm
  have hb := thetaAt_of_dvd (h k) (fun n => by positivity) tangentKernel torsionRational torsionDense
    (equations_of tangentKernel torsionRational torsionDense) (even_iff_two_dvd.2 (dvd_trans (by norm_num) N8)) hI M0.ne'
    hM (hH M M0.ne' ((dvd_mul_right _ _).trans hM))
    ⟨Matrix.of τ.1, algebraMap k ℂ, y ∘ ch, siegel_matrix_of_mem_siegel hτ, ⟨⟨_, hζ⟩ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AnalyticThetaSeries.K.ex, ← Complex.exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, κ, hκ, funext fun b => by
      refine Eq.trans ?_ (congrFun hy (ch b))
      rw [thetaConstantOfLevel, eq_th, nulls]
      congr 1
      exact Prod.ext (funext fun i => by push_cast; rfl) (funext fun i => by push_cast; rfl)⟩
  rw [hs, Height.logHeight_comp_equiv] at hb
  refine hb.trans (le_of_eq_of_le ?_ (sum_error_le (Nat.cast_nonneg _) hl hδ))
  push_cast; rfl

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

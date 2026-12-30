import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Twists.MellinIntegrals
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section

namespace SteinbergRankThree.Analysis

open NumberField Filter MeasureTheory ContDiff Complex Set ComplexConjugate Real
open GaussianFoundations.HeckeCharacters₂ (lap vert Thin vert_lap)
open Automorphic.Twists (Slow fast differentiable_lap lap_le hasSum_line)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {W : ℝ → ℂ} {ψ : Hecke F} {R : ℝ}

namespace Second

theorem lap_scale (p : 0 < R) (s) : lap (fun x => W (x / R)) s = R * lap W (R * s) := by
  have := Measure.integral_comp_div (fun y : ℝ => cexp (R * s * y) * W y) R
  rw [abs_of_pos p] at this
  refine .trans (integral_congr_ae (.of_forall fun x => ?_)) this
  have := ofReal_ne_zero.2 p.ne'
  dsimp only; congr 2; push_cast; field_simp

theorem lap_wide (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) (o : 1 ≤ R) (k : ℕ) :
    ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ R → ‖lap W s‖ ≤ C / (1 + |s.im|) ^ k := by
  have p : 0 < R := by positivity
  obtain ⟨C, _, h⟩ := lap_le (φ := fun x => W (x / R)) (d.comp (by fun_prop))
    (c.comp_homeomorph (Homeomorph.mulRight₀ _ (inv_ne_zero p.ne'))) k
  refine ⟨C * R ^ k, by positivity, fun s l => ?_⟩
  have := h (s / R) (by rwa [div_ofReal_re, abs_div, abs_of_pos p, div_le_one p])
  rw [lap_scale p, mul_div_cancel₀ _ (ofReal_ne_zero.2 p.ne'), norm_mul, Complex.norm_of_nonneg p.le, div_ofReal_im, abs_div, abs_of_pos p,
    one_add_div p.ne', div_pow, div_div_eq_mul_div] at this
  exact ((le_mul_of_one_le_left (norm_nonneg _) o).trans this).trans (by gcongr)

theorem thin_lap (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) (o : 1 ≤ R) {G} (h : Slow G 0 R) : Thin (fun s => G s * lap W s) 0 R := by
  obtain ⟨M, _, k, m⟩ := h.bound
  obtain ⟨C, _, l⟩ := lap_wide d c o (k + 2)
  refine ⟨h.1.mul (differentiable_lap (fast d.continuous c)).differentiableOn, M * C, 0, fun s r _ => ?_⟩
  have : (1 + |s.im|) ^ (3 / 2 : ℝ) ≤ (1 + |s.im|) ^ 2 := by
    rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
  grw [norm_mul, m s r, l s (by rw [abs_of_nonneg r.1]; exact r.2), this]
  apply le_of_eq; field_simp; ring

theorem term_add (c z w : ℂ) (𝔫) :
    c * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (z + w) = c * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ z * cexp (-w * Real.log 𝔫.absNorm) := by
  obtain rfl | n := eq_or_ne 𝔫 0
  · simp only [map_zero, mul_zero, zero_div, zero_mul]
  have : (𝔫.absNorm : ℂ) ≠ 0 := mod_cast (Automorphic.absNorm_pos n).ne'
  rw [cpow_add _ _ this, cpow_def_of_ne_zero this w, neg_mul, Complex.exp_neg, natCast_log, mul_comm w]; ring

end Second

open Second

theorem transform_eq (ξ : ℝ) : transform W ξ = lap W (ξ * I) / (2 * π) := by
  rw [transform, lap, div_eq_inv_mul]; congr 2; ext x; ring_nf

theorem transform_scale (p : 0 < R) (ξ) : transform (fun x => W (x / R)) ξ = R * transform W (R * ξ) := by
  simp [transform_eq, lap_scale p, mul_assoc, mul_div_assoc]

theorem transform_shift (y ξ : ℝ) : transform (fun x => W (x - y)) ξ = cexp (ξ * y * I) * transform W ξ := by
  rw [transform, transform, mul_left_comm, ← integral_const_mul (cexp _), ← integral_add_right_eq_self _ y]
  congr 2; ext x; simp [mul_add, add_mul, Complex.exp_add]; ring

theorem transform_reflect (y ξ : ℝ) : transform (fun x => conj (W (y - x))) ξ = cexp (ξ * y * I) * conj (transform W ξ) := by
  rw [transform, transform, map_mul, mul_left_comm, ← integral_conj, ← integral_const_mul (cexp _), ← integral_sub_left_eq_self _ _ y]
  congr 1
  · simp [map_ofNat]
  congr 1; ext x; simp [mul_sub, sub_mul, Complex.exp_sub, ← exp_conj, Complex.exp_neg]; ring

theorem continuous_transform (d : Continuous W) (c : HasCompactSupport W) : Continuous (transform W) := by
  have := (differentiable_lap (fast d c)).continuous
  rw [funext transform_eq]; fun_prop

theorem transform_le (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) (k : ℕ) : ∃ C ≥ 0, ∀ ξ, ‖transform W ξ‖ ≤ C / (1 + |ξ|) ^ k := by
  obtain ⟨C, _, h⟩ := lap_le d c k
  refine ⟨C / ‖(2 * π : ℂ)‖, by positivity, fun ξ => ?_⟩
  grw [transform_eq, norm_div, h _ (by simp), div_right_comm]; simp

theorem integrable_transform (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) : Integrable (transform W) := by
  simpa [funext transform_eq] using ((thin_lap d c le_rfl (Slow.sum {()} 1 0)).integrable (σ := 0) (by simp)).div_const (2 * π : ℂ)

theorem integral_transform (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) (x : ℝ) : ∫ ξ, transform W ξ * cexp (-(ξ * x * I)) = W x := by
  have := vert_lap d.continuous ((fast d.continuous c).exp_mul' (0 : ℝ)).integrable
    (by simpa using (thin_lap d c le_rfl (Slow.sum {()} 1 0)).integrable (σ := 0) (by simp)) (-x)
  rw [neg_neg, vert, ← integral_div] at this
  rw [← this]; congr 1; ext ξ; rw [transform_eq]; push_cast; ring_nf

namespace Series

variable (A : Series S)

theorem continuous_L (p : ψ.Primitive) : Continuous fun t : ℝ => A.L ψ (1 / 2 + t * I) :=
  (A.holomorphic p).continuousOn.comp_continuous (by fun_prop) (by simp)

theorem slow (p : ψ.Primitive) (b) : Slow (A.L ψ) (1 / 2) b := by
  obtain ⟨k, h⟩ := A.bound
  have : 0 ≤ cond ψ := by unfold cond archSize; positivity
  refine ⟨(A.holomorphic p).mono fun s m => one_half_pos.trans_le m.1, (cond ψ * 2) ^ k, by positivity, k, fun s m => (h ψ p s m.1).trans ?_⟩
  rw [← mul_pow, mul_assoc]; gcongr (_ * ?_) ^ _; linarith [abs_nonneg s.im]

theorem block_eq_poly {Z : ℝ} (p : 0 < Z) (h : ∀ x > Real.log Z, W x = 0) (t) :
    A.block W ψ t = poly Z (fun 𝔫 => A.coeff 𝔫 * W (Real.log 𝔫.absNorm)) ψ t := by
  refine tsum_eq_sum fun 𝔫 m => ?_
  obtain rfl | n := eq_or_ne 𝔫 0
  · simp only [map_zero, mul_zero, zero_div]
  rw [h _ (log_lt_log p (not_le.1 fun l => m (Automorphic.mem_ideals.2 ⟨n, l⟩)))]; simp

end Series

instance hasFormula : HasFormula F where
  out {S} A W ψ t p d c := by
    have : Countable (Ideal (𝓞 F)) := countable_univ_iff.1 <|
      (countable_iUnion fun n => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).countable).mono fun 𝔫 _ => mem_iUnion.2 ⟨𝔫.absNorm, le_refl 𝔫.absNorm⟩
    obtain ⟨σ₀, h⟩ := A.hasSum
    obtain ⟨σ, o, l⟩ := exists_ge_ge 1 σ₀
    have z : 0 ≤ σ := by positivity
    have a := thin_lap d c o ((A.slow p (1 / 2 + σ)).comp le_rfl (1 / 2 + t * I) (by simp) (by simp))
    simp only [ofReal_one, one_mul] at a
    have i : Integrable fun t : ℝ => lap W (σ + t * I) := by simpa using (thin_lap d c o (Slow.sum {()} 1 0)).integrable ⟨z, le_rfl⟩
    have s := hasSum_line (G := fun w => A.L ψ (1 / 2 + t * I + w)) (σ := σ) (c := fun 𝔫 => A.coeff 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I))
      (l := fun 𝔫 => Real.log 𝔫.absNorm) (fun w e => by simp only [← term_add]; exact h ψ p _ (by simp; linarith)) i 0
    simp only [vert_lap d.continuous ((fast d.continuous c).exp_mul' σ).integrable i, ← a.shift z, zero_sub, neg_neg] at s
    have e (ξ : ℝ) : transform W ξ * A.L ψ (1 / 2 + (t + ξ : ℝ) * I) = A.L ψ (1 / 2 + t * I + ξ * I) * lap W (ξ * I) / (2 * π) := by
      rw [transform_eq]; push_cast; ring_nf
    simp only [e, integral_div]
    exact ⟨by simpa using (a.integrable ⟨le_rfl, z⟩).div_const (2 * π : ℂ),
      ((tsum_congr fun 𝔫 => by ring).trans s.tsum_eq).trans (by simp [vert])⟩

theorem Series.block_scale (A : Series S) (p : ψ.Primitive) (d : ContDiff ℝ ∞ W) (c : HasCompactSupport W) (r : 0 < R) (t : ℝ) :
    Integrable (fun ξ => transform W ξ * A.L ψ (1 / 2 + (t + ξ / R : ℝ) * I)) ∧
      A.block (fun x => W (x / R)) ψ t = ∫ ξ, transform W ξ * A.L ψ (1 / 2 + (t + ξ / R : ℝ) * I) := by
  obtain ⟨i, e⟩ := HasFormula.out A (W := fun x => W (x / R)) t p (d.comp (by fun_prop)) (c.comp_homeomorph (Homeomorph.mulRight₀ _ (inv_ne_zero r.ne')))
  simp only [transform_scale r, mul_assoc (R : ℂ)] at i e
  constructor
  · simpa [mul_div_cancel₀ _ r.ne', r.ne'] using (i.comp_div r.ne').const_mul (R : ℂ)⁻¹
  have := Measure.integral_comp_div (fun ξ => transform W (R * ξ) * A.L ψ (1 / 2 + (t + ξ : ℝ) * I)) R
  simp only [mul_div_cancel₀ _ r.ne', abs_of_pos r] at this
  rw [e, this, integral_const_mul]; rfl

end SteinbergRankThree.Analysis

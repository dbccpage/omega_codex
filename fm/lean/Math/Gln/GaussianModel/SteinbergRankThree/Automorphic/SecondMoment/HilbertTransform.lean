import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.CriticalLineIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

namespace SteinbergRankThree.Analysis.Second

open Filter MeasureTheory ContDiff Complex Set ComplexConjugate Real
open GaussianFoundations.HeckeCharacters₂ (lap vert Thin thin_poles vert_poles)
open Automorphic.Twists (fast differentiable_lap)

variable {G : ℂ → ℂ} {σ : ℝ}

theorem hilbert (o : 1 ≤ σ) (d : DifferentiableOn ℂ G {s | -(1 / 2) < s.re}) {C : ℝ} (b : ∀ s : ℂ, s.re ∈ Icc 0 σ → ‖G s * (s + 1)‖ ≤ C)
    {x : ℝ} (z : G 0 = x) {m n : ℝ → ℝ} (i : Integrable m) (j : Integrable n) (l : ∀ ξ : ℝ, |(G (ξ * I)).im| ≤ |ξ| * m ξ)
    (r : ∀ ξ : ℝ, ‖G (σ + ξ * I)‖ ≤ n ξ) : π * x ≤ (∫ ξ, m ξ) + ∫ ξ, n ξ := by
  have p : 0 < σ := by positivity
  let D (s) := dslope (fun s => G s * (s + 1)) 0 s / (s + 1)
  have u {s : ℂ} (h : 0 ≤ s.re) : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have e {s : ℂ} (h : 0 ≤ s.re) (n : s ≠ 0) : D s = G s / s - x * ((s - 0) * (s - -1))⁻¹ := by
    have := u h
    simp only [D, dslope_of_ne _ n, slope_def_field, z, sub_zero, sub_neg_eq_add]; field_simp; ring
  have t : Thin D 0 σ := by
    refine .of_sq (.div (((differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).2
      (d.mul (by fun_prop))).mono fun s h => show -(1 / 2) < s.re by linarith [h.1]) (by fun_prop) fun s h => u h.1) 0 (-1) (C := C + C) fun s h => ?_
    have a := norm_sub_le_of_le (b s h) (b 0 ⟨le_rfl, p.le⟩)
    refine le_trans (le_trans (le_of_eq ?_) a) (le_mul_of_one_le_right ((norm_nonneg _).trans a) (by simp))
    have := u h.1
    rw [← sub_smul_dslope (fun s => G s * (s + 1))]; congr 1; simp only [D, sub_neg_eq_add, smul_eq_mul]; field_simp
  have a := t.integrable ⟨le_rfl, p.le⟩
  have s := t.shift p.le 0
  have v := vert_poles (u := 0) (v := -1) (σ := σ) p (by simp; linarith) 0
  simp only [vert, max_self, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add, sub_self] at s v a
  have w : (2 * π : ℂ) ≠ 0 := by simp
  rw [div_left_inj' w] at s
  rw [zero_sub, neg_neg, one_mul, div_eq_iff w, zero_mul] at v
  have k : ‖∫ ξ : ℝ, D (σ + ξ * I) + x * ((σ + ξ * I - 0) * (σ + ξ * I - -1))⁻¹‖ ≤ ∫ ξ, n ξ :=
    norm_integral_le_of_norm_le j (.of_forall fun ξ => by
      rw [e (by simp [p.le]) (ne_zero_of_re_pos (by simpa)), sub_add_cancel, norm_div]
      exact (div_le_self (norm_nonneg _) (le_trans (by simpa) (re_le_norm _))).trans (r ξ))
  rw [integral_add (t.integrable ⟨p.le, le_rfl⟩) (((thin_poles (u := 0) (v := -1) p (by simp; linarith)).integrable (left_mem_Icc.2 le_rfl)).const_mul _),
    integral_const_mul, v, mul_zero, add_zero, ← s] at k
  grw [← k, ← re_le_norm]
  rw [← RCLike.re_eq_complex_re, ← integral_re a, ← integral_add i a.re, ← integral_univ_inv_one_add_sq, ← integral_mul_const]
  refine integral_mono_ae (integrable_inv_one_add_sq.mul_const _) (i.add a.re) ?_
  filter_upwards [Measure.ae_ne volume 0] with ξ n
  have : -m ξ ≤ (G (ξ * I)).im / ξ := neg_le_of_abs_le (by rw [abs_div, div_le_iff₀' (abs_pos.2 n)]; exact l ξ)
  suffices (D (ξ * I)).re = (G (ξ * I)).im / ξ + (1 + ξ ^ 2)⁻¹ * x by simp only [RCLike.re_to_complex]; linarith
  rw [e (by simp) (by simpa)]
  simp [div_re, normSq_apply]; field_simp

theorem exists_kernel : ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ k 0 = 1 ∧ (∀ ξ : ℝ, (k (ξ * I)).im = 0) ∧
    (Integrable fun ξ : ℝ => k (ξ * I)) ∧ ∀ s : ℂ, 0 ≤ s.re → ‖k s‖ ≤ rexp s.re := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have d : ContDiff ℝ ∞ fun x => (b.normed volume x : ℂ) := ofRealCLM.contDiff.comp b.contDiff_normed
  have c : HasCompactSupport fun x => (b.normed volume x : ℂ) := b.hasCompactSupport_normed.comp_left ofReal_zero
  refine ⟨_, differentiable_lap (fast d.continuous c), by simp [lap, integral_complex_ofReal, b.integral_normed], fun ξ => ?_,
    by simpa [transform_eq] using (integrable_transform d c).mul_const (2 * π : ℂ), fun s p => ?_⟩
  · rw [← conj_eq_iff_im, lap, ← integral_conj, ← integral_neg_eq_self]
    simp [← exp_conj, b.normed_neg]
  refine (norm_integral_le_of_norm_le ((b.integrable_normed (μ := volume)).const_mul (rexp s.re)) (.of_forall fun x => ?_)).trans_eq
    (by simp [integral_const_mul, b.integral_normed])
  by_cases z : b.normed volume x = 0
  · simp [z]
  have : |x| < 1 := by simpa using b.support_normed_eq.le z
  have n := b.nonneg_normed (μ := volume) x
  rw [norm_mul, Complex.norm_of_nonneg n, norm_exp, re_mul_ofReal]
  grw [le_of_abs_le this.le, mul_one]

theorem shear {k p : ℝ → ℝ} (i : Integrable k) (j : Integrable p) :
    Integrable (fun z : ℝ × ℝ => k z.2 * p (z.1 + z.2)) (volume.prod volume) ∧ ∫ t, ∫ ξ, k ξ * p (t + ξ) = (∫ ξ, k ξ) * ∫ t, p t := by
  have : Integrable (fun z : ℝ × ℝ => k z.2 * p (z.1 + z.2)) (volume.prod volume) :=
    (measurePreserving_add_prod volume volume).integrable_comp_of_integrable (i.mul_prod j).swap
  refine ⟨this, ?_⟩
  rw [integral_integral_swap this]
  simp only [integral_const_mul, integral_add_right_eq_self p, integral_mul_const]

def wt (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

theorem wt_pos (t) : 0 < wt t := by unfold wt; positivity

theorem wt_le (t) : wt t ≤ 1 := inv_le_one_of_one_le₀ (by simp [sq_nonneg])

theorem integrable_wt : Integrable wt := integrable_inv_one_add_sq

theorem integral_wt : ∫ t, wt t = π := integral_univ_inv_one_add_sq

structure Decays (σ : ℝ) (G : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ G {s | -(1 / 2) < s.re}
  le : ∃ C ≥ 0, ∀ s : ℂ, s.re ∈ Icc 0 σ → ‖G s‖ ≤ C * wt s.im

theorem Decays.integrable (h : Decays σ G) (p : 0 ≤ σ) : Integrable fun t : ℝ => ‖G (t * I)‖ ^ 2 := by
  obtain ⟨d, C, _, l⟩ := h
  have : Continuous fun t : ℝ => G (t * I) := d.continuousOn.comp_continuous (by fun_prop) (by simp)
  refine (integrable_wt.const_mul (C ^ 2)).mono' (this.norm.pow 2).aestronglyMeasurable (.of_forall fun t => ?_)
  grw [norm_pow, norm_norm, l _ (by simpa), mul_pow, pow_le_of_le_one (wt_pos _).le (wt_le _) two_ne_zero]; simp

theorem pointwise {Λ P k : ℂ → ℂ} {x y R N t : ℝ} {m : ℝ → ℝ} (o : 1 ≤ σ) (r : 0 ≤ R) (a : Decays σ Λ) (b : Decays σ P) (d : Differentiable ℂ k)
    (z : k 0 = 1) (e : ∀ ξ : ℝ, (k (ξ * I)).im = 0) (g : ∀ s : ℂ, 0 ≤ s.re → ‖k s‖ ≤ rexp (R * s.re))
    (i : Integrable fun ξ : ℝ => ‖k (ξ * I)‖ * m ξ)
    (left : ∀ ξ : ℝ, |(conj (Λ (t * I)) * Λ (t * I + ξ * I) * cexp (ξ * I * y)).im| + ‖Λ (t * I)‖ * ‖P (t * I + ξ * I)‖ * (|ξ| * |y - x|) ≤ |ξ| * m ξ)
    (right : ∀ s : ℂ, s.re = σ → rexp (R * σ) * (‖Λ (t * I)‖ * (‖Λ s - P s‖ * rexp (σ * y) + ‖P s‖ * rexp (σ * x))) ≤ N * wt s.im) :
    π * ‖Λ (t * I)‖ ^ 2 ≤ (∫ ξ : ℝ, ‖k (ξ * I)‖ * m ξ) + N * π := by
  obtain ⟨da, A, _, a⟩ := a
  obtain ⟨db, B, _, b⟩ := b
  let G (s : ℂ) := k s * (conj (Λ (t * I)) * ((Λ (t * I + s) - P (t * I + s)) * cexp (s * y) + P (t * I + s) * cexp (s * x)))
  have le (s : ℂ) (p : 0 ≤ s.re) : ‖G s‖ ≤
      rexp (R * s.re) * (‖Λ (t * I)‖ * (‖Λ (t * I + s) - P (t * I + s)‖ * rexp (s.re * y) + ‖P (t * I + s)‖ * rexp (s.re * x))) := by
    simp only [G, norm_mul]; grw [g s p, norm_add_le]; simp [norm_exp]
  have sh {f : ℂ → ℂ} (d : DifferentiableOn ℂ f {s | -(1 / 2) < s.re}) : DifferentiableOn ℂ (fun s => f (t * I + s)) {s | -(1 / 2) < s.re} :=
    d.comp (by fun_prop) fun s h => by simpa using h
  have := hilbert (G := G) o (d.differentiableOn.mul (((((sh da).sub (sh db)).mul (by fun_prop)).add ((sh db).mul (by fun_prop))).const_mul _))
    (C := rexp (R * σ) * (‖Λ (t * I)‖ * ((A + B) * rexp (σ * |y|) + B * rexp (σ * |x|))) * (σ + 2 + |t|)) (fun s h => ?_)
    (x := ‖Λ (t * I)‖ ^ 2) (by simp [G, z, conj_mul']) i ((integrable_wt.comp_add_left t).const_mul N) (fun ξ => ?_)
    fun ξ => (le _ (by simp; linarith)).trans (by simpa using right (t * I + (σ + ξ * I)) (by simp))
  · rwa [integral_const_mul, integral_add_left_eq_self wt, integral_wt] at this
  · have u (y : ℝ) : s.re * y ≤ σ * |y| := (mul_le_mul_of_nonneg_left (le_abs_self y) h.1).trans (by grw [h.2])
    have := wt_pos (t * I + s).im
    have v : wt (t * I + s).im * ‖s + 1‖ ≤ σ + 2 + |t| := by
      grw [norm_le_abs_re_add_abs_im, wt, inv_mul_le_iff₀ (by positivity)]
      have := abs_sub (t + s.im) t
      simp [abs_of_nonneg (show 0 ≤ s.re + 1 by linarith [h.1])] at this ⊢
      nlinarith [h.2, sq_abs (t + s.im), sq_nonneg (|t + s.im| - 1), abs_nonneg t, sq_nonneg (t + s.im)]
    grw [norm_mul, le s h.1, norm_sub_le, a (t * I + s) (by simpa using h), b (t * I + s) (by simpa using h), u, u, h.2, ← v]
    apply le_of_eq; ring
  · have u : G (ξ * I) = k (ξ * I) * (conj (Λ (t * I)) * Λ (t * I + ξ * I) * cexp (ξ * I * y) -
        conj (Λ (t * I)) * P (t * I + ξ * I) * cexp (ξ * I * x) * (cexp (I * (ξ * (y - x) : ℝ)) - 1)) := by
      simp only [G]
      rw [show cexp (ξ * I * y) = cexp (ξ * I * x) * cexp (I * (ξ * (y - x) : ℝ)) by rw [← Complex.exp_add]; push_cast; ring_nf]; ring
    grw [u, mul_im, e, zero_mul, add_zero, abs_mul, abs_re_le_norm, mul_left_comm |ξ|, ← left, sub_im, abs_sub]
    gcongr _ * (_ + ?_)
    grw [abs_im_le_norm, norm_mul, Real.norm_exp_I_mul_ofReal_sub_one_le]; simp [norm_exp]

theorem exists_core : ∃ η > (0 : ℝ), ∀ Y E : ℝ, ∃ C > (0 : ℝ), ∀ (Λ P : ℂ → ℂ) (σ R x y : ℝ), 1 ≤ σ → 0 < R → Decays σ Λ → Decays σ P → |y - x| ≤ R * Y →
    (∀ t ξ : ℝ, |(conj (Λ (t * I)) * Λ (t * I + ξ * I) * cexp (ξ * I * y)).im| ≤
      |ξ| * R * (η * (‖Λ (t * I)‖ ^ 2 + ‖Λ (t * I + ξ * I)‖ ^ 2) + E * (wt t + wt (t + ξ)))) →
    (∀ (t : ℝ) (s : ℂ), s.re = σ → rexp (R * σ) * (‖Λ (t * I)‖ * (‖Λ s - P s‖ * rexp (σ * y) + ‖P s‖ * rexp (σ * x))) ≤ E * wt t * wt s.im) →
      ∫ t : ℝ, ‖Λ (t * I)‖ ^ 2 ≤ C * (1 + ∫ t : ℝ, ‖P (t * I)‖ ^ 2) := by
  obtain ⟨k, d, z, e, i, g⟩ := exists_kernel
  set K := ∫ ξ : ℝ, ‖k (ξ * I)‖
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt one_pos (4 * K)
  refine ⟨η, pos, fun Y E => ?_⟩
  obtain ⟨C, c₀, c₁, c₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (E * π * (2 * K + π))).and (eventually_ge_atTop (2 * K * η * (Y / η) ^ 2)))).exists
  refine ⟨C, c₀, fun Λ P σ R x y o r a b near left right => ?_⟩
  have ia := a.integrable (by linarith)
  have ib := b.integrable (by linarith)
  let p (t : ℝ) := R * (2 * η * ‖Λ (t * I)‖ ^ 2 + E * wt t + η * (Y / η) ^ 2 * ‖P (t * I)‖ ^ 2)
  have i₁ := (ia.const_mul (2 * η)).fun_add (integrable_wt.const_mul E)
  have ip : Integrable p := (i₁.add (ib.const_mul _)).const_mul R
  have ik : Integrable fun ξ : ℝ => ‖k (R * (ξ * I))‖ := by simpa [mul_assoc] using i.norm.comp_mul_left' r.ne'
  have ek : ∫ ξ : ℝ, ‖k (R * (ξ * I))‖ = R⁻¹ * K := by
    simpa [mul_assoc, abs_of_pos r] using Measure.integral_comp_mul_left (fun ξ : ℝ => ‖k (ξ * I)‖) R
  obtain ⟨j, f⟩ := shear ik ip
  have i₂ := (ip.const_mul (R⁻¹ * K)).fun_add j.integral_prod_left
  have i₃ := (integrable_wt.const_mul E).mul_const π
  have main := integral_mono_ae (ia.const_mul π) (i₂.fun_add i₃) <| j.prod_right_ae.mono fun t j => by
    dsimp only at j ⊢
    rw [← ek, ← integral_mul_const, ← integral_add (ik.mul_const _) j]
    simp only [← mul_add]
    refine pointwise (k := fun s => k (R * s)) o r.le a b (d.comp (by fun_prop)) (by simpa) (fun ξ => by simpa [mul_assoc] using e (R * ξ))
      (fun s h => by simpa using g (R * s) (by simp; positivity)) (by simpa only [mul_add] using (ik.mul_const (p t)).fun_add j) (fun ξ => ?_) (right t)
    grw [left, near]
    simp only [p, ofReal_add, add_mul (t : ℂ)]
    obtain ⟨Y, rfl⟩ : ∃ Y', Y = Y' * η := ⟨Y / η, by field_simp⟩
    rw [mul_div_cancel_right₀ _ pos.ne']
    have : 0 ≤ |ξ| * R * η * (‖Λ (t * I + ξ * I)‖ ^ 2 + Y ^ 2 * ‖P (t * I)‖ ^ 2 + (‖Λ (t * I)‖ - Y * ‖P (t * I + ξ * I)‖ / 2) ^ 2 +
      3 / 4 * (Y * ‖P (t * I + ξ * I)‖) ^ 2) := by positivity
    linear_combination this
  rw [integral_add i₂ i₃, integral_add (ip.const_mul _) j.integral_prod_left, f, ek] at main
  simp only [integral_const_mul, integral_mul_const, p, integral_add i₁ (ib.const_mul _), integral_add (ia.const_mul _) (integrable_wt.const_mul E),
    integral_wt, mul_mul_mul_comm R⁻¹, inv_mul_cancel₀ r.ne'] at main
  have u : 0 ≤ ∫ t : ℝ, ‖Λ (t * I)‖ ^ 2 := by positivity
  have v : 0 ≤ ∫ t : ℝ, ‖P (t * I)‖ ^ 2 := by positivity
  linear_combination main + mul_le_mul_of_nonneg_right small.le u + mul_le_mul_of_nonneg_right two_le_pi u + mul_le_mul_of_nonneg_right c₂ v + c₁

end SteinbergRankThree.Analysis.Second

import Gln.GaussianModel.SteinbergForms.Descent.Shadows.TestSequences
import Gln.GaussianModel.SteinbergForms.Descent.Angles.NarrowObjects

noncomputable section
namespace SteinbergForms.Descent.Shadow.Bump
open SteinbergRankThree.Picard.Slices Angle Filter Topology Real Set MeasureTheory

variable {f : ℝ → ℝ} {B η t : ℝ}

theorem hasSum (i : Integrable f) (a : ℝ) : HasSum (fun n : ℤ => ∫ t in a..a + π, f (t + n * π)) (∫ t, f t) := by
  have := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul a π) i.integrableOn
  rw [iUnion_Ioc_add_zsmul pi_pos, Measure.restrict_univ] at this
  refine this.congr_fun fun n => ?_
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith [pi_pos])]; simp; ring_nf

theorem integral_le (i : Integrable f) (h : ∀ t (F : Finset ℤ), ∑ n ∈ F, f (t + n * π) ≤ B) : ∫ t, f t ≤ π * B := hasSum_le_of_sum_le (hasSum i 0) fun F => by
  rw [← intervalIntegral.integral_finsetSum fun _ _ => (i.comp_add_right _).intervalIntegrable]
  simpa using intervalIntegral.integral_mono pi_pos.le (integrable_finsetSum F fun n _ => i.comp_add_right (n * π)).intervalIntegrable intervalIntegrable_const (h · F)

theorem exists_le (i : Integrable f) (z : ∀ t, 0 ≤ f t) (F : Finset ℤ) (a : ℝ) (p : 0 < η) (l : η ≤ π) :
    ∃ t ∈ Ioc a (a + η), ∑ n ∈ F, f (t + n * π) ≤ η⁻¹ * ∫ t, f t := by
  have k := integrable_finsetSum F fun n _ => i.comp_add_right (n * π)
  obtain ⟨t, m, h⟩ := exists_le_setAverage (s := Ioc a (a + η)) (by simpa) (by simp) k.integrableOn
  refine ⟨t, m, h.trans ?_⟩
  rw [setAverage_eq, volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, ← intervalIntegral.integral_of_le (by linarith)]
  gcongr _ * ?_
  refine (intervalIntegral.integral_mono_interval (d := a + π) le_rfl (by linarith) (by linarith) (.of_forall fun _ => Finset.sum_nonneg fun _ _ => z _) k.intervalIntegrable).trans ?_
  rw [intervalIntegral.integral_finsetSum fun _ _ => (i.comp_add_right _).intervalIntegrable]
  exact sum_le_hasSum F (fun _ _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => z _) (hasSum i a)

theorem tail (i : Integrable f) (z : ∀ t, 0 ≤ f t) (h : ∀ {a b c}, a ≤ b → b ≤ c → c ≤ a + π → sin (c - a) * f b ≤ sin (c - b) * f a + sin (b - a) * f c)
    (p : 0 < η) (l : η ≤ 1 / 2) {θ} (o : θ ≤ t) (F : Finset ℤ) (m : ∀ n ∈ F, 0 ≤ n) :
    sin (1 / 2) * ∑ n ∈ F, f (t + n * π) ≤ η * (2 * ∫ t, f t) + η⁻¹ * ∫ t in Ioi θ, f t := by
  have := pi_gt_three
  obtain ⟨a, ⟨a₁, a₂⟩, x⟩ := exists_le i z F (t - 1) one_half_pos (by linarith)
  obtain ⟨c, ⟨c₁, c₂⟩, y⟩ := exists_le (i.indicator (measurableSet_Ioi (a := θ))) (indicator_nonneg fun _ _ => z _) F t p (by linarith)
  rw [integral_indicator measurableSet_Ioi, Finset.sum_congr rfl fun (n : ℤ) (k : n ∈ F) => indicator_of_mem (s := Ioi θ)
    (lt_add_of_lt_of_nonneg (o.trans_lt c₁) (by have := m n k; positivity) : c + n * π ∈ Ioi θ) f] at y
  have s := F.sum_le_sum fun n _ => h (a := a + n * π) (b := t + n * π) (c := c + n * π) (by linarith) (by linarith) (by linarith)
  simp only [add_sub_add_right_eq_sub, Finset.sum_add_distrib, ← Finset.mul_sum] at s
  have n (t) : 0 ≤ ∑ n ∈ F, f (t + n * π) := Finset.sum_nonneg fun _ _ => z _
  have u := mul_le_mul_of_nonneg_right (sin_le_sin_of_le_of_le_pi_div_two (x := 1 / 2) (y := c - a) (by linarith) (by linarith) (by linarith)) (n t)
  have v := mul_le_mul (b := η) ((sin_le (sub_pos.2 c₁).le).trans (by linarith)) x (n a) p.le
  have w := mul_le_mul (sin_le_one (t - a)) y (n c) zero_le_one
  linarith

variable {C : Type*} [Triangles C] (σ : Angles C) {δ : ℝ}

theorem exists_others (p : 0 < δ) : ∃ M, ∀ θ E, ∀ t ∈ Icc (θ - π) θ, ∀ F : Finset ℤ, 0 ∉ F → ∑ n ∈ F, σ.h (t + n * π) E ≤ δ * σ.mass E + M * dev σ θ E := by
  have s : 0 < sin (1 / 2) := sin_pos_of_pos_of_le_one one_half_pos (by norm_num)
  obtain ⟨η, e, l⟩ := exists_between (lt_min one_half_pos (show 0 < sin (1 / 2) * δ / 8 by positivity))
  rw [lt_min_iff] at l
  refine ⟨η⁻¹ / sin (1 / 2), fun θ E t ⟨x, y⟩ F z => le_of_mul_le_mul_left ?_ s⟩
  have a := tail (σ.integrable_h E) (σ.h_nonneg · E) (σ.convex_h E) e l.1.le (t := t + π) (θ := θ) (by linarith) ({n ∈ F | 0 < n}.image (· - 1)) (by grind)
  have b := tail (σ.integrable_h E).comp_neg (fun _ => σ.h_nonneg _ E) (fun {a b c} _ _ _ => by
    simpa only [neg_sub_neg, add_comm] using σ.convex_h E (a := -c) (b := -b) (c := -a) (by linarith) (by linarith) (by linarith))
    e l.1.le (t := π - t) (θ := π - θ) (by linarith) ({n ∈ F | ¬0 < n}.image (-1 - ·)) (by grind)
  rw [Finset.sum_image (by simp [InjOn])] at a b
  rw [integral_comp_neg_Ioi _ (σ.h · E), integral_neg_eq_self (σ.h · E), neg_sub, integral_Iic_eq_integral_Iio] at b
  simp only [show ∀ n : ℤ, t + π + (n - 1 : ℤ) * π = t + n * π by intro; push_cast; ring,
    show ∀ n : ℤ, -(π - t + (-1 - n : ℤ) * π) = t + n * π by intro; push_cast; ring] at a b
  have := mul_le_mul_of_nonneg_right l.2.le (σ.mass_nonneg E)
  rw [← F.sum_filter_add_sum_filter_not (0 < ·), mul_add _ (δ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ s.ne']
  unfold dev Angles.above Angles.below Angles.mass at *; linarith

theorem exists_near (p : 0 < δ) : ∃ M, ∀ θ E t (F : Finset ℤ),
    ∑ n ∈ F, |σ.h (t + n * π) E - σ.mass E * bump (θ - (t + n * π))| ≤ δ * σ.mass E + M * dev σ θ E := by
  obtain ⟨M, a⟩ := exists_others σ (div_pos p three_pos)
  obtain ⟨N, -, b⟩ := exists_norm_sub_le σ (div_pos p three_pos)
  refine ⟨2 * M + N, fun θ E t F => ?_⟩
  wlog m : θ - t ∈ Ico 0 π generalizing t F
  · refine le_trans ?_ (this (t + ⌊(θ - t) / π⌋ * π) (F.image (· - ⌊(θ - t) / π⌋))
      (by rw [← sub_sub]; exact ⟨Int.sub_floor_div_mul_nonneg _ pi_pos, Int.sub_floor_div_mul_lt _ pi_pos⟩))
    rw [Finset.sum_image (by simp [InjOn])]; simp [sub_mul]
  replace a := a θ E t ⟨by linarith [m.2], by linarith [m.1]⟩
  have k (n : ℕ) : |σ.h t E - (-1) ^ n * (σ.χ (t - n * π) E + σ.χ (t + n * π + π) E)| ≤ ∑ i ∈ (Finset.Icc (-n : ℤ) n).erase 0, σ.h (t + i * π) E := by
    induction n with
    | zero => simp [Angles.h]
    | succ n H =>
      rw [show (Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ)).erase 0 = insert (n + 1 : ℤ) (insert (-(n + 1 : ℤ)) ((Finset.Icc (-n : ℤ) n).erase 0)) by ext; simp; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have x := σ.h_nonneg (t + (n + 1 : ℤ) * π) E; have y := σ.h_nonneg (t + (-(n + 1) : ℤ) * π) E
      grw [← H]; clear * - x y
      rcases neg_one_pow_eq_or ℝ n with e | e <;> simp only [pow_succ, e, Angles.h] at * <;> push_cast at * <;> ring_nf at * <;> grind
  have l := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const two_pi_pos
  obtain ⟨n, x, y⟩ := (((tendsto_atBot_add_const_left _ t (tendsto_neg_atTop_atBot.comp l)).eventually (σ.χ_atBot E)).and
    ((tendsto_atTop_add_const_right _ π (tendsto_atTop_add_const_left _ t l)).eventually (σ.χ_atTop E))).exists
  have k := (k (2 * n)).trans (a _ (by simp))
  rw [Function.comp, ← sub_eq_add_neg] at x
  rw [show (2 * n : ℕ) * π = n * (2 * π) by push_cast; ring, x, y] at k
  have c := ((Complex.abs_im_le_norm (seen (t - θ) * (seen θ * σ.Z E - σ.mass E))).trans (by simp)).trans (b θ E)
  have e : (seen (t - θ) * (seen θ * σ.Z E - σ.mass E)).im = -(sin t * (σ.Z E).re) + cos t * (σ.Z E).im - σ.mass E * sin (θ - t) := by
    simp [seen, sin_sub, cos_sub]; linear_combination (cos t * (σ.Z E).im - sin t * (σ.Z E).re) * sin_sq_add_cos_sq θ
  refine (Finset.sum_le_sum_of_subset_of_nonneg (F.insert_erase_subset 0) (by simp)).trans ?_
  rw [Finset.sum_insert (by simp), Finset.sum_congr rfl (g := fun n : ℤ => σ.h (t + n * π) E) fun n z => by
    rw [bump, ite_eq_right fun h => ?_]; · simp [σ.h_nonneg]
    obtain z | z : n ≤ -1 ∨ 1 ≤ n := by have := Finset.ne_of_mem_erase z; omega
    all_goals rify at z; nlinarith [m.1, m.2, h.1, h.2]]
  have := a (F.erase 0) (by simp)
  rw [e] at c; simp at k
  simp only [Int.cast_zero, zero_mul, add_zero, bump, m, ite_true]
  linarith [(abs_sub_le _ _ _).trans (add_le_add k c)]

end SteinbergForms.Descent.Shadow.Bump

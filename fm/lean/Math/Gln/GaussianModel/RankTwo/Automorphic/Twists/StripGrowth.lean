import Gln.GaussianModel.Foundations.Hecke.LFunctions.ExponentialGrowth

namespace Automorphic.Twists
open Complex Set Filter Topology GaussianFoundations.HeckeCharacters₂ ComplexConjugate
variable {f g : ℂ → ℂ} {a b a' b' : ℝ}

theorem one_add_abs_le (x y : ℝ) : 1 + |x + y| ≤ (1 + |x|) * (1 + |y|) := by nlinarith [abs_add_le x y, abs_nonneg x, abs_nonneg y]

theorem height_le {B : ℝ} (h : 1 ≤ B) (T t : ℝ) : 1 + |T + B * t| ≤ (B + |T|) * (1 + |t|) := by
  grw [abs_add_le, abs_mul, abs_of_nonneg (zero_le_one.trans h)]; nlinarith [abs_nonneg T, abs_nonneg t]

theorem norm_le_height {s : ℂ} (m : s.re ∈ Icc a b) : 1 + ‖s‖ ≤ (1 + (|a| + |b|)) * (1 + |s.im|) := by
  nlinarith [norm_le_abs_re_add_abs_im s, (abs_le_max_abs_abs m.1 m.2).trans (max_le_add_of_nonneg (abs_nonneg a) (abs_nonneg b)),
    abs_nonneg s.im, abs_nonneg s.re]

theorem differentiableOn_mirror {S : Set ℂ} (h : ∀ s ∈ S, DifferentiableAt ℂ f (1 - conj s)) : DifferentiableOn ℂ (fun s => conj (f (1 - conj s))) S := fun s m =>
  ((differentiableAt_conj_conj_iff (f := fun s => f (1 - s))).2 ((h s m).comp _ (differentiableAt_id.const_sub 1))).differentiableWithinAt

structure Slow (f : ℂ → ℂ) (a b : ℝ) : Prop where
  differentiable : DifferentiableOn ℂ f (re ⁻¹' Icc a b)
  bound : ∃ M ≥ 0, ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b → ‖f s‖ ≤ M * (1 + |s.im|) ^ k

structure Tame (f : ℂ → ℂ) (a b : ℝ) : Prop where
  differentiable : DifferentiableOn ℂ f (re ⁻¹' Icc a b)
  bound : ∃ C, ∀ s : ℂ, s.re ∈ Icc a b → ‖f s‖ ≤ Real.exp (C * (1 + |s.im|) ^ 2)

namespace Slow

theorem mono (h : Slow f a b) (l : a ≤ a') (u : b' ≤ b) : Slow f a' b' := let ⟨d, M, p, k, e⟩ := h
  ⟨d.mono fun _ m => Icc_subset_Icc l u m, M, p, k, fun s m => e s (Icc_subset_Icc l u m)⟩

theorem mul (h : Slow f a b) (k : Slow g a b) : Slow (fun s => f s * g s) a b := by
  obtain ⟨d, M, _, i, e⟩ := h; obtain ⟨d', N, _, j, e'⟩ := k
  exact ⟨d.mul d', M * N, by positivity, i + j, fun s m => (norm_mul_le_of_le (e s m) (e' s m)).trans_eq (by ring)⟩

theorem sum {ι} (S : Finset ι) (c : ι → ℂ) (l : ι → ℝ) : Slow (fun s => ∑ i ∈ S, c i * exp (-s * l i)) a b := by
  obtain ⟨M, h⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image (f := fun x => ∑ i ∈ S, ‖c i‖ * Real.exp (-(x * l i))) (by fun_prop)
  refine ⟨by fun_prop, |M|, abs_nonneg _, 0, fun s m => (norm_sum_le _ _).trans ?_⟩
  simpa [norm_exp] using (h ⟨_, m, rfl⟩).trans (le_abs_self M)

theorem comp {B : ℝ} (h : Slow f a b) (p : 1 ≤ B) (z : ℂ) (l : a ≤ z.re + B * a') (u : z.re + B * b' ≤ b) : Slow (fun w => f (z + B * w)) a' b' := by
  obtain ⟨d, M, _, k, e⟩ := h
  have mem (w : ℂ) (m : w.re ∈ Icc a' b') : (z + B * w).re ∈ Icc a b := by simp; constructor <;> nlinarith [m.1, m.2]
  refine ⟨d.comp (by fun_prop) mem, M * (B + |z.im|) ^ k, by positivity, k, fun w m => ?_⟩
  grw [e _ (mem w m), add_im, im_ofReal_mul, height_le p, mul_pow, mul_assoc]

end Slow

namespace Tame

theorem mul (h : Tame f a b) (k : Tame g a b) : Tame (fun s => f s * g s) a b := by
  obtain ⟨d, M, e⟩ := h; obtain ⟨d', N, e'⟩ := k
  exact ⟨d.mul d', M + N, fun s m => (norm_mul_le_of_le (e s m) (e' s m)).trans_eq (by rw [add_mul, Real.exp_add])⟩

theorem prod {ι} (S : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Tame (f i) a b) : Tame (fun s => ∏ i ∈ S, f i s) a b := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨by simp, 0, by simp⟩
  | cons i S _ ih => simpa only [Finset.prod_cons] using (h i).mul ih

theorem of_le (d : DifferentiableOn ℂ f (re ⁻¹' Icc a b)) (M C : ℝ) (h : ∀ s : ℂ, s.re ∈ Icc a b → ‖f s‖ ≤ M * Real.exp (C * (1 + ‖s‖) ^ 2)) : Tame f a b := by
  refine ⟨d, |M| + |C| * (1 + (|a| + |b|)) ^ 2, fun s m => (h s m).trans ?_⟩
  rw [add_mul |M|, Real.exp_add, mul_assoc, ← mul_pow]
  gcongr
  · grw [← Real.add_one_le_exp, ← one_le_pow₀ (by simp : 1 ≤ 1 + |s.im|)]; linarith [le_abs_self M]
  exacts [le_abs_self C, norm_le_height m]

theorem of_mild (h : Mild f) : Tame f a b := by
  obtain ⟨C, _, e⟩ := h.bound (max |a| |b|)
  refine of_le h.entire.differentiableOn 1 C fun s m => ?_
  grw [e s (abs_le_max_abs_abs m.1 m.2), one_mul, ← le_self_pow₀ (by simp) two_ne_zero]

theorem phragmen (h : Tame f a b) (lt : a < b) {M : ℝ} {k : ℕ} (p : 0 ≤ M) (e : ∀ s : ℂ, s.re = a ∨ s.re = b → ‖f s‖ ≤ M * (1 + |s.im|) ^ k)
    (s : ℂ) (m : s.re ∈ Icc a b) : ‖f s‖ ≤ M * (2 * (1 + (b - a))) ^ k * (1 + |s.im|) ^ k := by
  obtain ⟨d, C, c⟩ := h
  have one {s : ℂ} (l : a ≤ s.re) : 1 ≤ ‖s - a + 1‖ := (re_le_norm _).trans' (by simpa)
  have pos {s : ℂ} (l : a ≤ s.re) : 0 < ‖s - a + 1‖ ^ k := pow_pos (one_pos.trans_le (one l)) k
  have edge (s : ℂ) (o : s.re = a ∨ s.re = b) : ‖f s / (s - a + 1) ^ k‖ ≤ M * 2 ^ k := by
    have l : a ≤ s.re := by rcases o with o | o <;> linarith
    have : 1 + |s.im| ≤ 2 * ‖s - a + 1‖ := by linarith [one l, show |s.im| ≤ ‖s - a + 1‖ by simpa using abs_im_le_norm (s - a + 1)]
    grw [norm_div, norm_pow, div_le_iff₀ (pos l), e s o, this, mul_pow, mul_assoc]
  have := PhragmenLindelof.vertical_strip (f := fun s => f s / (s - a + 1) ^ k) (DifferentiableOn.diffContOnCl ?_) ⟨Real.pi / (b - a) / 2, ?_⟩
    (fun s o => edge s (.inl o)) (fun s o => edge s (.inr o)) m.1 m.2
  · have le : ‖s - a + 1‖ ≤ (1 + (b - a)) * (1 + |s.im|) := (norm_le_abs_re_add_abs_im _).trans <| by
      simp; rw [abs_of_nonneg (by linarith [m.1])]; nlinarith [m.2, abs_nonneg s.im]
    rw [norm_div, norm_pow, div_le_iff₀ (pos m.1)] at this
    grw [this, le]; simp only [mul_pow, mul_assoc]; rfl
  · rw [closure_preimage_re, closure_Ioo lt.ne]
    exact d.div (by fun_prop) fun s m => norm_pos_iff.1 (by simpa using pos m.1)
  have r := div_pos Real.pi_pos (sub_pos.2 lt)
  have o := ((tendsto_exp_mul_div_rpow_atTop 2 _ (half_pos r)).eventually_ge_atTop (|C| * 2 ^ 2)).and (eventually_ge_atTop 1)
  refine ⟨half_lt_self r, 1, .of_bound' (eventually_inf_principal.2 ((o.comap _).mono fun s ⟨u, v⟩ m => ?_))⟩
  simp only [Function.comp, Real.rpow_two] at u v
  rw [le_div_iff₀ (by positivity)] at u
  grw [norm_div, norm_pow, ← one m.1.le, one_pow, div_one, c s (Ioo_subset_Icc_self m), ← Real.le_norm_self, one_mul, ← u, mul_assoc, ← mul_pow]
  gcongr; exacts [le_abs_self C, by linarith]

theorem slow (h : Tame f a b) (lt : a < b) {M : ℝ} {k : ℕ} (p : 0 ≤ M) (e : ∀ s : ℂ, s.re = a ∨ s.re = b → ‖f s‖ ≤ M * (1 + |s.im|) ^ k) : Slow f a b :=
  ⟨h.differentiable, _, by have := sub_pos.2 lt; positivity, k, h.phragmen lt p e⟩

end Tame
end Automorphic.Twists

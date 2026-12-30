import Mathlib

namespace Maass.Automorphic.Decay
open Filter Topology MeasureTheory Set Function
variable {f g : ℝ → ℝ} {c d T : ℝ}

def HasMean (f : ℝ → ℝ) (c : ℝ) : Prop := ∃ P : ℝ → ℝ, (∀ x, HasDerivAt P (f x) x) ∧ ∃ B, ∀ x, |P x - c * x| ≤ B

theorem hasMean_of_periodic (k : Continuous f) (p : Periodic f T) (z : T ≠ 0) : HasMean f ((∫ x in 0..T, f x) / T) := by
  have d x := (k.integral_hasStrictDerivAt 0 x).hasDerivAt
  have q : Periodic (fun t => (∫ x in 0..t, f x) - (∫ x in 0..T, f x) / T * t) T := fun t => by
    simp only [p.intervalIntegral_add_eq_add 0 t k.intervalIntegrable, zero_add]; field_simp; ring
  obtain ⟨B, b⟩ := (q.isBounded_of_continuous z
    ((continuous_iff_continuousAt.2 fun x => (d x).continuousAt).sub (by fun_prop))).exists_norm_le
  exact ⟨_, d, B, fun x => b _ ⟨x, rfl⟩⟩

namespace HasMean

theorem abs_le (h : HasMean f c) {C} (b : ∀ x, |f x| ≤ C) : |c| ≤ C := by
  obtain ⟨P, d, B, h⟩ := h
  by_contra! l
  obtain ⟨n, a⟩ := exists_nat_gt (2 * B / (|c| - C))
  rw [div_lt_iff₀ (by linarith)] at a
  have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) (fun x _ => b x)
    (mem_univ 0) (mem_univ (n : ℝ))
  simp only [Real.norm_eq_abs, sub_zero, Nat.abs_cast] at k
  obtain e | e := abs_choice c <;> rw [e] at a <;> linarith [_root_.abs_le.1 (h 0), _root_.abs_le.1 (h n), _root_.abs_le.1 k]

theorem add (h : HasMean f c) (k : HasMean g d) : HasMean (fun x => f x + g x) (c + d) := by
  obtain ⟨P, p, B, h⟩ := h
  obtain ⟨Q, q, C, k⟩ := k
  exact ⟨fun x => P x + Q x, fun x => (p x).add (q x), B + C, fun x => by have := h x; have := k x; grind⟩

theorem neg (h : HasMean f c) : HasMean (fun x => -f x) (-c) := by
  obtain ⟨P, p, B, h⟩ := h
  exact ⟨fun x => -P x, fun x => (p x).neg, B, fun x => by have := h x; grind⟩

theorem unique (h : HasMean f c) (k : HasMean g d) (e : ∀ x, f x = g x) : c = d :=
  add_neg_eq_zero.1 (abs_nonpos_iff.1 ((h.add k.neg).abs_le (by simp [e])))

theorem zero : HasMean (fun _ => 0) 0 := ⟨fun _ => 0, fun x => hasDerivAt_const x 0, 0, by simp⟩

theorem sum {ι : Type} {f : ι → ℝ → ℝ} {c : ι → ℝ} (h : ∀ i, HasMean (f i) (c i)) (s : Finset ι) :
    HasMean (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => simpa only [Finset.sum_cons] using (h i).add k

theorem comp (h : HasMean f c) {a : ℝ} (z : a ≠ 0) (b : ℝ) : HasMean (fun x => f (a * x + b)) c := by
  obtain ⟨P, p, B, h⟩ := h
  refine ⟨fun x => P (a * x + b) / a, fun x => ?_, (B + |c * b|) / |a|, fun x => ?_⟩
  · simpa [z] using ((p _).comp x (((hasDerivAt_id x).const_mul a).add_const b)).div_const a
  · rw [div_sub' z, abs_div]; gcongr; have := h (a * x + b); grind

end HasMean

theorem exists_zero (k : Continuous f) (z : 0 < T) (h : ∫ x in 0..T, f x = 0) : ∃ t ∈ Icc 0 T, f t = 0 := by
  have d x := (k.integral_hasStrictDerivAt 0 x).hasDerivAt
  obtain ⟨t, m, e⟩ := exists_hasDerivAt_eq_zero z (fun x _ => (d x).continuousAt.continuousWithinAt) (by simp [h]) fun x _ => d x
  exact ⟨t, Ioo_subset_Icc_self m, e⟩

theorem abs_le_derivative (n : ℕ) {f : ℕ → ℝ → ℝ} {B : ℝ} (z : 0 < T) (d : ∀ n t, HasDerivAt (f n) (f (n + 1) t) t)
    (p : Periodic (f 0) T) (e : ∃ t ∈ Icc 0 T, f 0 t = 0) (b : ∀ t ∈ Icc 0 T, |f n t| ≤ B) : ∀ t ∈ Icc 0 T, |f 0 t| ≤ B * T ^ n := by
  induction n generalizing f with
  | zero => simpa using b
  | succ n ih =>
    obtain ⟨r, m, q⟩ := exists_hasDerivAt_eq_zero z (fun x _ => (d 0 x).continuousAt.continuousWithinAt) p.eq.symm fun x _ => d 0 x
    have k := ih (f := fun n => f (n + 1)) (fun n => d _)
      (fun t => ((d 0 (t + T)).comp_add_const t T).unique (by rw [p.funext]; exact d 0 t)) ⟨r, Ioo_subset_Icc_self m, q⟩ b
    obtain ⟨s, u, e⟩ := e
    intro t v
    have l := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d 0 x).hasDerivWithinAt) k u v
    rw [e, sub_zero] at l
    rw [pow_succ, ← mul_assoc]
    exact l.trans (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; grind) ((abs_nonneg _).trans (k t v)))

end Maass.Automorphic.Decay

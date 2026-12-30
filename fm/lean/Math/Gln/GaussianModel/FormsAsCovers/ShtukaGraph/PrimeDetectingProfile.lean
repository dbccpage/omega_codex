import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace FormsAsCovers.Graph
open Real Finset Filter Topology
open scoped ContDiff
variable {τ w Φ : ℝ → ℝ} {ℓ v v' σ W C R : ℝ}

theorem summable_exp_abs {c : ℝ} (z : c < 0) : Summable fun j : ℤ => exp (|(j : ℝ)| * c) := by
  apply Summable.of_nat_of_neg <;> simpa using summable_exp_nat_mul_iff.2 z

def Fast (w : ℝ → ℝ) : Prop := ∃ C, ∀ t, 0 ≤ w t ∧ w t ≤ C * exp (-|t|)

theorem Fast.add : Fast w → Fast Φ → Fast (w + Φ) | ⟨A, a⟩, ⟨B, b⟩ => ⟨A + B, fun t => ⟨add_nonneg (a t).1 (b t).1, add_mul A .. ▸ add_le_add (a t).2 (b t).2⟩⟩

namespace IsProgression

theorem apart (h : IsProgression τ ℓ v v') (l : 2⁻¹ ≤ ℓ) {a b} (i : τ a ≠ 0) (j : τ b ≠ 0) (near : |a - b| < 2⁻¹) : a = b := by
  obtain ⟨s, e⟩ := h.support
  rw [e] at i j
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := i, j
  have : |(i - j : ℝ)| < 1 := by rw [abs_lt] at *; constructor <;> nlinarith [near.1, near.2]
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this : |i - j| < 1))]

theorem exists_le (f : Fast w) : ∃ C ≥ 1, ∀ {τ ℓ v v' σ W}, IsProgression τ ℓ v v' → 2⁻¹ ≤ ℓ → 0 < v → exp (-σ) * v' = v → 0 ≤ τ σ →
    HasSum (fun t => τ t * w t) W → W ≤ τ σ * w σ + C * v := by
  obtain ⟨C, f⟩ := f
  have z : 0 ≤ C := by simpa using (f 0).1.trans (f 0).2
  have sum := (summable_exp_abs (c := -2⁻¹) (by simp)).mul_left (C * exp 1)
  refine ⟨max 1 (∑' j : ℤ, C * exp 1 * exp (|(j : ℝ)| * -2⁻¹)), le_max_left .., fun {τ ℓ v v' σ W} h l pos e nn k => hasSum_le_of_sum_le k fun s => ?_⟩
  have : ∑ t ∈ s, τ t * w t ≤ τ σ * w σ + ∑ t ∈ s.erase σ, τ t * w t := by
    by_cases m : σ ∈ s <;> simp [m, mul_nonneg nn (f σ).1]
  grw [this, ← sum_filter_of_ne (p := (τ · ≠ 0)) fun _ _ => left_ne_zero_of_mul, ← le_max_right,
    ← sum.sum_le_tsum ({t ∈ s.erase σ | τ t ≠ 0}.image (⌊2 * ·⌋)) fun _ _ => by positivity, sum_image, sum_mul]
  · refine add_le_add le_rfl (sum_le_sum fun t m => mul_comm v _ ▸ mul_le_mul (not_lt.1 fun l => ?_) ((f t).2.trans ?_) (f t).1 pos.le)
    · have := (h.eq (min_lt_of_left_lt l)).trans e.symm
      simp [ne_of_mem_erase (mem_filter.1 m).1, right_ne_zero_of_mul (e.trans_ne pos.ne')] at this
    · rw [mul_assoc, ← exp_add]; gcongr
      have a := Int.floor_le (2 * t); have b := Int.lt_floor_add_one (2 * t)
      generalize (⌊2 * t⌋ : ℝ) = x at *; clear * - a b; grind
  · exact fun a i b j e => h.apart l (mem_filter.1 i).2 (mem_filter.1 j).2 (by have := Int.abs_sub_lt_one_of_floor_eq_floor e; clear * - this; grind)

theorem min_le (h : IsProgression τ ℓ v v') (z : 0 < ℓ) (l : ℓ ≤ 2 * R) (nn : ∀ t, 0 ≤ τ t) (f : Fast w) (big : ∀ t, |t| ≤ R → 1 ≤ w t ∧ exp (t - σ) ≤ w t)
    (k : HasSum (fun t => τ t * w t) W) : min v (exp (-σ) * v') ≤ W := by
  obtain ⟨s, e⟩ := h.support
  obtain ⟨j, ⟨a, b⟩, -⟩ := existsUnique_add_zsmul_mem_Ico z s (-R)
  have le := h.le ((e (s + j • ℓ)).2 ⟨j, by simp⟩)
  generalize s + j • ℓ = t at *
  obtain ⟨i, j⟩ := big t (abs_le.2 ⟨a, by linarith⟩)
  refine le_trans (min_le_iff.2 ((min_le_iff.1 le).imp (·.trans (le_mul_of_one_le_right (nn t) i)) fun l => ?_))
    (le_hasSum k t fun t _ => mul_nonneg (nn t) (f.choose_spec t).1)
  exact le_trans (by rw [mul_right_comm, ← exp_add]; ring_nf; rfl) (mul_le_mul l j (exp_pos _).le (nn t))

end IsProgression

theorem exists_middle {δ : ℝ} (z : 0 < δ) (σ R : ℝ) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ Fast ψ ∧ ∀ a, |a - σ| ≤ δ / 2 →
    ψ a ≤ exp (2 * δ) ∧ ∀ t, |t| ≤ R → 1 ≤ ψ t ∧ exp (t - a) ≤ ψ t := by
  let b : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
  have d : ContDiff ℝ ∞ fun t => b t * exp (δ + (t - σ) ^ 2 / δ) := b.contDiff.mul (by fun_prop)
  have c : HasCompactSupport fun t => b t * exp (δ + (t - σ) ^ 2 / δ) := b.hasCompactSupport.mul_right
  refine ⟨_, d, c, ?_, fun a l => ⟨?_, fun t m => ?_⟩⟩
  · obtain ⟨C, h⟩ := (d.continuous.mul continuous_abs.rexp).bddAbove_range_of_hasCompactSupport c.mul_right
    exact ⟨C, fun t => ⟨mul_nonneg b.nonneg (exp_pos _).le, by rw [exp_neg, le_mul_inv_iff₀ (exp_pos _)]; exact h ⟨t, rfl⟩⟩⟩
  · grw [b.le_one, one_mul, two_mul, (div_le_iff₀ z (a := δ) (b := (a - σ) ^ 2)).2 (by nlinarith [abs_le.1 l])]
  · rw [b.one_of_mem_closedBall (by simp [b]; linarith [le_abs_self R]), one_mul, exp_le_exp, ← sub_le_iff_le_add', le_div_iff₀ z]
    exact ⟨one_le_exp (by positivity), by nlinarith [abs_le.1 l, sq_nonneg (t - σ - δ / 2)]⟩

theorem exists_profiles {η : ℝ} (cont : Continuous Φ) (h : ∀ t, 0 < Φ t ∧ Φ t ≤ C * exp (-3 * |t|)) (z : 0 < η) (σ : ℝ) :
    ∃ ε > 0, ∃ c ≥ 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ R : ℕ, ∃ s ⊆ Icc (-R : ℤ) R, ∃ w, Fast w ∧
      (∀ t, w t = ψ t + ∑ j ∈ s, c * (1 + exp j) * Φ (t - j)) ∧ ∀ a, |a - σ| ≤ ε → w a ≤ 1 + η ∧ ∀ t : ℝ, |t| ≤ R → 1 ≤ w t ∧ exp (t - a) ≤ w t := by
  have zC : 0 < C := by simpa using (h 0).1.trans_le (h 0).2
  obtain ⟨c, zc, low⟩ : ∃ c ≥ 0, ∀ t ∈ Set.Icc (-1) 0, 1 + exp (1 - σ) ≤ c * Φ t := by
    obtain ⟨m, z, l⟩ := isCompact_Icc.exists_forall_le' (s := Set.Icc (-1) 0) cont.continuousOn fun t _ => (h t).1
    exact ⟨(1 + exp (1 - σ)) / m, by positivity, fun t i => by grw [← l t i, div_mul_cancel₀ _ z.ne']⟩
  have pos (j : ℤ) (t) : 0 ≤ c * (1 + exp j) * Φ (t - j) := mul_nonneg (by positivity) (h _).1.le
  obtain ⟨F, tail⟩ := ((summable_exp_abs (c := -2) (by simp)).mul_left (c * 2 * C * exp (3 * (|σ| + 1)))).vanishing (Iic_mem_nhds (half_pos z))
  obtain ⟨R₀, far⟩ := (F.image fun j : ℤ => |(j : ℝ)|).exists_le
  have zδ : 0 < log (1 + η / 2) / 2 := half_pos (log_pos (by linarith))
  obtain ⟨ψ, d, compact, fast, mid⟩ := exists_middle zδ σ (R₀ + 1)
  refine ⟨_, lt_min (half_pos zδ) one_pos, c, zc, ψ, d, compact, fun R => ⟨Icc (-R : ℤ) R \ F, sdiff_subset, _, fast.add ?_, fun _ => rfl, fun a l => ?_⟩⟩
  · rw [← sum_fn]
    refine sum_induction _ Fast (fun _ _ => .add) ⟨0, by simp⟩ fun j _ => ⟨c * (1 + exp j) * (C * exp |(j : ℝ)|), fun t => ⟨pos j t, ?_⟩⟩
    beta_reduce
    grw [(h _).2, mul_assoc _ (C * _), mul_assoc C, ← exp_add]; gcongr; generalize (j : ℝ) = j; clear * -; grind
  obtain ⟨l, one⟩ := le_min_iff.1 l
  obtain ⟨up, big⟩ := mid a l
  rw [mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)] at up
  refine ⟨(add_le_add up ((sum_le_sum fun j _ => ?_).trans (tail _ sdiff_disjoint))).trans_eq (by ring), fun t m => ?_⟩
  · generalize (j : ℝ) = j
    grw [(h _).2, add_le_add (one_le_exp (abs_nonneg j)) (exp_le_exp.2 (le_abs_self j)),
      show -3 * |a - j| ≤ 3 * (|σ| + 1) + |j| * -2 - |j| by clear * - one; grind, exp_sub, exp_add]
    apply le_of_eq; field_simp; ring
  have i := Int.le_ceil t
  have j := Int.ceil_lt_add_one t
  by_cases k : ⌈t⌉ ∈ F
  · have := far _ (mem_image_of_mem _ k)
    have nn := sum_nonneg (s := Icc (-R : ℤ) R \ F) fun j _ => pos j t
    exact (big t (by generalize (⌈t⌉ : ℝ) = x at *; clear * - this i j; grind)).imp (le_add_of_le_of_nonneg · nn) (le_add_of_le_of_nonneg · nn)
  have := single_le_sum (s := Icc (-R : ℤ) R \ F) (fun j _ => pos j t)
    (mem_sdiff.2 ⟨mem_Icc.2 ⟨mod_cast (abs_le.1 m).1.trans i, Int.ceil_le.2 (mod_cast (abs_le.1 m).2)⟩, k⟩)
  grw [mul_right_comm c, ← low (t - ⌈t⌉) ⟨by linarith, by linarith⟩, ← i] at this
  have e : exp (t - a) ≤ exp (1 - σ) * exp t := by rw [← exp_add]; gcongr; linarith [abs_le.1 one]
  have := (fast.choose_spec t).1
  constructor <;> simp only [Pi.add_apply] <;> linarith [exp_pos t, exp_pos (1 - σ), exp_pos (t - a)]

end FormsAsCovers.Graph

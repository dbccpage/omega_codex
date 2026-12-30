import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology Set MeasureTheory Real
open scoped ENNReal
variable {μ : Measure ℝ} {ξ : ℝ}

structure Multiplies (μ : Measure ℝ) : Prop where
  add {a b a' b' : ℝ} : 0 < a → 0 ∉ Icc a' b' → 0 < a + a' →
    (μ (Icc (a + a') (b + b')))⁻¹ ≤ (μ (Icc a b))⁻¹ + .ofReal (exp (-a)) * (μ (Icc a' b'))⁻¹
  neg (a b : ℝ) : (μ (Icc (-b) (-a)))⁻¹ ≤ .ofReal (exp b) * (μ (Icc a b))⁻¹

theorem exists_part (μ : Measure ℝ) (ξ : ℝ) (j : ℕ) : ∃ a ≥ ξ, μ (Icc ξ (ξ + 1)) ≤ 2 ^ j * μ (Icc a (a + (1 / 2) ^ j)) := by
  induction j with
  | zero => exact ⟨ξ, le_rfl, by simp⟩
  | succ j ih =>
    obtain ⟨a, l, h⟩ := ih
    have p : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
    rw [show a + (1 / 2) ^ j = a + (1 / 2) ^ (j + 1) + (1 / 2) ^ (j + 1) by ring] at h
    generalize (1 / 2 : ℝ) ^ (j + 1) = d at *
    grw [Icc_subset_Icc_union_Icc (a := a) (b := a + d), measure_union_le] at h
    simp only [pow_succ, mul_assoc, two_mul]
    obtain o | o := le_total (μ (Icc a (a + d))) (μ (Icc (a + d) (a + d + d)))
    exacts [⟨a + d, by linarith, h.trans (by gcongr _ * (?_ + _))⟩, ⟨a, l, h.trans (by gcongr _ * (_ + ?_))⟩]

theorem inv_le_mul_inv {a b k : ℝ≥0∞} (p : k ≠ 0) (q : k ≠ ⊤) : b⁻¹ ≤ k * a⁻¹ ↔ a ≤ k * b := by
  rw [← ENNReal.inv_mul_le_iff p q, ← ENNReal.mul_inv (.inl p) (.inl q), ENNReal.inv_le_inv]

theorem Multiplies.far (h : Multiplies μ) (two : 2 ≤ ξ) (n : ℕ) : ∃ a ≥ 2 * (n + 1 : ℝ),
    (μ (Icc a (a + 2 - (1 / 2) ^ n)))⁻¹ ≤ .ofReal (3 / 2 - (1 / 3) ^ n / 2) * (μ (Icc ξ (ξ + 1)))⁻¹ := by
  induction n with
  | zero => exact ⟨ξ, by simpa, by norm_num [add_sub_assoc]⟩
  | succ n ih =>
    obtain ⟨a, l, le⟩ := ih
    obtain ⟨b, l', le'⟩ := exists_part μ ξ (n + 1)
    have := n.cast_nonneg (α := ℝ)
    have k := h.add (a := a) (b := a + 2 - (1 / 2) ^ n) (a' := b) (b' := b + (1 / 2) ^ (n + 1)) (by linarith) (fun m => by linarith [m.1]) (by linarith)
    refine ⟨a + b, by push_cast; linarith, le_trans (le_of_eq (by congr 3; ring)) (k.trans ?_)⟩
    have e : exp (-a) ≤ (1 / 6) ^ (n + 1) := by
      have : exp (-2) ≤ 1 / 6 := by
        rw [exp_neg, ← one_div, ← one_add_one_eq_two, exp_add]; gcongr; nlinarith [exp_one_gt_d9]
      grw [← this, ← exp_nat_mul]; gcongr; push_cast; linarith
    have : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    grw [le, (inv_le_mul_inv (by simp) (by simp)).2 le', e, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (by positivity), ← mul_pow]
    exact le_of_eq (by congr 2; norm_num; ring)

theorem Multiplies.lemma71 (h : Multiplies μ) {t Λ : ℝ} (m : t ∈ Icc 4 Λ) (pos : μ (Icc (t - 1 / 2) (t + 1 / 2)) ≠ 0) (two : 2 ≤ ξ) :
    μ (Icc ξ (ξ + 1)) ≤ 3 * μ (Icc 1 (Λ + 3)) := by
  rw [← inv_le_mul_inv (by simp) (by simp)]
  have T := ((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop))
    (.inr (ENNReal.inv_ne_top.2 pos)))).const_add (3 * (μ (Icc ξ (ξ + 1)))⁻¹)
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at T
  refine ge_of_tendsto' T fun n => ?_
  obtain ⟨a, l, le⟩ := h.far two n
  have := n.cast_nonneg (α := ℝ)
  obtain ⟨m, m'⟩ := m
  replace le : (μ (Icc a (a + 2)))⁻¹ ≤ .ofReal (3 / 2) * (μ (Icc ξ (ξ + 1)))⁻¹ :=
    le_trans (by gcongr (μ (Icc _ ?_))⁻¹; exact sub_le_self _ (by positivity)) (le.trans (by gcongr ENNReal.ofReal ?_ * _; exact sub_le_self _ (by positivity)))
  have k₁ := h.add (a := a) (b := a + 2) (a' := t - 1 / 2) (b' := t + 1 / 2) (by linarith) (fun m => by linarith [m.1]) (by linarith)
  have k₂ := h.add (a := a + (t - 1 / 2)) (b := a + 2 + (t + 1 / 2)) (a' := -(a + 2)) (b' := -a) (by linarith) (fun m => by linarith [m.2]) (by linarith)
  refine le_trans (by gcongr (μ (Icc ?_ ?_))⁻¹ <;> linarith) (k₂.trans ?_)
  have e : ENNReal.ofReal (exp (-(a + (t - 1 / 2)))) * .ofReal (exp (a + 2)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add, ENNReal.ofReal_le_one, exp_le_one_iff]; linarith
  grw [k₁, h.neg a, ← mul_assoc, e, one_mul, le, add_right_comm, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  refine add_le_add (by norm_num) ?_
  dsimp; gcongr; linarith

theorem Multiplies.long (h : Multiplies μ) {t Λ : ℝ} (m : t ∈ Icc 4 Λ) (pos : μ (Icc (t - 1 / 2) (t + 1 / 2)) ≠ 0) (two : 2 ≤ ξ) (n : ℕ) :
    μ (Icc ξ (ξ + n + 1)) ≤ (n + 1) * (3 * μ (Icc 1 (Λ + 3))) := by
  induction n with
  | zero => simpa using h.lemma71 m pos two
  | succ n ih =>
    push_cast
    grw [Icc_subset_Icc_union_Icc (a := ξ) (b := ξ + n + 1), measure_union_le, ih, ← add_assoc,
      h.lemma71 m pos (ξ := ξ + n + 1) (by linarith [n.cast_nonneg (α := ℝ)]), ← add_one_mul]

end GaussianFoundations.Moduli.Crossings

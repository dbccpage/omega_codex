import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.LinearErrors

open Real Finset FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Setting

variable {R : Rep} {s : Setting R} {D : ∀ i, Digits R.ℓ (s.n i)} {Ψ Ξ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} {e X : ℕ → ℝ}

theorem AreFlat.small_gain (h : s.AreFlat D Ψ e) (hΞ : s.scale.IsApprox Ξ) {q : ℕ → ℕ} (good : ∀ i, R.Good (q i))
    (a : ℕ → ℤ_[R.ℓ]) (j k : ℕ → ℕ) (m : ℕ) (hk : ∀ i, k i + 1 ≤ s.Λ i ^ m) (le : ∀ i, s.X₁ i ≤ X i)
    (near : ∀ i, q i ^ j i * s.X₁ i ≤ s.X₁ i ^ k i * X i) (near' : ∀ i, X i ≤ q i ^ j i * s.X₁ i) :
    s.scale.Small fun i => gain (a i * R.trace (q i) (j i)) (Ψ i) (Ξ i) -
      (e i + k i * e i + R.copies * ∑ p ∈ window 1 (X i), log p / p * gain (a i * R.trace p 1) (Ψ i) (Ξ i)) := by
  choose v _ best using fun i => exists_le_of_expect_le (f := fun v : (s.M i).Place (q i) => s.gap D i (j i) v) univ_nonempty le_rfl
  refine small_of_elements (fun i => (s.M i).atDepth (v i) 1) fun E => ?_
  have high i := s.le_pow_mul (good i) i (j i)
  have := h.isCrudeSubgroup_lower fun _ => le_rfl
  have := h.isCrudeSubgroup_lower le
  have := h.isCrudeSubgroup_lower high
  have := (h.approx.represents (P := fun i => (s.M i).toPoints)).isCrudeSubgroup
  have := (hΞ.represents (P := fun i => (s.M i).toPoints)).isCrudeSubgroup
  let g i := (s.M i).φ _ (v i) ^ j i
  have one := (relDim_triangle E _ _ _).trans (add_le_add (h.flat E k m hk high le near fun i => (near' i).trans
    (le_mul_of_one_le_left ((s.X₁_pos i).le.trans (high i)) (one_le_pow₀ (s.one_le_X₁ i))))
    (h.trace E hΞ le (fun i => R.copy (g i)) a))
  have two := (relDim_le_add E _ _ _ _ (E.map (s.act g)) fun _ _ => AddSubgroup.mem_comap.2).trans
    (add_le_add ((h.congruent j good E).1.trans (E.value_nonpos ((s.small_gap D j good).mono best))) one)
  rw [Ruler.value_sub, sub_nonpos, value_gain E h.approx hΞ, Ruler.value_add, Ruler.value_add, add_assoc]
  rw [zero_add] at two
  refine le_trans (relDim_le_add E _ _ _ _ (E.map s.line) fun x _ mem => ?_) (add_le_add (h.line E) two)
  simp only [AddSubgroup.mem_comap, ← E.comp_map] at mem ⊢
  convert mem using 3
  ext i z
  simp only [AddMonoidHom.comp_apply, s.reader_act_line_eq_trMod_mul]
  simp [g, R.trMod_pow_of_isConj _ ((s.M i).isConj (good i) _), mul_assoc]

variable (s)

theorem ceil_add_one_le {i : ℕ} {x : ℝ} (le : x ≤ s.Λ i) : ⌈x⌉₊ + 1 ≤ s.Λ i ^ 2 := by
  grw [le]
  nlinarith [Nat.ceil_lt_add_one (s.Λ_pos i).le, s.four_le i]

theorem le_pow_ceil (i : ℕ) (x : ℝ) : x ≤ s.X₁ i ^ ⌈log x⌉₊ := by
  grw [← show exp 1 ≤ s.X₁ i by linarith [exp_one_lt_d9, s.four_le_X₁ i], exp_one_pow, ← Nat.le_ceil]
  exact le_exp_log x

end Setting

theorem gain_le_mean (R : Rep) : ∃ C : ℕ, ∀ {n q j : ℕ} {Λ J X : ℝ} {Ψ Ξ : Set (ZMod (R.ℓ ^ n))} (c : ℤ_[R.ℓ]),
    IsStable R C Λ J (R.trace · 1) Ψ → Doubling (n / Λ ^ C) Ξ → R.Good q → (n : ℝ) ^ C ≤ X →
    X ≤ (q : ℝ) ^ j → (q : ℝ) ^ j ≤ 3 * X →
    gain (c * R.trace q j) Ψ Ξ ≤ C * (J + ∑ p ∈ window 1 X, log p / p * gain (c * R.trace p 1) Ψ Ξ) := by
  by_contra! false
  choose n q j Λ J X Ψ Ξ c stable doubling good far le ge false using fun i => false (i + firstConstant R)
  let s : Setting R := ⟨n, Λ, (· + firstConstant R), fun _ => le_rfl, fun i => (stable i).large, fun i => (stable i).pow_le⟩
  obtain ⟨D, flat⟩ := s.exists_areFlat stable
  have hX i : s.X₁ i ≤ X i := le_trans (by nlinarith [s.one_le_X₁ i]) ((s.sq_X₁_le i).trans (far i))
  have small := flat.small_gain (isApprox_of_doubling s.small_slack doubling) good c j (fun _ => 2) 1
    (fun i => by push_cast; linarith [s.four_le i]) hX
    (fun i => by have := s.X₁_pos i; have := this.trans_le (hX i); grw [ge, show 3 ≤ s.X₁ i by linarith [s.four_le_X₁ i]]; linarith)
    fun i => (le i).trans (le_mul_of_one_le_right (by positivity) (s.one_le_X₁ i))
  obtain ⟨i, small, a, b⟩ := ((s.eventually_le small).and ((s.eventually_le_C (3 * loss R + 1)).and (s.eventually_le_C R.copies))).exists
  have nonneg : 0 ≤ ∑ p ∈ window 1 (X i), log p / p * gain (c i * R.trace p 1) (Ψ i) (Ξ i) :=
    sum_nonneg fun p _ => mul_nonneg (by positivity) (gain_nonneg' _ _ (stable i).isSeed.zero_mem)
  have a := mul_le_mul_of_nonneg_right a (s.nonneg_of_isStable (stable i))
  have b := mul_le_mul_of_nonneg_right b nonneg
  simp only [s, Nat.cast_ofNat] at small a b
  linarith [false i, (stable i).div_le]

theorem gain_le_log (R : Rep) : ∃ C : ℕ, ∀ {n q : ℕ} {Λ J : ℝ} {Ψ : Set (ZMod (R.ℓ ^ n))},
    IsStable R C Λ J (R.trace · 1) Ψ → R.Good q → log q ≤ Λ → gain (R.trace q 1) Ψ Ψ ≤ C * J * log q := by
  by_contra! false
  choose n q Λ J Ψ stable good le false using fun i => false (i + firstConstant R)
  let s : Setting R := ⟨n, Λ, (· + firstConstant R), fun _ => le_rfl, fun i => (stable i).large, fun i => (stable i).pow_le⟩
  obtain ⟨D, flat⟩ := s.exists_areFlat stable
  have small := flat.small_gain flat.approx good (fun _ => 1) (fun _ => 1) (fun i => ⌈log (q i)⌉₊) 2
    (fun i => s.ceil_add_one_le (le i)) (fun _ => le_rfl)
    (fun i => mul_le_mul_of_nonneg_right (by simpa using s.le_pow_ceil i (q i)) (s.X₁_pos i).le) fun i => s.le_pow_mul (good i) i 1
  obtain ⟨i, small, a⟩ := ((s.eventually_le small).and (s.eventually_le_C (5 * loss R + 8 * R.copies + 2))).exists
  have := s.nonneg_of_isStable (stable i)
  have := loss_nonneg R
  have half : 1 / 2 ≤ log (q i) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (good i).1.two_le))
  simp only [one_mul] at small
  grw [s.mean_gain_le (stable i), (Nat.ceil_lt_add_one (log_natCast_nonneg (q i))).le] at small
  simp only [s] at small a
  refine (false i).not_ge ?_
  grw [← a]
  linear_combination small + (stable i).div_le + (4 * loss R + 8 * R.copies + 2) * J i * half

end FontaineMazurTheory.DeRham.Algebraic

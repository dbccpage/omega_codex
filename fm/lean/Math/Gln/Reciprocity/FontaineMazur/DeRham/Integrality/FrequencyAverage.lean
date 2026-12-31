import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.CyclicLiouville

noncomputable section

open Finset Real Filter FontaineMazurTheory.Traces
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Integral

theorem exists_mean (s : Finset ℕ) {x : ℝ} (hx : 0 < x) (t : ℕ → ℝ) (ht : ∀ q ∈ s, t q ∈ Set.Icc x (2 * x))
    (J : ℕ) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → ℝ), (∀ i, u i ∈ Set.Ico x (x + x)) ∧
      ∀ (G : ℕ → ℝ → ℝ) (b : ℕ → ℝ) (E : ℝ), (∀ q ∈ s, ∀ i, G q (u i) ≤ b q) →
        (∀ U ∈ Set.Icc (2 * x) (4 * x), ∀ s' ⊆ s, ∑ q ∈ s', G q (U - t q) ≤ E) →
        ∑ q ∈ s, 𝔼 i, G q (u i) ≤ 2 * E + (∑ q ∈ s, b q) / (J + 1) := by
  classical
  let v (i : s → Fin (J + 1)) : ℝ := ∑ q, (i q : ℕ) * t q
  let u (i) := toIcoMod hx x (v i)
  have mem (i) : u i ∈ Set.Ico x (x + x) := toIcoMod_mem_Ico ..
  refine ⟨_, inferInstance, inferInstance, u, mem, fun G b E bound h => ?_⟩
  let g (q : ℕ) (U : ℝ) := if 0 ≤ G q (U - t q) then G q (U - t q) else 0
  have nonneg (q U) : 0 ≤ g q U := by simp only [g]; split_ifs <;> linarith
  have le (q U) : G q U ≤ g q (U + t q) := by simp only [g, add_sub_cancel_right]; split_ifs <;> linarith
  have total (U) (hU : U ∈ Set.Icc (2 * x) (4 * x)) : ∑ q ∈ s, g q U ≤ E :=
    (sum_filter ..).ge.trans (h U hU _ (filter_subset ..))
  have key (q : s) : 𝔼 i, G q (u i) ≤ 𝔼 i, (g q (u i + x) + g q (u i + 2 * x)) + b q / (J + 1) := by
    let k (i : s → Fin (J + 1)) := g q (u i + x) + g q (u i + 2 * x) - b q / (J + 1) * (i q : ℕ)
    have step (i) : G q (u i) ≤ k (i + Pi.single q 1) + b q / (J + 1) * (i q : ℕ) + b q / (J + 1) := by
      have n₁ := nonneg q (u (i + Pi.single q 1) + x)
      have n₂ := nonneg q (u (i + Pi.single q 1) + 2 * x)
      simp only [k, Pi.add_apply, Pi.single_eq_same, Fin.val_add_one]
      split_ifs with last
      · have : b q / (J + 1) * (J + 1) = b q := by field_simp
        simp only [last, Fin.val_last, Nat.cast_zero]
        linarith [bound q q.2 i]
      have shift : v (i + Pi.single q 1) = v i + t q := by
        rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, Fintype.sum_eq_single q fun q' ne => by simp [ne]]
        simp [Fin.val_add_one, last]; ring
      obtain ⟨j, hj⟩ : ∃ j : ℤ, u i + t q = u (i + Pi.single q 1) + j * x :=
        ⟨toIcoDiv hx x (v i + t q) - toIcoDiv hx x (v i), by simp only [u, shift, toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
      have j0 : (0 : ℝ) < j := by nlinarith [(mem i).1, (mem (i + Pi.single q 1)).2, (ht q q.2).1]
      have j3 : (j : ℝ) < 3 := by nlinarith [(mem i).2, (mem (i + Pi.single q 1)).1, (ht q q.2).2]
      norm_cast at j0 j3
      have := le q (u i)
      rw [hj] at this
      interval_cases j <;> simp only [Int.cast_one, one_mul, Int.cast_ofNat] at this <;> push_cast <;> linarith
    refine (expect_le_expect fun i _ => step i).trans ?_
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const,
      Fintype.expect_equiv (Equiv.addRight (Pi.single q 1)) (fun i => k (i + Pi.single q 1)) k fun _ => rfl,
      ← expect_add_distrib]
    simp only [k, sub_add_cancel, le_rfl]
  simp only [Subtype.forall] at key
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_div, ← expect_sum_comm, add_le_add_iff_right]
  refine expect_le univ_nonempty fun i _ => ?_
  obtain ⟨h₁, h₂⟩ := mem i
  rw [sum_add_distrib]
  linarith [total (u i + x) ⟨by linarith, by linarith⟩, total (u i + 2 * x) ⟨by linarith, by linarith⟩]

variable {R : Type} [AddCommGroup R] [Finite R]

def rare (s : Finset ℕ) (z : ℕ → R) (D : ℕ) : ℝ := ∑ p ∈ s, log p / p * log (addOrderOf (D • z p))

omit [Finite R] in
theorem rare_nonneg (s : Finset ℕ) (z : ℕ → R) (D : ℕ) : 0 ≤ rare s z D := by unfold rare; positivity

theorem exists_rare_le {s : Finset ℕ} {z : ℕ → R} {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (h : ∀ D, rare s z D ≤ A * √(overlap s fun p => addOrderOf (D • z p)) + δ) :
    ∃ D, 0 < D ∧ rare s z D ≤ 3 * δ ∧ log D ≤ 4 * A ^ 2 * log (1 + rare s z 1 / δ) := by
  have n := rare_nonneg s z
  have low (D) : 0 ≤ 4 * A ^ 2 * log (1 + rare s z D / δ) :=
    mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (div_nonneg (n D) hδ.le)))
  obtain ⟨D, pos : 0 < D, least⟩ := Tendsto.exists_within_forall_le (s := Set.Ioi 0) ⟨1, Nat.one_pos⟩
    (f := fun D : ℕ => log D + 4 * A ^ 2 * log (1 + rare s z D / δ))
    (Nat.cofinite_eq_atTop ▸ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add_nonneg low)
  refine ⟨D, pos, ?_, by simpa using (le_add_of_nonneg_right (low D)).trans (least 1 Nat.one_pos)⟩
  have nD := n D
  have each (k : ℕ) (hk : 0 < k) :
      4 * A ^ 2 * ∑ q ∈ s, log q / q * log (k.gcd (addOrderOf (D • z q))) ≤ log k * (rare s z D + δ) := by
    have eq : ∑ q ∈ s, log q / q * log (k.gcd (addOrderOf (D • z q))) = rare s z D - rare s z (k * D) := by
      rw [rare, rare, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      have := addOrderOf_pos (D • z q)
      rw [mul_smul, addOrderOf_nsmul (D • z q), Nat.cast_div_charZero (Nat.gcd_dvd_left ..),
        log_div (by positivity) (by positivity), Nat.gcd_comm]
      ring
    have := n (k * D)
    have min := least (k * D) (Nat.mul_pos hk pos)
    have concave := log_le_sub_one_of_pos (x := (1 + rare s z (k * D) / δ) / (1 + rare s z D / δ)) (by positivity)
    rw [log_div (by positivity) (by positivity)] at concave
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at min
    rw [eq, ← div_le_iff₀ (by positivity)]
    calc _ = 4 * A ^ 2 * (1 - (1 + rare s z (k * D) / δ) / (1 + rare s z D / δ)) := by field_simp; ring
      _ ≤ _ := by linear_combination min + 4 * A ^ 2 * concave
  have total : 4 * A ^ 2 * (overlap s fun p => addOrderOf (D • z p)) ≤ rare s z D * (rare s z D + δ) := by
    nth_rw 1 [overlap, mul_sum, rare, sum_mul]
    refine sum_le_sum fun p _ => ?_
    simp only [mul_assoc (log p / p), ← mul_sum]
    linear_combination (log p / p) * each _ (addOrderOf_pos (D • z p))
  have : A * √(overlap s fun p => addOrderOf (D • z p)) ≤ (rare s z D + δ) / 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, sq_sqrt (by unfold overlap; positivity)]
    nlinarith
  linarith [h D]

end FontaineMazurTheory.DeRham.Integral

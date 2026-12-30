import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs

noncomputable section

open Finset

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace ZetaWeightSorting

theorem weight_nonneg {z : ℂ} (int : IsIntegral ℤ z) {q : ℕ} (hq : 1 < q) {w : ℤ} (h : ‖z‖ = √((q : ℝ) ^ w)) : 0 ≤ w := by
  by_contra neg
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have sq : z * (starRingEnd ℂ) z = algebraMap ℚ ℂ ((q : ℚ) ^ w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, Real.sq_sqrt (by positivity)]
    simp
  have int' : IsIntegral ℤ ((q : ℚ) ^ w) := by
    have := int.mul (int.map (starRingEnd ℂ).toIntAlgHom)
    rw [show (starRingEnd ℂ).toIntAlgHom z = (starRingEnd ℂ) z from rfl, sq] at this
    exact this.tower_bot (algebraMap ℚ ℂ).injective
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 int'
  have lo : (0 : ℚ) < a := by
    rw [show (a : ℚ) = (q : ℚ) ^ w from ha]; positivity
  have hi : (a : ℚ) < 1 := by
    rw [show (a : ℚ) = (q : ℚ) ^ w from ha]; exact zpow_lt_one_of_neg₀ hq' (by omega)
  have : 0 < a := by exact_mod_cast lo
  have : a < 1 := by exact_mod_cast hi
  omega

def part (M : Multiset (Multiplicative ℤ × ℂˣ)) (i : ℕ) : Multiset ℂ := (M.filter fun x => x.1.toAdd = (i : ℤ)).map fun x => (x.2 : ℂ)

theorem mem_part {M : Multiset (Multiplicative ℤ × ℂˣ)} {i : ℕ} {a : ℂ} (h : a ∈ part M i) : ∃ x ∈ M, x.1.toAdd = i ∧ (x.2 : ℂ) = a := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨x, (Multiset.mem_filter.1 hx).1, (Multiset.mem_filter.1 hx).2, rfl⟩

theorem alternating_part {M : Multiset (Multiplicative ℤ × ℂˣ)} {d : ℕ} (h : ∀ x ∈ M, 0 ≤ x.1.toAdd ∧ x.1.toAdd ≤ 2 * d) (n : ℕ) :
    alternating d (part M) n = (M.map fun x => (-1 : ℂ) ^ x.1.toAdd * (x.2 : ℂ) ^ n).sum := by
  induction M using Multiset.induction with
  | empty => simp [alternating, part]
  | cons x M ih =>
    obtain ⟨⟨lo, hi⟩, h⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨i, hi'⟩ := Int.eq_ofNat_of_zero_le lo
    have step (j : ℕ) : ((part (x ::ₘ M) j).map (· ^ n)).sum = (if j = i then (x.2 : ℂ) ^ n else 0) + ((part M j).map (· ^ n)).sum := by
      by_cases e : j = i
      · simp [part, Multiset.filter_cons_of_pos, hi', e]
      · have : ¬(i : ℤ) = j := by omega
        simp [part, Multiset.filter_cons_of_neg, hi', e, this, Ne.symm e]
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih h, hi', zpow_natCast]
    simp only [alternating, step, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range]
    rw [if_pos (by omega)]

end ZetaWeightSorting

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

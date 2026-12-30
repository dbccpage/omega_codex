import Mathlib

noncomputable section
namespace RamanujanBound.Newton
open Polynomial
variable {G : Type*} [AddCommGroup G] {F : G → ℤ} {r : ℕ}

@[simp] theorem foldr_add (l : List G) (F F' : G → ℤ) : l.foldr fwdDiff (F + F') = l.foldr fwdDiff F + l.foldr fwdDiff F' := by
  induction l <;> simp [*]

@[simp] theorem foldr_zero (l : List G) : l.foldr fwdDiff (0 : G → ℤ) = 0 := by simpa using foldr_add l 0 0

theorem foldr_cons (e : G) (l : List G) (F : G → ℤ) : (e :: l).foldr fwdDiff F = l.foldr fwdDiff (fwdDiff e F) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, ← ih]
    ext g
    simp only [fwdDiff, add_right_comm g a e]
    abel

theorem foldr_replicate (e : G) (r : ℕ) (F : G → ℤ) : (List.replicate r e).foldr fwdDiff F = (fwdDiff e)^[r] F := by
  induction r <;> simp [-Function.iterate_succ, List.replicate_succ, Function.iterate_succ_apply', *]

theorem const (h : ∀ e, fwdDiff e F = 0) (g g' : G) : F g = F g' := by simpa [fwdDiff, sub_eq_zero] using congrFun (h (g - g')) g'

theorem formula {e : G} (h : (fwdDiff e)^[r] F = 0) (g : G) (n : ℤ) :
    (F (g + n • e) : ℚ) = ∑ i ∈ .range r, Ring.choose (n : ℚ) i * (fwdDiff e)^[i] F g := by
  induction r generalizing F n with
  | zero => simp [show F = 0 from h]
  | succ r ih =>
    have : Function.Periodic (fun n : ℤ => (F (g + n • e) : ℚ) - ∑ i ∈ .range (r + 1), Ring.choose (n : ℚ) i * (fwdDiff e)^[i] F g) 1 := fun n => by
      simp only [Finset.sum_range_succ', Int.cast_add, Int.cast_one, Ring.choose_succ_succ, add_mul, Finset.sum_add_distrib,
        Function.iterate_succ_apply, ← ih h, Ring.choose_zero_right, add_smul, one_smul, ← add_assoc]
      rw [fwdDiff, Int.cast_sub]
      ring
    refine sub_eq_zero.1 (.trans (by simpa using this.int_mul_eq n) (?_ : (F g : ℚ) - ∑ i ∈ .range (r + 1), Ring.choose (0 : ℚ) i * (fwdDiff e)^[i] F g = 0))
    simp [Finset.sum_range_succ']

def binom (i : ℕ) : ℚ[X] := (i.factorial : ℚ)⁻¹ • descPochhammer ℚ i

theorem eval_binom (i : ℕ) (x : ℚ) : (binom i).eval x = Ring.choose x i := by
  rw [Ring.choose_eq_smul, binom, eval_smul, ← aeval_eq_smeval, ← eval_map_algebraMap, descPochhammer_map]

theorem natDegree_binom (i : ℕ) : (binom i).natDegree ≤ i := (natDegree_smul_le ..).trans (descPochhammer_natDegree ..).le

theorem coeff_binom (i : ℕ) : (binom i).coeff i = (i.factorial : ℚ)⁻¹ := by
  have := (monic_descPochhammer ℚ i).coeff_natDegree
  simp_all [binom]

theorem exists_polynomial {e : G} (h : (fwdDiff e)^[r + 1] F = 0) (g : G) :
    ∃ P : ℚ[X], P.natDegree ≤ r ∧ P.coeff r = ((fwdDiff e)^[r] F g : ℤ) / r.factorial ∧ ∀ n : ℤ, F (g + n • e) = P.eval (n : ℚ) := by
  refine ⟨∑ i ∈ .range (r + 1), (((fwdDiff e)^[i] F g : ℤ) : ℚ) • binom i, natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_smul_le ..).trans ((natDegree_binom i).trans (Finset.mem_range_succ_iff.1 hi)), ?_, fun n => ?_⟩
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
    · simp [coeff_binom, div_eq_mul_inv]
    · simp [coeff_eq_zero_of_natDegree_lt ((natDegree_binom i).trans_lt (Finset.mem_range.1 hi))]
  · simp [formula h, eval_finsetSum, eval_binom, mul_comm]

theorem exists_mvPolynomial (h : ∀ l : List G, r < l.length → l.foldr fwdDiff F = 0) {ι : Type*} (t : Finset ι) (g : G) (e : ι → G) :
    ∃ P : MvPolynomial ι ℚ, P.totalDegree ≤ r ∧ ∀ n : ι → ℤ, F (g + ∑ j ∈ t, n j • e j) = P.eval fun j => (n j : ℚ) := by
  induction t using Finset.cons_induction generalizing F r with
  | empty => exact ⟨.C (F g), (MvPolynomial.totalDegree_C _).trans_le r.zero_le, by simp⟩
  | cons j t _ ih =>
    choose P d hP using fun i => ih (F := (fwdDiff (e j))^[i] F) (r := r - i) fun l hl => by
      rw [← foldr_replicate, ← List.foldr_append]; exact h _ (by simp; omega)
    refine ⟨∑ i ∈ .range (r + 1), (∑ l ∈ .range (i + 1), (binom i).coeff l • .X j ^ l) * P i,
      MvPolynomial.totalDegree_finsetSum_le fun i hi => (MvPolynomial.totalDegree_mul ..).trans ?_, fun n => ?_⟩
    · refine (add_le_add (MvPolynomial.totalDegree_finsetSum_le (d := i) fun l hl => (MvPolynomial.totalDegree_smul_le ..).trans ?_) (d i)).trans ?_
      · simpa using hl
      · simp at hi; omega
    · rw [Finset.sum_cons, add_comm (n j • e j), ← add_assoc, formula (r := r + 1) (by rw [← foldr_replicate]; exact h _ (by simp)), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hP, ← eval_binom, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_binom i))]

end RamanujanBound.Newton

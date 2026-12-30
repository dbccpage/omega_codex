import Gln.GaussianModel.Ramanujan.Primitive.DualLattice
import Gln.GaussianModel.Ramanujan.Primitive.CyclicLatticeQuotients
import Gln.GaussianModel.Ramanujan.Primitive.SeriesPoles

noncomputable section

namespace RamanujanBound

open Finset Primitive

variable {n q : ℕ} {α : Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def heckeSeries (q : ℕ) (α : Fin n → ℂ) (x : ℂ) : PowerSeries ℂ := ratio x (((√(q : ℝ) : ℝ) : ℂ) ^ (n - 1) • α)

def cyclicValue (q : ℕ) (α : Fin n → ℂ) (a : ℕ) : ℂ := (1 - (q : ℂ)⁻¹)⁻¹ * (heckeSeries q α (q : ℂ)⁻¹).coeff a

theorem Primitive.coeff_euler_eq_heckeValue (x : ℂ) (k : ℕ) :
    (euler (x • ((√(q : ℝ) : ℝ) : ℂ) ^ (n - 1) • α)).coeff k = (q : ℂ) ^ k.choose 2 * (-x) ^ k * heckeValue q α k := by
  rw [coeff_euler, esym_smul, esym_smul, heckeValue]
  rcases lt_or_ge n k with h | h
  · simp [esym_of_lt _ h]
  have e : (n - 1) * k = 2 * k.choose 2 + k * (n - k) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' k.even_mul_pred_self.two_dvd, ← mul_add, mul_comm]
    simp; omega
  have s : (q : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ 2 := by norm_cast; simp
  rw [← pow_mul, e, s, neg_pow x]; ring

theorem IsGeneric.inv (h : IsGeneric q α) : IsGeneric q α⁻¹ := fun i j e => h j i <| by
  have := h.ne_zero i
  have := h.ne_zero j
  simp only [Pi.inv_apply] at e
  field_simp at e
  linear_combination e

theorem Primitive.cancel_iff (hq : 1 < q) (i j : Fin n) :
    (((√(q : ℝ) : ℝ) : ℂ) ^ (n - 1) • α) i = (q : ℂ)⁻¹ * (((√(q : ℝ) : ℝ) : ℂ) ^ (n - 1) • α) j ↔ α j = q * α i := by
  have : q ≠ 0 := by omega
  rw [eq_inv_mul_iff_mul_eq₀ (by simpa), eq_comm]
  simp [mul_left_comm (q : ℂ), this]

theorem IsGeneric.eq_zero_of_recurrence (h : IsGeneric q α) (hq : 1 < q) {c : ℕ → V}
    (e : ∀ l, ∑ j ∈ range n, cyclicValue q α (j + 1 + l) • c j = 0) {j : ℕ} (hj : j < n) : c j = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => Primitive.eq_zero_of_recurrence (c := φ ∘ c) (fun i => ?_)
    (fun i j => (cancel_iff hq i j).not.2 (h j i)) (fun l => ?_) hj
  · simp [h.ne_zero, hq.ne_bot, Nat.ne_zero_of_lt hq]
  · simpa [cyclicValue, mul_assoc, ← mul_sum, sub_eq_zero, hq.ne', heckeSeries, Pi.smul_def] using congr(φ $(e l))

theorem exists_recurrence_of_not_isGeneric (h : ¬IsGeneric q α) (hq : 1 < q) :
    ∃ c : ℕ → ℂ, c (n - 1) = 1 ∧ ∀ l, ∑ j ∈ range n, cyclicValue q α (j + 1 + l) * c j = 0 := by
  obtain ⟨i, j, e⟩ : ∃ i j, α i = q * α j := by simpa [IsGeneric] using h
  obtain ⟨c, c1, e⟩ := exists_recurrence ((cancel_iff hq j i).2 e)
  exact ⟨c, c1, fun l => by simp only [cyclicValue, mul_assoc, ← mul_sum, heckeSeries, e, mul_zero]⟩

namespace Lat

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {f : Lat O K n → V} {A B : Lat O K n} {a k N : ℕ}

theorem sum_down_below (f : Lat O K n → V) (e : k + a = N) (A : Lat O K n) :
    ∑ C ∈ down k A, ∑ B ∈ below a C, f B = ∑ B ∈ below N A, qBinom (residues O : ℂ) (gens B A) k • f B := by
  rw [sum_comm' (t' := below N A) (s' := fun B => between (B ⊔ A.scale 1) A (A.level - k))]
  · refine sum_congr rfl fun B m => ?_
    have l := (mem_below.1 m).1
    have := gens_eq l
    rcases lt_or_ge (gens B A) k with h | h
    · rw [between_eq_empty (by omega), qBinom_of_lt _ h]; simp
    obtain ⟨j, e⟩ := Nat.le.dest h
    rw [sum_const, card_between_eq_qBinom (sup_le l A.scale_one_le_self) le_sup_right (d := gens B A) (j := j) (by omega) (by omega),
      qBinom_symm _ e, ← cast_qBinom, Nat.cast_smul_eq_nsmul]
  · intro C B
    simp only [down, mem_below, mem_between, sup_le_iff]; grind

theorem sum_below_prod (f : Lat O K n → V) (x : ℂ) (N : ℕ) (A : Lat O K n) :
    ∑ B ∈ below N A, (∏ i ∈ range (gens B A), (1 - (residues O : ℂ) ^ i * x)) • f B =
      ∑ k ∈ range (N + 1), ((residues O : ℂ) ^ k.choose 2 * (-x) ^ k) • ∑ C ∈ down k A, ∑ B ∈ below (N - k) C, f B := by
  rw [sum_congr (s₁ := range _) rfl fun k m => by rw [sum_down_below f (N := N) (by grind), smul_sum], sum_comm]
  refine sum_congr rfl fun B m => ?_
  obtain ⟨l, e⟩ := mem_below.1 m
  have := gens_le l
  simp only [sub_eq_add_neg, ← mul_neg]
  rw [prod_eq_sum_qBinom _ _ (N := N) (by omega), sum_smul]
  exact sum_congr rfl fun k _ => by rw [smul_smul, mul_right_comm]

theorem dual_mem_below : B.dual ∈ below a A.dual ↔ B ∈ above a A := by
  simp only [mem_below, mem_above, dual_le_dual, level_dual]; grind

theorem gens_dual (h : B ≤ A) : gens A.dual B.dual = gens B A := by
  have : A.dual ⊔ B.dual.scale 1 = (B.scale (-1) ⊓ A).dual := eq_of_forall_ge_iff fun C => by
    rw [← C.dual_dual, ← neg_neg (1 : ℤ), ← dual_scale, sup_le_iff]
    simp only [dual_le_dual, neg_neg, le_inf_iff, and_comm]
  rw [← Int.natCast_inj, gens_eq (dual_le_dual.2 h), gens_eq' h, this, level_dual, level_dual]; ring

namespace IsEigen

theorem below_prod (h : IsEigen α f) (x : ℂ) (N : ℕ) (A : Lat O K n) :
    ∑ B ∈ below N A, (∏ i ∈ range (gens B A), (1 - (residues O : ℂ) ^ i * x)) • f B = (heckeSeries (residues O) α⁻¹ x).coeff N • f A := by
  induction N using Nat.strong_induction_on generalizing x A with | _ N ih =>
  have key (x : ℂ) : ∑ B ∈ below N A, (∏ i ∈ range (gens B A), (1 - (residues O : ℂ) ^ i * x)) • f B -
      (heckeSeries (residues O) α⁻¹ x).coeff N • f A = ∑ B ∈ below N A, f B - (heckeSeries (residues O) α⁻¹ 0).coeff N • f A := by
    rw [sum_below_prod, heckeSeries, ratio, ← ratio_zero, ← heckeSeries, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_smul, ← sum_sub_distrib, sum_range_succ', sum_eq_zero fun k m => ?_]
    · simp [coeff_euler]
    have := ih (N - (k + 1)) (by grind) 0
    simp only [mul_zero, sub_zero, prod_const_one, one_smul] at this
    simp only [this, ← smul_sum, h.down, Polynomial.coeff_coe, coeff_euler_eq_heckeValue]
    module
  rw [← sub_eq_zero, key, ← key 1, sub_eq_zero, heckeSeries, ratio_one]
  cases N with
  | zero => simp [(gens_eq_zero le_rfl).2]
  | succ N =>
    rw [sum_eq_zero fun B m => ?_]
    · simp
    obtain ⟨l, e⟩ := mem_below.1 m
    have := (gens_eq_zero l).not.2 (by rintro rfl; omega)
    rw [prod_eq_zero (i := 0) (by grind) (by simp), zero_smul]

theorem below (h : IsEigen α f) (N : ℕ) (A : Lat O K n) : ∑ B ∈ below N A, f B = (heckeSeries (residues O) α⁻¹ 0).coeff N • f A := by
  simpa using h.below_prod 0 N A

theorem cyclicBelow (h : IsEigen α f) (ne : a ≠ 0) (A : Lat O K n) : ∑ B ∈ cyclicBelow a A, f B = cyclicValue (residues O) α⁻¹ a • f A := by
  have q1 := one_lt_residues O
  rw [cyclicValue, mul_smul, ← h.below_prod, Lat.cyclicBelow, sum_filter, smul_sum]
  refine sum_congr rfl fun B m => ?_
  obtain ⟨l, e⟩ := mem_below.1 m
  have := (gens_eq_zero l).not.2 (by rintro rfl; omega)
  split_ifs
  · rw [show gens B A = 1 by omega, prod_range_one, pow_zero, one_mul, inv_smul_smul₀]
    simp [sub_eq_zero, q1.ne']
  · rw [prod_eq_zero (i := 1) (by grind)] <;> simp [Nat.ne_zero_of_lt q1]

theorem above (h : IsEigen α f) (N : ℕ) (A : Lat O K n) : ∑ B ∈ above N A, f B = (heckeSeries (residues O) α 0).coeff N • f A := by
  refine .trans ?_ ((h.dual.below N A.dual).trans (by simp))
  exact sum_equiv dualEquiv (fun B => dual_mem_below.symm) (by simp)

theorem cyclicAbove (h : IsEigen α f) (ne : a ≠ 0) (A : Lat O K n) : ∑ B ∈ cyclicAbove a A, f B = cyclicValue (residues O) α a • f A := by
  refine .trans ?_ ((h.dual.cyclicBelow ne A.dual).trans (by simp))
  refine sum_equiv dualEquiv (fun B => ?_) (by simp)
  simp only [Lat.cyclicAbove, Lat.cyclicBelow, mem_filter, dualEquiv_apply, dual_mem_below]
  exact and_congr_right fun m => by rw [gens_dual (mem_above.1 m).1]

end IsEigen

end Lat

end RamanujanBound

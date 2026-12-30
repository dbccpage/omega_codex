import Gln.GaussianModel.Ramanujan.Primitive.Hecke

noncomputable section

namespace RamanujanBound.Primitive

open Finset Polynomial
open scoped PowerSeries

variable {n : ℕ} {β : Fin n → ℂ} {x : ℂ}

def euler (β : Fin n → ℂ) : ℂ[X] := ∏ i, (1 - C (β i) * X)

theorem coeff_euler (β : Fin n → ℂ) (k : ℕ) : (euler β).coeff k = (-1) ^ k * esym β k := by
  rw [← esym_smul, esym, powersetCard_eq_filter, sum_filter]
  simp only [euler, sub_eq_add_neg, ← neg_mul, ← C_neg, prod_one_add, prod_mul_distrib, ← map_prod, prod_const, finsetSum_coeff,
    coeff_C_mul_X_pow]
  simp [eq_comm]

@[simp] theorem euler_zero : euler (0 : Fin n → ℂ) = 1 := by simp [euler]

def ratio (x : ℂ) (β : Fin n → ℂ) : ℂ⟦X⟧ := (euler (x • β) : ℂ⟦X⟧) * (euler β : ℂ⟦X⟧)⁻¹

theorem inv_mul_euler (β : Fin n → ℂ) : (euler β : ℂ⟦X⟧)⁻¹ * (euler β : ℂ⟦X⟧) = 1 := PowerSeries.inv_mul_cancel _ (by simp [coeff_euler])

theorem ratio_mul_euler : ratio x β * (euler β : ℂ⟦X⟧) = (euler (x • β) : ℂ⟦X⟧) := by rw [ratio, mul_assoc, inv_mul_euler, mul_one]

@[simp] theorem ratio_one : ratio 1 β = 1 := by rw [ratio, one_smul, mul_comm, inv_mul_euler]

theorem ratio_zero : ratio 0 β = (euler β : ℂ⟦X⟧)⁻¹ := by simp [ratio]

theorem coeff_mul_series {Q : ℂ[X]} (d : Q.degree < n) (W : ℂ⟦X⟧) (l : ℕ) :
    ((Q : ℂ⟦X⟧) * W).coeff (n + l) = ∑ j ∈ range n, W.coeff (j + 1 + l) * Q.coeff (n - 1 - j) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_subset (s₁ := range n) (by simp; omega), ← sum_range_reflect]
  · refine sum_congr rfl fun j m => ?_
    rw [mul_comm, coeff_coe]; congr 3; grind
  · intro j _ m
    simp [coeff_eq_zero_of_degree_lt (d.trans_le (by simpa using m : (n : WithBot ℕ) ≤ j))]

theorem eq_zero_of_recurrence (ne : ∀ i, β i ≠ 0) (h : ∀ i j, β i ≠ x * β j) {c : ℕ → ℂ}
    (e : ∀ l, ∑ j ∈ range n, (ratio x β).coeff (j + 1 + l) * c j = 0) {j : ℕ} (hj : j < n) : c j = 0 := by
  let Q := PowerSeries.trunc n (.mk fun j => c (n - 1 - j))
  have d : Q.degree < n := PowerSeries.degree_trunc_lt ..
  have co {j} (hj : j < n) : Q.coeff (n - 1 - j) = c j := by
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk]; grind
  have poly : (PowerSeries.trunc n ((Q : ℂ⟦X⟧) * ratio x β) : ℂ⟦X⟧) = (Q : ℂ⟦X⟧) * ratio x β := by
    ext k
    rw [coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff, not_lt]
    intro le
    obtain ⟨l, rfl⟩ := Nat.le.dest le
    rw [coeff_mul_series d, ← e l]
    exact sum_congr rfl fun j m => by rw [co (mem_range.1 m)]
  have dvd : euler β ∣ Q * euler (x • β) := Dvd.intro_left (PowerSeries.trunc n ((Q : ℂ⟦X⟧) * ratio x β)) <| coe_injective _ <| by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, poly, mul_assoc, ratio_mul_euler]
  have cop : IsCoprime (euler β) (euler (x • β)) := .prod_left fun i _ => .prod_right fun j _ => by
    have := congr(C $(inv_mul_cancel₀ (sub_ne_zero.2 (h i j))))
    refine ⟨-C (β i - x * β j)⁻¹ * C (x * β j), C (β i - x * β j)⁻¹ * C (β i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_one] at this ⊢
    linear_combination this
  have top : (euler β).coeff n ≠ 0 := by simpa [coeff_euler, esym_top, prod_eq_zero_iff] using ne
  rw [← co hj, eq_zero_of_dvd_of_degree_lt (cop.dvd_of_dvd_mul_right dvd) (d.trans_le (le_degree_of_ne_zero top)), coeff_zero]

theorem exists_recurrence {i j : Fin n} (h : β i = x * β j) :
    ∃ c : ℕ → ℂ, c (n - 1) = 1 ∧ ∀ l, ∑ j ∈ range n, (ratio x β).coeff (j + 1 + l) * c j = 0 := by
  let Q (β : Fin n → ℂ) (i) : ℂ[X] := ∏ l ∈ univ.erase i, (1 - C (β l) * X)
  have d (β i) : (Q β i).degree < n := degree_le_natDegree.trans_lt <| Nat.cast_lt.2 <|
    (natDegree_prod_le ..).trans_lt <| (sum_le_card_nsmul _ _ 1 fun _ _ => by compute_degree).trans_lt (by simpa using i.pos)
  have split (β i) : euler β = Q β i * (1 - C (β i) * X) := (prod_erase_mul _ _ (mem_univ i)).symm
  have e : (Q β i : ℂ⟦X⟧) * ratio x β = (Q (x • β) j : ℂ⟦X⟧) := by
    refine mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (inv_mul_euler β)) ?_
    rw [mul_assoc, ratio_mul_euler, ← Polynomial.coe_mul, ← Polynomial.coe_mul, split β i, split _ j, h, mul_left_comm]; rfl
  refine ⟨fun k => (Q β i).coeff (n - 1 - k), by simp [Q, coeff_zero_prod], fun l => ?_⟩
  rw [← coeff_mul_series (d β i), e, coeff_coe]
  exact coeff_eq_zero_of_degree_lt ((d ..).trans_le (Nat.cast_le.2 (by omega)))

end RamanujanBound.Primitive

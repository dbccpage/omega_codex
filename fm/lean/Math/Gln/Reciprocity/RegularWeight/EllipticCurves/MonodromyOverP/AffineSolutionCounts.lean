import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
section

open Finset WeierstrassCurve
open scoped Classical

noncomputable section
namespace SemistableCompatibility.OrdinaryJCharGeFive

open DeRhamReciprocity.F.CubicFamilyPointCount DeRhamReciprocity.F.NodalCubicPointCount DeRhamReciprocity.F.WeierstrassPointCount

variable {K : Type} [Field K] [Fintype K]

theorem card_eq (A B : K × K → Prop) (u r₀ v t₀ : K) (hu : u ≠ 0)
    (h : ∀ x y, A (x, y) ↔ B (u ^ 2 * x + r₀, u ^ 3 * y + v * x + t₀)) :
    (univ.filter A).card = (univ.filter B).card := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  refine Finset.card_bij' (fun p _ => (u ^ 2 * p.1 + r₀, u ^ 3 * p.2 + v * p.1 + t₀))
    (fun q _ => ((q.1 - r₀) / u ^ 2, (q.2 - t₀ - v * ((q.1 - r₀) / u ^ 2)) / u ^ 3)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (h p.1 p.2).1 hp
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    rw [h]
    convert hq using 2
    · field_simp; ring
    · field_simp; ring
  · intro p _
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring
  · intro q _
    ext
    · simp only; field_simp; ring
    · simp only; field_simp; ring

theorem iffOf {a b c d : K} (k m : K) (hk : k ≠ 0) (hm : m ≠ 0) (h : (c - d) * m = k * (a - b)) :
    a = b ↔ c = d := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := c)]
  constructor
  · intro e; rw [e, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_right hm
  · intro e; rw [e, zero_mul] at h; exact (mul_eq_zero.1 h.symm).resolve_left hk

theorem ofJ_Δ {j : K} (h0 : j ≠ 0) (h1 : j ≠ 1728) : (ofJNe0Or1728 j).Δ ≠ 0 := by
  rw [ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.2 h1))

theorem exists_ordinary_j_of_two_three_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ j₀ : K, j₀ ≠ 0 ∧ j₀ ≠ 1728 ∧ ∃ N : ℕ, Nat.card (ofJNe0Or1728 j₀).toAffine.Point = N + 1 ∧ (N : K) ≠ 0 := by
  have h27 : (0 : K) ≠ -27 := by
    rw [ne_comm, neg_ne_zero, show (27 : K) = 3 ^ 3 by norm_num]
    exact pow_ne_zero _ h3
  have h6 : (3 : K) ≠ -3 := fun h => h3 (by
    have : (2 : K) * 3 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left h2)
  have hB : ∑ t ∈ ({0, -27} : Finset K), (fam 0 0 1 (-2) t : K) = -1 := by
    rw [sum_pair h27, fam_cast 0 0 1 (-2) 0 0 0 0 (fun x y => by constructor <;> intro e <;> linear_combination e),
      fam_cast 0 0 1 (-2) (-27) 0 3 9 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_one_of_double_root 0 0 0 (fun s => by ring), card_roots_eq_two_of_ne 0 9 3 (-3) (fun s => by ring) h6]
    norm_num
  obtain ⟨t, ht, hN⟩ := select 0 0 1 (-2) {0, -27} hB
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht27 : t + 27 ≠ 0 := fun h => ht (by simp [eq_neg_of_add_eq_zero_left h])
  have h1728 : (1728 : K) ≠ 0 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h46656 : (46656 : K) ≠ 0 := by
    rw [show (46656 : K) = 2 ^ 6 * 3 ^ 6 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h6' : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  obtain ⟨r, hr⟩ : ∃ r : K, r = -46656 / (t + 27) := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (neg_ne_zero.2 h46656) ht27
  have ht' : t = -27 * (r + 1728) / r := by
    rw [eq_div_iff hr0, hr]; field_simp; ring
  have hj0 : r + 1728 ≠ 0 := fun h => by
    have e : r + 1728 = 1728 * t / (t + 27) := by rw [hr]; field_simp; ring
    rw [e] at h
    exact div_ne_zero (mul_ne_zero h1728 ht0) ht27 h
  have hj1 : r + 1728 ≠ 1728 := fun h => hr0 (by linear_combination h)
  refine ⟨r + 1728, hj0, hj1, fam 0 0 1 (-2) t, ?_, hN⟩
  rw [card_pt _ (ofJ_Δ hj0 hj1), fam]
  congr 1
  refine card_eq _ _ (6 / r) 3 (108 / r ^ 2) 0 (div_ne_zero h6' hr0) fun x y => ?_
  simp only [Affine.equation_iff, ofJNe0Or1728]
  refine iffOf 46656 (r ^ 6) h46656 (pow_ne_zero _ hr0) ?_
  subst ht'
  field_simp
  ring

end SemistableCompatibility.OrdinaryJCharGeFive

end
end
section

open Finset WeierstrassCurve
open scoped Classical

noncomputable section
namespace SemistableCompatibility.OrdinaryJCharTwoThree

open DeRhamReciprocity.F.CubicFamilyPointCount DeRhamReciprocity.F.NodalCubicPointCount DeRhamReciprocity.F.WeierstrassPointCount SemistableCompatibility.OrdinaryJCharGeFive

variable {K : Type} [Field K] [Fintype K]

theorem exists_ordinary_j_of_char_two (h2 : (2 : K) = 0) :
    ∃ j₀ : K, j₀ ≠ 0 ∧ j₀ ≠ 1728 ∧ ∃ N : ℕ, Nat.card (ofJNe0Or1728 j₀).toAffine.Point = N + 1 ∧ (N : K) ≠ 0 := by
  have hB : ∑ t ∈ ({0} : Finset K), (fam 1 0 0 1 t : K) = -1 := by
    rw [sum_singleton, fam_cast 1 0 0 1 0 1 0 0 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_two_of_ne 1 0 0 (-1) (fun s => by ring) (neg_ne_zero.mpr one_ne_zero).symm]
    norm_num
  obtain ⟨t, ht, hN⟩ := select 1 0 0 1 {0} hB
  have ht0 : t ≠ 0 := fun h => ht (mem_singleton.mpr h)
  have h1728 : (1728 : K) = 0 := by rw [show (1728 : K) = 2 * 864 by norm_num, h2, zero_mul]
  have h36 : (36 : K) = 0 := by rw [show (36 : K) = 2 * 18 by norm_num, h2, zero_mul]
  obtain ⟨j, hj⟩ : ∃ j : K, t * j = 1 := ⟨t⁻¹, mul_inv_cancel₀ ht0⟩
  have hj0 : j ≠ 0 := fun h => one_ne_zero (by rw [← hj, h, mul_zero])
  have hj1 : j ≠ 1728 := by rwa [h1728]
  refine ⟨j, hj0, hj1, fam 1 0 0 1 t, ?_, hN⟩
  rw [card_pt _ (ofJ_Δ hj0 hj1), fam]
  congr 1
  refine card_eq _ _ t 0 0 0 ht0 fun x y => ?_
  simp only [Affine.equation_iff, ofJNe0Or1728]
  rw [h1728, h36]
  refine iffOf (t ^ 6) 1 (pow_ne_zero _ ht0) one_ne_zero ?_
  linear_combination (-(t ^ 5 * x * y + t * ((t * j) ^ 4 + (t * j) ^ 3 + (t * j) ^ 2 + t * j + 1))) * hj + (-t) * h2

theorem exists_ordinary_j_of_char_three (h3 : (3 : K) = 0) :
    ∃ j₀ : K, j₀ ≠ 0 ∧ j₀ ≠ 1728 ∧ ∃ N : ℕ, Nat.card (ofJNe0Or1728 j₀).toAffine.Point = N + 1 ∧ (N : K) ≠ 0 := by
  have hne : (1 : K) ≠ -1 := fun h => one_ne_zero (α := K) (by linear_combination h3 - h)
  have hB : ∑ t ∈ ({0} : Finset K), (fam 0 1 0 1 t : K) = -1 := by
    rw [sum_singleton, fam_cast 0 1 0 1 0 0 0 1 (fun x y => by constructor <;> intro e <;> linear_combination e),
      card_roots_eq_two_of_ne 0 1 1 (-1) (fun s => by ring) hne]
    norm_num
  obtain ⟨t, ht, hN⟩ := select 0 1 0 1 {0} hB
  have ht0 : t ≠ 0 := fun h => ht (mem_singleton.mpr h)
  have h1728 : (1728 : K) = 0 := by rw [show (1728 : K) = 3 * 576 by norm_num, h3, zero_mul]
  have h36 : (36 : K) = 0 := by rw [show (36 : K) = 3 * 12 by norm_num, h3, zero_mul]
  obtain ⟨j, hj⟩ : ∃ j : K, t * j = -1 := ⟨-t⁻¹, by rw [mul_neg, mul_inv_cancel₀ ht0]⟩
  have hj0 : j ≠ 0 := fun h => one_ne_zero (α := K) (by rw [← neg_neg (1 : K), ← hj, h, mul_zero, neg_zero])
  have hj1 : j ≠ 1728 := by rwa [h1728]
  refine ⟨j, hj0, hj1, fam 0 1 0 1 t, ?_, hN⟩
  rw [card_pt _ (ofJ_Δ hj0 hj1), fam]
  congr 1
  refine card_eq _ _ (-t) 0 (-t ^ 2) 0 (neg_ne_zero.2 ht0) fun x y => ?_
  simp only [Affine.equation_iff, ofJNe0Or1728]
  rw [h1728, h36]
  refine iffOf (t ^ 6) 1 (pow_ne_zero _ ht0) one_ne_zero ?_
  linear_combination (t ^ 5 * x * y) * h3 +
    (-(t ^ 5 * x * y + t * ((t * j) ^ 4 - (t * j) ^ 3 + (t * j) ^ 2 - t * j + 1))) * hj

end SemistableCompatibility.OrdinaryJCharTwoThree

end
end

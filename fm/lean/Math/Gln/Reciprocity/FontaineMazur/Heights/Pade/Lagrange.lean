import Mathlib

open Finset Polynomial
noncomputable section
namespace FontaineMazurTheory.Heights

namespace PadeSections

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R] [CharZero R]

theorem pow_dvd_of_weights (S : Finset ι) (e : ι → ℕ) (inj : Set.InjOn e S) (c : ι → R) (w : R)
    (hc : ∀ i ∈ S, w = (∏ j ∈ S.erase i, ((e i : R) - e j)) * c i) :
    (X - C 1) ^ (#S - 1) ∣ ∑ i ∈ S, C (c i) * X ^ e i := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro k hk
  simp only [Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, finsetSum_coeff, coeff_C_mul, map_one,
    coeff_X_add_one_pow]
  let L := FractionRing R
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective R L)
  have inj' : Set.InjOn (fun i => (e i : L)) S := Nat.cast_injective.comp_injOn inj
  have key := Lagrange.coeff_eq_sum inj' (P := descPochhammer L k) (by
    refine degree_le_natDegree.trans_lt ?_
    rw [descPochhammer_natDegree]
    exact_mod_cast (by omega : k < #S))
  rw [coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree])] at key
  apply IsFractionRing.injective R L
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero : (k.factorial : L) ≠ 0)
  rw [map_zero, mul_zero, ← mul_zero (algebraMap R L w), key, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ne : ∏ j ∈ S.erase i, ((e i : L) - e j) ≠ 0 := prod_ne_zero_iff.2 fun j hj h =>
    (mem_erase.1 hj).1 (inj' hi (mem_erase.1 hj).2 (sub_eq_zero.1 h)).symm
  rw [hc i hi, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [map_mul, map_prod, map_sub, map_natCast, Nat.cast_mul]
  rw [mul_comm (∏ _ ∈ _, _), mul_assoc, mul_div_cancel₀ _ ne, Nat.cast_mul, mul_left_comm]

variable {P : ℕ} [hP : Fact P.Prime]

theorem isUnit_intCast {a : ℤ} (h : ¬(P : ℤ) ∣ a) : IsUnit (a : ℤ_[P]) := by
  by_contra c
  exact h ((PadicInt.norm_int_lt_one_iff_dvd a).1 (PadicInt.not_isUnit_iff.1 c))

theorem isUnit_natCast {a : ℕ} (h : ¬P ∣ a) : IsUnit (a : ℤ_[P]) := by
  simpa using isUnit_intCast (P := P) (a := a) (by exact_mod_cast h)

theorem associated_sub {a b : ℕ} (ne : a ≠ b) (ha : a < P ^ 2) (hb : b < P ^ 2) :
    Associated ((a : ℤ_[P]) - b) ((P : ℤ_[P]) ^ if b ≡ a [MOD P] then 1 else 0) := by
  rw [show (a : ℤ_[P]) - b = ((a - b : ℤ) : ℤ_[P]) by simp]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h.dvd
    rw [hk, Int.cast_mul, Int.cast_natCast, pow_one]
    refine associated_mul_unit_left _ _ (isUnit_intCast ?_)
    rintro ⟨m, rfl⟩
    have : b ≡ a [MOD P ^ 2] := Nat.modEq_iff_dvd.2 ⟨m, by rw [hk]; push_cast; ring⟩
    exact ne (this.eq_of_lt_of_lt hb ha).symm
  · rw [pow_zero, associated_one_iff_isUnit]
    exact isUnit_intCast fun d => h (Nat.modEq_iff_dvd.2 d)

theorem count_exponents {t : ℕ} (ht : P = 4 * t + 1) (N x : ℕ) {m : ℕ} (hx : m ≡ 4 * x [MOD P]) :
    ∑ j ∈ range N ×ˢ range 2, (if 4 * j.1 + j.2 ≡ m [MOD P] then 1 else 0) =
      2 * (N / P) + (if x % P < N % P then 1 else 0) + if (x + t) % P < N % P then 1 else 0 := by
  have count (y) : ∑ j ∈ range N, (if j ≡ y [MOD P] then 1 else 0) =
      N / P + if y % P < N % P then 1 else 0 := by
    rw [← Nat.count_modEq_card _ hP.out.pos, Nat.count_eq_card_filter_range, card_filter]
  have z : (4 * t + 1 : ZMod P) = 0 := by simpa using (congrArg (Nat.cast : ℕ → ZMod P) ht).symm
  rw [← ZMod.natCast_eq_natCast_iff] at hx
  have e₀ (j : ℕ) : 4 * j + 0 ≡ m [MOD P] ↔ j ≡ x [MOD P] := by
    simp only [← ZMod.natCast_eq_natCast_iff, hx]
    push_cast
    exact ⟨fun h => by linear_combination -(t : ZMod P) * h + (j - x : ZMod P) * z, fun h => by
      linear_combination 4 * h⟩
  have e₁ (j : ℕ) : 4 * j + 1 ≡ m [MOD P] ↔ j ≡ x + t [MOD P] := by
    simp only [← ZMod.natCast_eq_natCast_iff, hx]
    push_cast
    exact ⟨fun h => by linear_combination -(t : ZMod P) * h + (j - x : ZMod P) * z, fun h => by
      linear_combination 4 * h + z⟩
  rw [sum_product_right, sum_range_succ, sum_range_one]
  simp only [e₀, e₁, count]
  ring

theorem exists_coefficients {t : ℕ} (ht : P = 4 * t + 1) {u : ℕ} (small : 4 * u + 1 < P ^ 2) :
    ∃ c : ℕ × ℕ → ℤ_[P], c (0, 0) = 1 ∧
      c (0, 1) ∣ (P : ℤ_[P]) ^ (if t ≤ u % P ∧ u % P ≤ 3 * t then 1 else 0) ∧
      (X - C 1) ^ (2 * u + 1) ∣ ∑ i ∈ range (u + 1) ×ˢ range 2, C (c i) * X ^ (4 * i.1 + i.2) := by
  set S := range (u + 1) ×ˢ range 2 with hS
  let e (i : ℕ × ℕ) := 4 * i.1 + i.2
  have two := hP.out.two_le
  have mem {i} : i ∈ S ↔ i.1 < u + 1 ∧ i.2 < 2 := by simp only [hS, mem_product, mem_range]
  have inj : Set.InjOn e S := fun i hi j hj (h : 4 * i.1 + i.2 = 4 * j.1 + j.2) => by
    have := mem.1 hi; have := mem.1 hj
    ext <;> omega
  have lt {i} (hi : i ∈ S) : e i < P ^ 2 := by have := mem.1 hi; simp only [e]; omega
  let w (i) : ℤ_[P] := ∏ j ∈ S.erase i, ((e i : ℤ_[P]) - e j)
  let k (i) := ∑ j ∈ S.erase i, if e j ≡ e i [MOD P] then 1 else 0
  have assoc {i} (hi : i ∈ S) : Associated (w i) ((P : ℤ_[P]) ^ k i) := by
    rw [← prod_pow_eq_pow_sum]
    exact Associated.prod _ _ _ fun j hj => associated_sub
      (fun h => (mem_erase.1 hj).1 (inj hi (mem_erase.1 hj).2 h).symm) (lt hi) (lt (mem_erase.1 hj).2)
  have ne {i} (hi : i ∈ S) : w i ≠ 0 :=
    (assoc hi).ne_zero_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hP.out.ne_zero))
  have value {i} (hi : i ∈ S) (x) (hx : x = i.1 + i.2 * (3 * t + 1)) : k i + 1 = 2 * ((u + 1) / P) +
      (if x % P < (u + 1) % P then 1 else 0) + if (x + t) % P < (u + 1) % P then 1 else 0 := by
    rw [← count_exponents ht (u + 1) x (m := e i)
      (Nat.modEq_iff_dvd.2 ⟨3 * i.2, by rw [hx, ht]; simp only [e]; push_cast; ring⟩),
      ← sum_erase_add _ _ hi, if_pos (Nat.ModEq.refl (e i))]
  have m₀ : (0, 0) ∈ S := mem.2 (by simp)
  have m₁ : (0, 1) ∈ S := mem.2 (by simp)
  have v₀ := value m₀ 0 (by simp)
  have v₁ := value m₁ (3 * t + 1) (by simp)
  have tP : t % P = t := Nat.mod_eq_of_lt (by omega)
  rw [Nat.zero_mod, zero_add, tP] at v₀
  rw [Nat.mod_eq_of_lt (a := 3 * t + 1) (by omega), show 3 * t + 1 + t = P by omega, Nat.mod_self] at v₁
  have dvd (i) (hi : i ∈ S) : w i ∣ w (0, 0) := by
    refine (assoc hi).dvd.trans ((pow_dvd_pow _ ?_).trans (assoc m₀).symm.dvd)
    have v := value hi _ rfl
    generalize i.1 + i.2 * (3 * t + 1) = x at v
    have := Nat.add_mod_add_ite x t P
    rw [tP] at this
    split_ifs at v v₀ this <;> omega
  choose! c hc using dvd
  refine ⟨c, mul_left_cancel₀ (ne m₀) (by rw [← hc _ m₀, mul_one]), ?_, ?_⟩
  · rw [← mul_dvd_mul_iff_left (ne m₁), ← hc _ m₁]
    refine (assoc m₀).dvd.trans (dvd_trans ?_ (mul_dvd_mul_right (assoc m₁).symm.dvd _))
    rw [← pow_add]
    refine pow_dvd_pow _ ?_
    have := Nat.add_mod_add_ite u 1 P
    have := Nat.mod_lt u hP.out.pos
    rw [Nat.mod_eq_of_lt (a := 1) two] at *
    split_ifs at * <;> omega
  · have := pow_dvd_of_weights S e inj c _ hc
    rwa [show #S - 1 = 2 * u + 1 by simp only [hS, card_product, card_range]; omega] at this

end PadeSections

end FontaineMazurTheory.Heights

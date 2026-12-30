import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section

open Finset

namespace FontaineMazurTheory.Traces.Deficiency

variable {I A : Type*} [Fintype I] [CommRing A]

def elem (z : I → A) (m : ℕ) : A := ∑ t ∈ powersetCard m univ, ∏ i ∈ t, z i

@[simp] theorem elem_zero (z : I → A) : elem z 0 = 1 := by simp [elem]

theorem elem_card (z : I → A) : elem z (Fintype.card I) = ∏ i, z i := by
  rw [elem, ← card_univ, powersetCard_self, sum_singleton]

theorem elem_apply {T : Type*} (z : I → T → A) (m : ℕ) (t : T) : elem z m t = elem (z · t) m := by
  simp [elem]

theorem elem_mul (c : A) (z : I → A) (m : ℕ) : elem (c * z ·) m = c ^ m * elem z m := by
  rw [elem, elem, mul_sum]
  exact sum_congr rfl fun t ht => by rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 ht).2]

theorem prod_one_add_mul (c : A) (z : I → A) :
    ∏ i, (1 + c * z i) = ∑ m ∈ range (Fintype.card I + 1), c ^ m * elem z m := by
  rw [prod_one_add, sum_powerset]
  exact sum_congr rfl fun m _ => elem_mul c z m

theorem elem_mem {K : Type*} [Field K] [CharZero K] [Algebra K A] (S : Subalgebra K A) {z : I → A}
    (h : ∀ k ≠ 0, ∑ i, z i ^ k ∈ S) (m : ℕ) : elem z m ∈ S := by
  induction m using Nat.strong_induction_on with | _ m ih
  obtain rfl | ne := eq_or_ne m 0
  · simp
  have eval (k) : MvPolynomial.aeval z (MvPolynomial.esymm I K k) = elem z k := by
    simp [MvPolynomial.esymm, elem]
  have newton := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum I K m)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, eval, MvPolynomial.psum,
    MvPolynomial.aeval_X] at newton
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero (R := K) |>.2 ne) (elem z m), Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul, newton]
  refine S.smul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha => ?_)) _
  rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ ha.2)) (h _ (by omega))

variable {z : I → ℂ}

theorem norm_elem_le {y : ℝ} (hy : 0 ≤ y) (h : ∀ i, ‖z i‖ ≤ y) (m : ℕ) :
    ‖elem z m‖ ≤ 2 ^ Fintype.card I * y ^ m := by
  refine (norm_sum_le_of_le (n := fun _ => y ^ m) _ fun t ht => ?_).trans ?_
  · rw [norm_prod, ← (mem_powersetCard.1 ht).2, ← prod_const]
    gcongr with i
    exact h i
  · rw [sum_const, card_powersetCard, nsmul_eq_mul]
    gcongr
    exact_mod_cast Nat.choose_le_two_pow _ _

theorem norm_prod_le_mul_pow {H : ℝ} (hH : 1 ≤ H) (h : ∀ i, ‖z i‖ ≤ H) (i : I) :
    ‖∏ i, z i‖ ≤ ‖z i‖ * H ^ Fintype.card I := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i), norm_mul, norm_prod]
  gcongr
  calc _ ≤ ∏ _j ∈ univ.erase i, H := by gcongr with j; exact h j
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hH (card_le_univ _)

def test (z : I → ℂ) : ℝ := ∑ m ∈ range (Fintype.card I), ‖elem z (m + 1)‖ ^ 2

theorem test_nonneg (z : I → ℂ) : 0 ≤ test z := by unfold test; positivity

theorem test_le {y B : ℝ} (hy : 0 ≤ y) (h : ∀ i, ‖z i‖ ≤ y)
    (hB : ∀ m < Fintype.card I, y ^ (m + 1) ≤ B) :
    test z ≤ Fintype.card I * (2 ^ Fintype.card I) ^ 2 * B ^ 2 :=
  calc _ ≤ ∑ _m ∈ range (Fintype.card I), (2 ^ Fintype.card I * B) ^ 2 := by
        unfold test
        gcongr with m hm
        grw [norm_elem_le hy h, hB m (mem_range.1 hm)]
    _ = _ := by simp; ring

theorem one_le_test {i : I} (h : Fintype.card I + 1 ≤ ‖z i‖) : 1 ≤ test z := by
  by_contra! small
  have one : 1 ≤ ‖z i‖ := le_trans (by simp) h
  have ne : z i ≠ 0 := norm_pos_iff.1 (by linarith)
  have zero := prod_one_add_mul (-(z i)⁻¹) z
  rw [prod_eq_zero (mem_univ i) (by simp [ne]), sum_range_succ', pow_zero, elem_zero, mul_one,
    eq_comm, add_eq_zero_iff_eq_neg] at zero
  have : ‖(-1 : ℂ)‖ ≤ ∑ _m ∈ range (Fintype.card I), ‖z i‖⁻¹ * 1 := by
    rw [← zero]
    refine norm_sum_le_of_le _ fun m hm => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_inv]
    gcongr
    · exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ one) m.succ_ne_zero
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 <|
        (single_le_sum (f := fun m => ‖elem z (m + 1)‖ ^ 2) (fun _ _ => by positivity) hm).trans small.le
  simp only [norm_neg, norm_one, sum_const, card_range, nsmul_eq_mul, mul_one] at this
  rw [le_mul_inv_iff₀ (by linarith)] at this
  linarith

theorem one_le_norm_mul_pow (integral : ∀ i, IsIntegral ℤ (z i))
    (rational : ∀ k, ∑ i, z i ^ k ∈ (⊥ : Subalgebra ℚ ℂ)) {H : ℝ} (hH : 1 ≤ H) (h : ∀ i, ‖z i‖ ≤ H)
    {i : I} (ne : z i ≠ 0) : 1 ≤ ‖z i‖ * H ^ Fintype.card I := by
  classical
  obtain ⟨q, hq⟩ : ∏ j : {j // z j ≠ 0}, z j ∈ Set.range (algebraMap ℚ ℂ) := by
    rw [← Algebra.mem_bot, ← elem_card]
    refine elem_mem _ (fun k hk => ?_) _
    rw [← sum_subtype (univ.filter (z · ≠ 0)) (by simp) (z · ^ k), sum_filter_of_ne (by simp [hk])]
    exact rational k
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 <|
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1
      (hq ▸ IsIntegral.prod _ fun j _ => integral j.1 : IsIntegral ℤ (algebraMap ℚ ℂ q))
  replace hq : (n : ℂ) = ∏ j : {j // z j ≠ 0}, z j := by simpa using hq
  have nonzero : (n : ℂ) ≠ 0 := hq ▸ prod_ne_zero_iff.2 fun j _ => j.2
  calc 1 ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs (mod_cast nonzero)
    _ ≤ ‖z i‖ * H ^ Fintype.card {j // z j ≠ 0} :=
        hq ▸ norm_prod_le_mul_pow (z := fun j : {j // z j ≠ 0} => z j) hH (fun j => h j) ⟨i, ne⟩
    _ ≤ _ := by gcongr; exact Fintype.card_subtype_le _

end FontaineMazurTheory.Traces.Deficiency

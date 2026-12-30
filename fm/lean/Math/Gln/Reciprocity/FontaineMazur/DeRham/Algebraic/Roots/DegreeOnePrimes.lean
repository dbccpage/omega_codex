import Gln.ForMathlib.LFunction.Artin.Chebotarev
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Main

noncomputable section

open Finset Real NumberField LSeries Module

namespace FontaineMazurTheory.DeRham.Algebraic.Roots

def share (j l : ℕ) : ℝ := ArithmeticFunction.vonMangoldt l * (log l ^ (10 * j) / (10 * j).factorial / l ^ 2)

theorem share_nonneg (j l : ℕ) : 0 ≤ share j l :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

variable {F : Type} [Field F] [NumberField F] {j : ℕ}

theorem vonMangoldt_nonneg (n : ℕ) : 0 ≤ vonMangoldt F n := sum_nonneg fun x _ => x.1.logNorm_pos.le

theorem abs_smoothedCount_le (large : 100 ≤ j) (h : log |(discr F : ℝ)| ≤ 2 ^ j) {k : ℕ} (ge : 10 * j ≤ k)
    (le : k ≤ 10 * j + 1) : |smoothedCount (vonMangoldt F) k - 1| ≤ 1 / 100 := by
  refine ((riemannHypothesis F).abs_smoothedCount_sub_one_le k).trans ?_
  have ne : (discr F : ℝ) ≠ 0 := mod_cast discr_ne_zero F
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ j := pow_le_pow_right₀ one_le_two large
  have h1 : (k + 1 : ℝ) ≤ 10 * 2 ^ j := by have := j.lt_two_pow_self; norm_cast; omega
  have h2 : log (10 * |(discr F : ℝ)| ^ 2) ≤ 3 * 2 ^ j := by
    rw [log_mul (by norm_num) (by positivity), log_pow]
    have := log_le_self (x := 10) (by norm_num)
    push_cast; linarith
  have h3 : ((2 : ℝ) ^ j) ^ 3 ≤ (5 / 4) ^ k := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) ge)
    rw [pow_right_comm, pow_mul]
    gcongr ?_ ^ j; norm_num
  rw [div_le_iff₀ (by positivity)]
  grw [h2, h1, ← h3]
  nlinarith [sq_nonneg ((2 : ℝ) ^ j)]

theorem exists_hom_of_vonMangoldt_ne_zero {l : ℕ} (prime : l.Prime) (h : vonMangoldt F l ≠ 0) :
    Nonempty (𝓞 F →+* ZMod l) := by
  obtain ⟨⟨v, i⟩, mem, -⟩ := exists_ne_zero_of_sum_ne_zero h
  have card : Nat.card (𝓞 F ⧸ v.asIdeal) = l := (prime.pow_eq_iff.1 (mem_primePowersOfNorm.1 mem)).1
  have := Nat.finite_of_card_ne_zero (card ▸ prime.ne_zero)
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  exact ⟨(ZMod.ringEquivOfPrime _ prime (Fintype.card_eq_nat_card.trans card)).symm.toRingHom.comp
    (Ideal.Quotient.mk _)⟩

theorem le_sum_share (large : 100 ≤ j) (h : log |(discr F : ℝ)| ≤ 2 ^ j) (degree : 1000 * finrank ℚ F * j ≤ 2 ^ j)
    {P : ℕ → Prop} (few : OutsideFewPrimes (2 ^ j) P) {s : Finset ℕ}
    (mem : ∀ l ≤ 2 ^ (18 * j), l.Prime → P l → Nonempty (𝓞 F →+* ZMod l) → l ∈ s) :
    1 / 10 ≤ finrank ℚ F * ∑ l ∈ s, share j l := by
  classical
  set a : ℕ → ℝ := fun n => if n ∈ s then 0 else vonMangoldt F n with ha
  have nonneg n : 0 ≤ a n := ite_nonneg le_rfl (vonMangoldt_nonneg n)
  have le n : a n ≤ vonMangoldt F n := by have := vonMangoldt_nonneg (F := F) n; grind
  have bigO : (fun n => (a n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
    (Asymptotics.isBigO_of_le _ fun n => by
      simpa [abs_of_nonneg, nonneg, vonMangoldt_nonneg] using le n).trans (isBigO_vonMangoldt F)
  have sum k := (hasSum_smoothedCount_and_iteratedDeriv_eq bigO k).1
  have sum' k := (hasSum_smoothedCount_and_iteratedDeriv_eq (isBigO_vonMangoldt F) k).1
  have hj : (100 : ℝ) ≤ j := mod_cast large
  have markov := smoothedCount_le_sum_Ioc_add bigO nonneg (k := 10 * j) (N := 2 ^ (18 * j)) (θ := 0.81)
    (by norm_num) (by positivity) (by push_cast; rw [log_pow]; push_cast; nlinarith [log_two_gt_d9])
  have next := hasSum_le (fun n => mul_le_mul_of_nonneg_right (le n) (by positivity)) (sum (10 * j + 1)) (sum' _)
  have split : smoothedCount (vonMangoldt F) (10 * j) - smoothedCount a (10 * j) ≤
      finrank ℚ F * ∑ l ∈ s, share j l := by
    rw [((sum' _).sub (sum _)).unique (hasSum_sum_of_ne_finset_zero (s := s) fun n hn => by simp [ha, hn]), mul_sum]
    refine sum_le_sum fun n hn => ?_
    simp only [ha, hn, if_true, zero_mul, sub_zero, share, ← mul_assoc]
    gcongr; exact vonMangoldt_le F n
  have rest : (∑ n ∈ Ioc 0 (2 ^ (18 * j)), a n) / 2 ^ (10 * j) ≤ 1 / 20 := by
    have key := few.sum_vonMangoldt_le_card_primes_mul_log (x := (2 ^ (18 * j) : ℕ))
      (mod_cast Nat.one_le_two_pow) (S := {n ∈ Ioc 0 (2 ^ (18 * j)) | a n ≠ 0})
      (by rw [Nat.floor_natCast]; exact filter_subset _ _)
    rw [(filter_eq_empty_iff (p := fun p => p.Prime ∧ P p)).2] at key
    · have root : √((2 : ℝ) ^ (18 * j)) = 2 ^ (9 * j) := by rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]; ring
      have : (2 : ℝ) ^ j ≤ 2 ^ (9 * j) * j :=
        (pow_le_pow_right₀ one_le_two (by omega)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
      push_cast [card_empty, root, log_pow] at key
      grw [show log 2 ≤ 1 by linarith [log_two_lt_d9], this] at key
      have degree : (1000 * finrank ℚ F * j : ℝ) ≤ 2 ^ j := mod_cast degree
      rw [div_le_iff₀ (by positivity), ← sum_filter_ne_zero, show (2 : ℝ) ^ (10 * j) = 2 ^ (9 * j) * 2 ^ j by ring]
      grw [sum_le_sum fun n _ => (le n).trans (vonMangoldt_le F n), ← mul_sum, key, ← degree]
      have : (0 : ℝ) ≤ 2 ^ (9 * j) * finrank ℚ F * j := by positivity
      linarith
    · simp only [mem_filter, mem_Ioc, ha, ne_eq, ite_eq_left_iff, Classical.not_imp]
      exact fun l ⟨hl, out, ne⟩ ⟨prime, hP⟩ => out (mem l hl.2 prime hP (exists_hom_of_vonMangoldt_ne_zero prime ne))
  have first := abs_le.1 (abs_smoothedCount_le large h le_rfl (by omega))
  have second := abs_le.1 (abs_smoothedCount_le large h (by omega) le_rfl)
  linarith [first.1, second.2]

theorem sum_share_le (large : 100 ≤ j) (s : Finset ℕ) : ∑ l ∈ s, share j l ≤ 2 := by
  have sum := (hasSum_smoothedCount_and_iteratedDeriv_eq (isBigO_vonMangoldt ℚ) (10 * j)).1
  have near := abs_le.1 (abs_smoothedCount_le (F := ℚ) large (by simp) le_rfl (by omega))
  conv at sum => enter [1, n]; rw [Weil.Zeta.vonMangoldt_rat]
  linarith [sum_le_hasSum (f := share j) s (fun l _ => share_nonneg j l) sum, near.2]

end FontaineMazurTheory.DeRham.Algebraic.Roots

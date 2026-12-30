import Gln.Reciprocity.FontaineMazur.Character.Defs

noncomputable section

open Complex Filter Topology

namespace FontaineMazurTheory.Character

namespace Euler

variable {c : ℕ → ℂ} {p f : ℕ} {s : ℂ} {C x : ℝ}

def term (c : ℕ → ℂ) (p : ℕ) (s : ℂ) (j : ℕ) : ℂ := c (j + 1) * (p : ℂ) ^ (-((j + 1) * s)) / (j + 1)

def localLog (c : ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ := ∑' j, term c p s j

theorem eulerProduct_eq (b : ℕ → ℕ → ℂ) (s : ℂ) :
    eulerProduct b s = exp (∑' p : Nat.Primes, localLog (b p) p s) := rfl

theorem term_eq (j : ℕ) : term c p s j = c (j + 1) * ((p : ℂ) ^ (-s)) ^ (j + 1) / (j + 1 : ℕ) := by
  rw [term, ← cpow_nat_mul, mul_neg]
  push_cast
  rfl

theorem rpow_neg_lt_one (hp : p.Prime) (hx : 0 < x) : (p : ℝ) ^ (-x) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos hx)

theorem norm_term_le (hp : p.Prime) (hc : ∀ j > 0, ‖c j‖ ≤ C) (hx : x ≤ s.re) (j : ℕ) :
    ‖term c p s j‖ ≤ C * (p : ℝ) ^ (-x) * ((p : ℝ) ^ (-x)) ^ j := by
  have hC := (norm_nonneg _).trans (hc 1 one_pos)
  have one : (1 : ℝ) ≤ p := mod_cast hp.one_le
  rw [term_eq, norm_div, norm_mul, norm_pow, norm_natCast_cpow_of_pos hp.pos, neg_re, norm_natCast,
    mul_assoc, ← pow_succ']
  refine (div_le_self (by positivity) (mod_cast j.succ_pos)).trans ?_
  gcongr
  exact hc _ j.succ_pos

theorem hasSum_bound (hp : p.Prime) (hx : 0 < x) (C : ℝ) :
    HasSum (fun j : ℕ => C * (p : ℝ) ^ (-x) * ((p : ℝ) ^ (-x)) ^ j)
      (C * (p : ℝ) ^ (-x) * (1 - (p : ℝ) ^ (-x))⁻¹) :=
  (hasSum_geometric_of_lt_one (by positivity) (rpow_neg_lt_one hp hx)).mul_left _

theorem summable_term (hp : p.Prime) (hc : ∀ j > 0, ‖c j‖ ≤ C) (hs : 0 < s.re) : Summable (term c p s) :=
  (hasSum_bound hp hs C).summable.of_norm_bounded (norm_term_le hp hc le_rfl)

theorem differentiableAt_localLog (hp : p.Prime) (hc : ∀ j > 0, ‖c j‖ ≤ C) (hs : 0 < s.re) :
    DifferentiableAt ℂ (localLog c p) s := by
  have isOpen : IsOpen {z : ℂ | s.re / 2 < z.re} := isOpen_lt continuous_const continuous_re
  refine (differentiableOn_tsum_of_summable_norm (F := fun j z => term c p z j)
    (hasSum_bound hp (half_pos hs) C).summable (fun j => Differentiable.differentiableOn ?_) isOpen
    fun j z hz => norm_term_le hp hc (le_of_lt hz) j).differentiableAt (isOpen.mem_nhds (half_lt_self hs))
  exact ((Differentiable.const_cpow (by fun_prop) (.inl (mod_cast hp.ne_zero))).const_mul _).div_const _

theorem norm_localLog_le (hp : p.Prime) (hc : ∀ j > 0, ‖c j‖ ≤ C) (hs : 1 < s.re) :
    ‖localLog c p s‖ ≤ C * (2 * (p : ℝ) ^ (-s.re)) := by
  have hC := (norm_nonneg _).trans (hc 1 one_pos)
  have half : (p : ℝ) ^ (-s.re) ≤ 2⁻¹ := calc
    _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) (by linarith)
    _ ≤ _ := by rw [Real.rpow_neg_one]; exact inv_anti₀ two_pos (mod_cast hp.two_le)
  refine (tsum_of_norm_bounded (hasSum_bound hp (one_pos.trans hs) C) (norm_term_le hp hc le_rfl)).trans ?_
  rw [mul_comm 2, ← mul_assoc]
  gcongr
  exact inv_le_of_inv_le₀ two_pos (by linarith)

theorem summable_bound (hs : 1 < s.re) (C : ℝ) :
    Summable fun p : Nat.Primes => C * (2 * ((p : ℕ) : ℝ) ^ (-s.re)) :=
  ((Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2).mul_left C

theorem summable_localLog {b : ℕ → ℕ → ℂ} (hb : ∀ p, p.Prime → ∀ j > 0, ‖b p j‖ ≤ C) (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => localLog (b p) p s :=
  (summable_bound hs C).of_norm_bounded fun p => norm_localLog_le p.2 (hb p p.2) hs

def powerSum {k : Type} [Field k] (f : ℕ) (Z : Multiset k) (j : ℕ) : k :=
  if f ∣ j then (Z.map (· ^ (j / f))).sum else 0

theorem powerSum_mul {k : Type} [Field k] (hf : 0 < f) (Z : Multiset k) (n : ℕ) :
    powerSum f Z (f * n) = (Z.map (· ^ n)).sum := by
  rw [powerSum, if_pos (dvd_mul_right f n), Nat.mul_div_cancel_left n hf]

theorem norm_powerSum_le {Z : Multiset ℂ} (hZ : ∀ z ∈ Z, ‖z‖ ≤ 1) (j : ℕ) : ‖powerSum f Z j‖ ≤ Z.card := by
  unfold powerSum
  split_ifs
  · refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp))
    simpa using fun z hz => pow_le_one₀ (norm_nonneg z) (hZ z hz)
  · simp

theorem exp_localLog (hp : p.Prime) (hf : 0 < f) {Z : Multiset ℂ} (hZ : ∀ z ∈ Z, ‖z‖ ≤ 1) (hs : 0 < s.re) :
    exp (localLog (fun j => f * powerSum f Z j) p s) =
      (Z.map fun z => (1 - z * ((p ^ f : ℕ) : ℂ) ^ (-s))⁻¹).prod := by
  have eq : ((p ^ f : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ f := by
    rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  have small : ‖((p : ℂ) ^ (-s)) ^ f‖ < 1 := by
    rw [norm_pow, norm_natCast_cpow_of_pos hp.pos]
    exact pow_lt_one₀ (by positivity) (rpow_neg_lt_one hp hs) hf.ne'
  simp only [localLog, term_eq, eq]
  clear eq
  generalize (p : ℂ) ^ (-s) = y at small
  obtain ⟨L, sum, prod⟩ : ∃ L, HasSum (fun n : ℕ => (Z.map (· ^ n)).sum * (y ^ f) ^ n / n) L ∧
      exp L = (Z.map fun z => (1 - z * y ^ f)⁻¹).prod := by
    induction Z using Multiset.induction with
    | empty => exact ⟨0, by simp, by simp⟩
    | cons z Z ih =>
      obtain ⟨L, sum, prod⟩ := ih fun z hz => hZ z (Multiset.mem_cons_of_mem hz)
      have lt : ‖z * y ^ f‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hZ z (by simp))).trans_lt small
      refine ⟨_, ((hasSum_taylorSeries_neg_log lt).add sum).congr_fun fun n => ?_, ?_⟩
      · simp [add_mul, add_div, mul_pow]
      · rw [exp_add, exp_neg, exp_log (sub_ne_zero.2 fun e => by simp [← e] at lt), prod]
        simp
  have all : HasSum (fun j : ℕ => f * powerSum f Z j * y ^ j / j) L := by
    refine ((mul_right_injective₀ hf.ne').hasSum_iff fun j hj => ?_).1 (sum.congr_fun fun n => ?_)
    · rw [powerSum, if_neg fun ⟨n, e⟩ => hj ⟨n, e.symm⟩]
      simp
    · rw [Function.comp_apply, powerSum_mul hf, Nat.cast_mul, pow_mul, mul_assoc,
        mul_div_mul_left _ _ (mod_cast hf.ne')]
  rw [((hasSum_nat_add_iff' 1).2 all).tsum_eq, ← prod]
  simp

end Euler

open Euler in
theorem Continues.congr {b b' : ℕ → ℕ → ℂ} {m : ℕ} (h : Continues b m) (bad : Finset ℕ)
    (hb : ∃ C, ∀ p, p.Prime → ∀ j > 0, ‖b p j‖ ≤ C) (hb' : ∃ C, ∀ p, p.Prime → ∀ j > 0, ‖b' p j‖ ≤ C)
    (eq : ∀ p ∉ bad, p.Prime → ∀ j > 0, b p j = b' p j) : Continues b' m := by
  obtain ⟨Λ, diff, zeros, prod⟩ := h
  obtain ⟨C, hb⟩ := hb
  obtain ⟨C', hb'⟩ := hb'
  obtain ⟨T, hT⟩ : ∃ T : Finset Nat.Primes, ∀ p ∉ T, (p : ℕ) ∉ bad :=
    ⟨bad.preimage _ Nat.Primes.coe_nat_injective.injOn, fun p hp => mt Finset.mem_preimage.2 hp⟩
  refine ⟨fun s => Λ s * exp (∑ p ∈ T, (localLog (b' p) p s - localLog (b p) p s)),
    diff.mul fun s hs => DifferentiableAt.differentiableWithinAt (.cexp (.fun_sum fun p _ => ?_)),
    fun s hs e => zeros s hs ((mul_eq_zero.1 e).resolve_right (exp_ne_zero _)), fun s hs => ?_⟩
  · exact (differentiableAt_localLog p.2 (hb' p p.2) hs).sub (differentiableAt_localLog p.2 (hb p p.2) hs)
  · have sum : ∑' p : Nat.Primes, (localLog (b' p) p s - localLog (b p) p s) =
        ∑ p ∈ T, (localLog (b' p) p s - localLog (b p) p s) :=
      tsum_eq_sum fun p hp => sub_eq_zero.2 (tsum_congr fun j => by
        rw [term, term, eq p (hT p hp) p.2 _ j.succ_pos])
    dsimp only
    rw [← sum, (summable_localLog hb' hs).tsum_sub (summable_localLog hb hs), prod s hs, eulerProduct_eq,
      eulerProduct_eq, mul_assoc, ← exp_add, add_sub_cancel]

end FontaineMazurTheory.Character

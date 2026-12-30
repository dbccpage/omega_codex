import Mathlib

open scoped NNReal
open WittVector Filter

namespace WittGaussValuation

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K] [CharP O p]
  [PerfectRing O p] {v : Valuation K ℝ≥0}

local notation "𝕎" => WittVector p

local notation "[" a "]ₜ" => (teichmuller p a : WittVector p O)

local notation "|" a "|ᵥ" => v (algebraMap O K a)

noncomputable def teichmullerCoeff (x : 𝕎 O) (n : ℕ) : O :=
  (iterateFrobeniusEquiv O p n).symm (x.coeff n)

@[simp] theorem teichmullerCoeff_zero (a : O) (x : 𝕎 O) :
    teichmullerCoeff ([a]ₜ + x * (p : 𝕎 O)) 0 = a := by
  simp [teichmullerCoeff, add_coeff_zero, mul_charP_coeff_zero]

@[simp] theorem teichmullerCoeff_succ (a : O) (x : 𝕎 O) (n : ℕ) :
    teichmullerCoeff ([a]ₜ + x * (p : 𝕎 O)) (n + 1) = teichmullerCoeff x n := by
  have hcoeff : ([a]ₜ + x * (p : 𝕎 O)).coeff (n + 1) = x.coeff n ^ p := by
    rw [coeff_add_of_disjoint, teichmuller_coeff_pos _ _ _ n.succ_pos, mul_charP_coeff_succ,
      zero_add]
    rintro (_ | n) <;> simp [mul_charP_coeff_zero, teichmuller_coeff_pos]
  rw [teichmullerCoeff, hcoeff, RingEquiv.symm_apply_eq, coe_iterateFrobeniusEquiv,
    iterateFrobenius_def, pow_succ, pow_mul, ← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv,
    teichmullerCoeff, RingEquiv.apply_symm_apply]

theorem exists_eq_teichmuller_add_mul (x : 𝕎 O) : ∃ a x', x = [a]ₜ + x' * p := by
  have hmem : x - [x.coeff 0]ₜ ∈ Ideal.span {(p : 𝕎 O)} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub]
    simp
  obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton'.1 hmem
  exact ⟨x.coeff 0, x', by simp [hx']⟩

theorem teichmullerCoeff_mul (c : O) (x : 𝕎 O) (n : ℕ) :
    teichmullerCoeff ([c]ₜ * x) n = c * teichmullerCoeff x n := by
  induction n generalizing x
  all_goals
    obtain ⟨a, x, rfl⟩ := exists_eq_teichmuller_add_mul x
    rw [mul_add, ← map_mul, ← mul_assoc]
    simp [*, -map_mul]

variable (v) in
noncomputable abbrev gaussTerm (ρ : ℝ≥0) (x : 𝕎 O) (n : ℕ) : ℝ≥0 := |teichmullerCoeff x n|ᵥ * ρ ^ n

variable (v) in
noncomputable def gaussSup (ρ : ℝ≥0) (x : 𝕎 O) : ℝ≥0 := ⨆ n, gaussTerm v ρ x n

section

variable {ρ : ℝ≥0}

theorem gaussSup_teichmuller_mul (c : O) (x : 𝕎 O) :
    gaussSup v ρ ([c]ₜ * x) = |c|ᵥ * gaussSup v ρ x := by
  simp [gaussSup, gaussTerm, teichmullerCoeff_mul, NNReal.mul_iSup, mul_assoc]

theorem le_of_le_max_pow (hρ : ρ < 1) {a b : ℝ≥0} (h : ∀ N, a ≤ max b (ρ ^ N)) : a ≤ b := by
  simpa using ge_of_tendsto' (tendsto_const_nhds.max
    (tendsto_pow_atTop_nhds_zero_of_lt_one ρ.2 hρ)) h

variable (hv : v.Integers O) (hρ : ρ < 1)

include hv hρ

theorem gaussTerm_le_pow (x : 𝕎 O) (n : ℕ) : gaussTerm v ρ x n ≤ ρ ^ n :=
  mul_le_of_le_one_left' (hv.map_le_one _)

theorem gaussSup_le_iff {x : 𝕎 O} {r : ℝ≥0} : gaussSup v ρ x ≤ r ↔ ∀ n, gaussTerm v ρ x n ≤ r :=
  ciSup_le_iff ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (gaussTerm_le_pow hv hρ x n).trans (pow_le_one' hρ.le n)⟩

theorem gaussSup_le_one (x : 𝕎 O) : gaussSup v ρ x ≤ 1 :=
  (gaussSup_le_iff hv hρ).2 fun n ↦ (gaussTerm_le_pow hv hρ x n).trans (pow_le_one' hρ.le n)

theorem gaussSup_add_mul (a : O) (x : 𝕎 O) :
    gaussSup v ρ ([a]ₜ + x * (p : 𝕎 O)) = max |a|ᵥ (ρ * gaussSup v ρ x) := by
  refine eq_of_forall_ge_iff fun r ↦ ?_
  rw [gaussSup_le_iff hv hρ, ← Nat.and_forall_add_one, max_le_iff, gaussSup, NNReal.mul_iSup,
    ciSup_le_iff]
  · simp [gaussTerm, pow_succ', mul_left_comm]
  · refine ⟨ρ * gaussSup v ρ x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact mul_le_mul_right ((gaussSup_le_iff hv hρ).1 le_rfl n) ρ

theorem gaussSup_mul_p (x : 𝕎 O) : gaussSup v ρ (x * (p : 𝕎 O)) = ρ * gaussSup v ρ x := by
  simpa using gaussSup_add_mul hv hρ 0 x

theorem exists_carry (a b : O) :
    ∃ c, [a]ₜ + [b]ₜ = [a + b]ₜ + c * p ∧ gaussSup v ρ c ≤ max |a|ᵥ |b|ᵥ := by
  wlog h : |b|ᵥ ≤ |a|ᵥ generalizing a b
  · simpa [add_comm, max_comm] using this b a (le_of_not_ge h)
  obtain ⟨u, rfl⟩ := hv.dvd_of_le h
  obtain ⟨s, c, hc⟩ := exists_eq_teichmuller_add_mul (1 + [u]ₜ)
  obtain rfl : 1 + u = s := by simpa [add_coeff_zero, mul_charP_coeff_zero] using congr(coeff $hc 0)
  refine ⟨[a]ₜ * c, ?_, ?_⟩
  · rw [map_mul, ← mul_one_add, ← mul_one_add, hc, map_mul]
    ring
  · grw [gaussSup_teichmuller_mul, gaussSup_le_one hv hρ, mul_one, ← le_max_left]

theorem gaussSup_add_le (x y : 𝕎 O) :
    gaussSup v ρ (x + y) ≤ max (gaussSup v ρ x) (gaussSup v ρ y) := by
  refine le_of_le_max_pow hρ fun N ↦ ?_
  induction N generalizing x y with
  | zero => simp [gaussSup_le_one hv hρ]
  | succ N ih =>
    obtain ⟨a, x, rfl⟩ := exists_eq_teichmuller_add_mul x
    obtain ⟨b, y, rfl⟩ := exists_eq_teichmuller_add_mul y
    obtain ⟨c, hc, hcarry⟩ := exists_carry hv hρ a b
    have hsum : [a]ₜ + x * p + ([b]ₜ + y * p) = [a + b]ₜ + (x + y + c) * p := by
      linear_combination hc
    simp only [hsum, gaussSup_add_mul hv hρ]
    grw [map_add, v.map_add, ih, ih, hcarry, pow_succ', mul_max, mul_max, mul_max, mul_max,
      mul_le_of_le_one_left' (a := max _ _) hρ.le]
    simp only [max_le_iff]
    simp

theorem gaussSup_mul_le (x y : 𝕎 O) :
    gaussSup v ρ (x * y) ≤ gaussSup v ρ x * gaussSup v ρ y := by
  refine le_of_le_max_pow hρ fun N ↦ ?_
  induction N generalizing x with
  | zero => simp [gaussSup_le_one hv hρ]
  | succ N ih =>
    obtain ⟨a, x, rfl⟩ := exists_eq_teichmuller_add_mul x
    grw [add_mul, mul_right_comm, gaussSup_add_le hv hρ, gaussSup_teichmuller_mul,
      gaussSup_mul_p hv hρ, ih, gaussSup_add_mul hv hρ, max_mul, mul_max, mul_assoc, max_assoc,
      pow_succ']

theorem le_gaussSup_mul (x y : 𝕎 O) :
    gaussSup v ρ x * gaussSup v ρ y ≤ gaussSup v ρ (x * y) := by
  refine le_of_le_max_pow hρ fun N ↦ ?_
  induction N generalizing x y with
  | zero => simp [mul_le_one', gaussSup_le_one hv hρ]
  | succ N ih =>
    have hshift (x y : 𝕎 O) (h : gaussTerm v ρ x 0 < gaussSup v ρ x) :
        gaussSup v ρ x * gaussSup v ρ y ≤ max (gaussSup v ρ (x * y)) (ρ ^ (N + 1)) := by
      obtain hy | hy := eq_zero_or_pos (gaussSup v ρ y)
      · simp [hy]
      obtain ⟨a, x', rfl⟩ := exists_eq_teichmuller_add_mul x
      set x := [a]ₜ + x' * p with hx
      have ha : |a|ᵥ < gaussSup v ρ x := by simpa [hx, gaussTerm] using h
      have hlead : gaussSup v ρ x = ρ * gaussSup v ρ x' := by
        rw [gaussSup_add_mul hv hρ] at ha ⊢
        exact max_eq_right ((lt_max_iff.1 ha).resolve_left (lt_irrefl _)).le
      have hdiff : x' * y * (p : 𝕎 O) = x * y + [a]ₜ * (-1 * y) := by ring
      have hsmall : |a|ᵥ * gaussSup v ρ y < gaussSup v ρ x * gaussSup v ρ y :=
        mul_lt_mul_of_pos_right ha hy
      refine (le_max_iff.1 ?_).resolve_right hsmall.not_ge
      calc gaussSup v ρ x * gaussSup v ρ y
          ≤ max (gaussSup v ρ (x' * y * (p : 𝕎 O))) (ρ ^ (N + 1)) := by
            grw [hlead, mul_assoc, ih, mul_max, gaussSup_mul_p hv hρ, pow_succ']
        _ ≤ max (max (gaussSup v ρ (x * y)) (|a|ᵥ * gaussSup v ρ y)) (ρ ^ (N + 1)) := by
            grw [hdiff, gaussSup_add_le hv hρ, gaussSup_teichmuller_mul, gaussSup_mul_le hv hρ (-1),
              gaussSup_le_one hv hρ (-1), one_mul]
        _ = _ := max_right_comm ..
    by_cases hx : gaussTerm v ρ x 0 < gaussSup v ρ x
    · exact hshift x y hx
    by_cases hy : gaussTerm v ρ y 0 < gaussSup v ρ y
    · simpa only [mul_comm] using hshift y x hy
    grw [not_lt.1 hx, not_lt.1 hy, ← le_max_left, ← (gaussSup_le_iff hv hρ).1 le_rfl 0]
    simp [gaussTerm, teichmullerCoeff, mul_coeff_zero]

end

variable (hv : v.Integers O) (ρ : Set.Ioo (0 : ℝ≥0) 1)

noncomputable def gaussValuation : Valuation (𝕎 O) ℝ≥0 where
  toFun := gaussSup v ρ
  map_zero' := by simp [gaussSup, gaussTerm, teichmullerCoeff]
  map_one' := by
    simpa [gaussSup, gaussTerm, teichmullerCoeff] using gaussSup_add_mul hv ρ.2.2 1 (0 : 𝕎 O)
  map_mul' x y := (gaussSup_mul_le hv ρ.2.2 x y).antisymm (le_gaussSup_mul hv ρ.2.2 x y)
  map_add_le_max' := gaussSup_add_le hv ρ.2.2

theorem gaussValuation_le_iff {x : 𝕎 O} {r : ℝ≥0} :
    gaussValuation hv ρ x ≤ r ↔ ∀ n, gaussTerm v ρ x n ≤ r :=
  gaussSup_le_iff hv ρ.2.2

theorem gaussTerm_le (x : 𝕎 O) (n : ℕ) : gaussTerm v ρ x n ≤ gaussValuation hv ρ x :=
  (gaussValuation_le_iff hv ρ).1 le_rfl n

theorem gaussValuation_add_mul (a : O) (x : 𝕎 O) :
    gaussValuation hv ρ ([a]ₜ + x * (p : 𝕎 O)) = max |a|ᵥ (ρ * gaussValuation hv ρ x) :=
  gaussSup_add_mul hv ρ.2.2 a x

@[simp] theorem gaussValuation_teichmuller (a : O) : gaussValuation hv ρ [a]ₜ = |a|ᵥ := by
  simpa using gaussValuation_add_mul hv ρ a (0 : 𝕎 O)

@[simp] theorem gaussValuation_p : gaussValuation hv ρ (p : 𝕎 O) = ρ := by
  simpa using gaussValuation_add_mul hv ρ 0 (1 : 𝕎 O)

theorem gaussValuation_ne_zero {x : 𝕎 O} (hx : x ≠ 0) : gaussValuation hv ρ x ≠ 0 := by
  refine fun h ↦ hx (WittVector.ext fun n ↦ ?_)
  simpa [gaussTerm, teichmullerCoeff, ρ.2.1.ne', map_eq_zero_iff _ hv.hom_inj] using
    (gaussTerm_le hv ρ x n).trans h.le

theorem gaussValuation_mono {ρ₁ ρ₂ : Set.Ioo (0 : ℝ≥0) 1} (h : ρ₁ ≤ ρ₂) (x : 𝕎 O) :
    gaussValuation hv ρ₁ x ≤ gaussValuation hv ρ₂ x := by
  refine (gaussValuation_le_iff hv ρ₁).2 fun n ↦ le_trans ?_ (gaussTerm_le hv ρ₂ x n)
  unfold gaussTerm
  gcongr

end WittGaussValuation

import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Finsupp.Option

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open scoped LaurentSeries

variable {K L : Type} [Field K]

variable (K L) in
def atInfinity : MvPolynomial (Option L) K →+* MvPowerSeries L K⸨X⸩ :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C.comp HahnSeries.C) fun o => o.elim (MvPowerSeries.C (HahnSeries.single (-1) 1))
    fun l => MvPowerSeries.C (HahnSeries.single (-1) 1) * MvPowerSeries.X l

theorem atInfinity_C (c : K) : atInfinity K L (MvPolynomial.C c) = MvPowerSeries.C (HahnSeries.C c) := by
  simp [atInfinity]

theorem atInfinity_none : atInfinity K L (MvPolynomial.X none) = MvPowerSeries.C (HahnSeries.single (-1) 1) := by
  simp [atInfinity]

theorem atInfinity_some (l : L) :
    atInfinity K L (MvPolynomial.X (some l)) = MvPowerSeries.C (HahnSeries.single (-1) 1) * MvPowerSeries.X l := by
  simp [atInfinity]

theorem atInfinity_monomial (d : Option L →₀ ℕ) (c : K) : atInfinity K L (MvPolynomial.monomial d c) =
    MvPowerSeries.monomial d.some (HahnSeries.single (-(d.degree : ℤ)) c) := by
  induction d using Finsupp.induction_linear generalizing c with
  | zero =>
    rw [← MvPolynomial.C_apply, atInfinity_C, Finsupp.some_zero, MvPowerSeries.monomial_zero_eq_C_apply, HahnSeries.C_apply]
    simp
  | add f g hf hg =>
    have : MvPolynomial.monomial (f + g) c = MvPolynomial.monomial f c * MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_mul, mul_one]
    rw [this, map_mul, hf, hg, MvPowerSeries.monomial_mul_monomial, HahnSeries.single_mul_single, Finsupp.some_add, map_add,
      mul_one, Nat.cast_add, neg_add]
  | single a n =>
    have h : (HahnSeries.C c * HahnSeries.single (-1) 1 ^ n : K⸨X⸩) = HahnSeries.single (-(n : ℤ)) c := by
      rw [HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp
    rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, atInfinity_C, Finsupp.degree_single]
    cases a with
    | none =>
      rw [atInfinity_none, ← map_pow, ← map_mul, h, Finsupp.some_single_none, MvPowerSeries.monomial_zero_eq_C_apply]
    | some l =>
      rw [atInfinity_some, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, h, Finsupp.some_single_some, MvPowerSeries.X_pow_eq,
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

variable [Fintype L]

theorem degree_option (d : Option L →₀ ℕ) : d.degree = d none + d.some.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_option]

theorem coeff_atInfinity (p : MvPolynomial (Option L) K) (d : Option L →₀ ℕ) :
    (MvPowerSeries.coeff d.some (atInfinity K L p)).coeff (-(d.degree : ℤ)) = p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, HahnSeries.coeff_add, hp, hq, MvPolynomial.coeff_add]
  | monomial e c =>
    rw [atInfinity_monomial, MvPowerSeries.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · simp [h]
    · rw [if_neg h]
      split_ifs with h'
      · refine HahnSeries.coeff_single_of_ne fun h2 => h ?_
        have h3 := degree_option d
        have h4 := degree_option e
        rw [← e.optionElim_some, ← d.optionElim_some, h']
        congr 1
        rw [h'] at h3
        omega
      · rfl

theorem coeff_atInfinity_of_lt (p : MvPolynomial (Option L) K) (m : L →₀ ℕ) (j : ℤ) (h : -(m.degree : ℤ) < j) :
    (MvPowerSeries.coeff m (atInfinity K L p)).coeff j = 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, HahnSeries.coeff_add, hp, hq, add_zero]
  | monomial e c =>
    rw [atInfinity_monomial, MvPowerSeries.coeff_monomial]
    split_ifs with h'
    · refine HahnSeries.coeff_single_of_ne ?_
      have h4 := degree_option e
      rw [← h'] at h4
      omega
    · rfl

theorem atInfinity_injective : Function.Injective (atInfinity K L) := fun p q h => by
  ext d
  rw [← coeff_atInfinity, ← coeff_atInfinity, h]

theorem mem_span_of_constantCoeff (p : MvPolynomial (Option L) K) (h : MvPowerSeries.constantCoeff (atInfinity K L p) = 0) :
    p ∈ Ideal.span (MvPolynomial.X '' Set.range some : Set (MvPolynomial (Option L) K)) := by
  rw [MvPolynomial.mem_ideal_span_X_image]
  intro d hd
  by_contra hc
  have h0 : d.some = 0 := by
    ext l
    by_contra h1
    exact hc ⟨some l, ⟨l, rfl⟩, h1⟩
  refine MvPolynomial.mem_support_iff.1 hd ?_
  rw [← coeff_atInfinity, h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  rfl

theorem exists_atInfinity_eq (w : MvPowerSeries L K⸨X⸩) (k : ℤ) (hk : ∀ m, ∀ j < k, (MvPowerSeries.coeff m w).coeff j = 0)
    (h : ∀ m, ∃ p, MvPowerSeries.coeff m (atInfinity K L p) = MvPowerSeries.coeff m w) : ∃ p, atInfinity K L p = w := by
  classical
  have hf := Finsupp.finite_of_degree_le (σ := Option L) (-k).toNat
  refine ⟨∑ d ∈ hf.toFinset, MvPolynomial.monomial d ((MvPowerSeries.coeff d.some w).coeff (-(d.degree : ℤ))), ?_⟩
  ext m j
  by_cases hj : -(m.degree : ℤ) < j
  · obtain ⟨p, hp⟩ := h m
    rw [← hp, coeff_atInfinity_of_lt _ _ _ hj, coeff_atInfinity_of_lt _ _ _ hj]
  · obtain ⟨d, rfl, rfl⟩ : ∃ d : Option L →₀ ℕ, d.some = m ∧ -(d.degree : ℤ) = j := by
      refine ⟨m.optionElim (-j - m.degree).toNat, Finsupp.some_optionElim _ _, ?_⟩
      rw [degree_option, Finsupp.some_optionElim, Finsupp.optionElim_apply_none]
      omega
    rw [coeff_atInfinity, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    split_ifs with hd
    · rfl
    · exact (hk _ _ (by omega)).symm

omit [Fintype L] in
theorem coeff_eq_zero_of_pow_dvd {R : Type} [CommRing R] {a w : MvPowerSeries L R} (ha : MvPowerSeries.constantCoeff a = 0)
    (m : L →₀ ℕ) (h : a ^ (m.degree + 1) ∣ w) : MvPowerSeries.coeff m w = 0 := by
  obtain ⟨c, rfl⟩ := h
  refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ (((MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ ha).trans
    le_self_add).trans MvPowerSeries.le_order_mul))
  exact_mod_cast Nat.lt_succ_self _

end AbelianMotives.ClassicalResults₂.Cv

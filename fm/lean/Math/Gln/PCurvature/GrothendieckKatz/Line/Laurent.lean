import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc

namespace GrothendieckKatz

variable (k : Type) [Field k]

theorem exists_ratFunc_derivation : ∃ D : Derivation k (RatFunc k) (RatFunc k),
    ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f) := by
  have : Algebra.FormallyEtale k[X] (RatFunc k) := .of_isLocalization (nonZeroDivisors k[X])
  exact exists_extension (RatFunc k) (derivative' (R := k))

variable {k}

private theorem coeff_laurent_derivative (f : LaurentSeries k) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = (n + 1) * f.coeff (n + 1) := by
  simp

private def euler (f : LaurentSeries k) : LaurentSeries k :=
  HahnSeries.single 1 1 * LaurentSeries.derivative k f

private theorem coeff_euler (f : LaurentSeries k) (n : ℤ) : (euler f).coeff n = n * f.coeff n := by
  rw [euler, HahnSeries.coeff_single_mul, coeff_laurent_derivative]
  simp

private theorem support_euler_subset (f : LaurentSeries k) : (euler f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support, coeff_euler] at hn
  exact right_ne_zero_of_mul hn

private theorem euler_mul (f g : LaurentSeries k) : euler (f * g) = euler f * g + f * euler g := by
  ext n
  rw [coeff_euler, HahnSeries.coeff_add,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_euler_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_euler_subset g),
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_euler, coeff_euler, ← (Finset.mem_antidiagonal.1 hi).2.2, Int.cast_add]
  ring

theorem laurent_derivative_mul (f g : LaurentSeries k) : LaurentSeries.derivative k (f * g) =
    f * LaurentSeries.derivative k g + g * LaurentSeries.derivative k f := by
  have hX : (HahnSeries.single 1 1 : LaurentSeries k) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have h := euler_mul f g
  simp only [euler] at h
  apply mul_left_cancel₀ hX
  linear_combination h

theorem laurent_derivative_coe (f : k⟦X⟧) : LaurentSeries.derivative k (f : LaurentSeries k) =
    (PowerSeries.derivative (R := k) f : k⟦X⟧) := by
  ext n
  rw [coeff_laurent_derivative]
  rcases lt_trichotomy n (-1) with hn | rfl | hn
  · simp [PowerSeries.coeff_coe, show n + 1 < 0 by omega, show n < 0 by omega]
  · simp [PowerSeries.coeff_coe]
  · lift n to ℕ using (by omega)
    rw [← Nat.cast_succ (R := ℤ), LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative, Int.cast_natCast, mul_comm]

private theorem algebraMap_polynomial (P : k[X]) :
    algebraMap _ (LaurentSeries k) (algebraMap _ (RatFunc k) P) = ((P : k⟦X⟧) : LaurentSeries k) :=
  (RatFunc.coe_coe P).symm

theorem laurent_derivative_ratFunc {D : Derivation k (RatFunc k) (RatFunc k)}
    (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f)) (f : RatFunc k) :
    LaurentSeries.derivative k (algebraMap _ (LaurentSeries k) f) =
      algebraMap _ (LaurentSeries k) (D f) := by
  have hpoly (P : k[X]) :
      LaurentSeries.derivative k (algebraMap _ (LaurentSeries k) (algebraMap _ (RatFunc k) P)) =
        algebraMap _ (LaurentSeries k) (D (algebraMap _ _ P)) := by
    rw [hD, algebraMap_polynomial, algebraMap_polynomial, laurent_derivative_coe,
      PowerSeries.derivative_coe]
  have hden := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have h := hpoly f.num
  rw [(div_eq_iff hden).1 f.num_div_denom, map_mul, laurent_derivative_mul, hpoly,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h
  exact mul_left_cancel₀ ((_root_.map_ne_zero _).2 hden) (add_left_cancel h)

private theorem derivative_aeval_sub_mem {F : IntermediateField (RatFunc k) (LaurentSeries k)}
    {f : LaurentSeries k} (hf : f ∈ F) (Q : (RatFunc k)[X]) :
    LaurentSeries.derivative k (aeval f Q) -
      aeval f (derivative Q) * LaurentSeries.derivative k f ∈ F := by
  induction Q using Polynomial.induction_on with
  | C a =>
    obtain ⟨D, hD⟩ := exists_ratFunc_derivation k
    rw [aeval_C, laurent_derivative_ratFunc hD, derivative_C, map_zero, zero_mul, sub_zero]
    exact F.algebraMap_mem _
  | add P Q hP hQ =>
    simp only [map_add, add_mul, add_sub_add_comm]
    exact add_mem hP hQ
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = P at h ⊢
    convert mul_mem hf h using 1
    simp only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X,
      laurent_derivative_mul]
    ring

theorem laurent_derivative_mem [CharZero k] (F : IntermediateField (RatFunc k) (LaurentSeries k))
    [FiniteDimensional (RatFunc k) F] {f : LaurentSeries k} (hf : f ∈ F) :
    LaurentSeries.derivative k f ∈ F := by
  have hint : IsIntegral (RatFunc k) f :=
    IsIntegral.of_mem_of_fg F.toSubalgebra
      (Module.Finite.iff_fg.1 ‹FiniteDimensional (RatFunc k) F›) f hf
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_simple_root (algebraMap (RatFunc k) (LaurentSeries k)).injective hint.isAlgebraic
  have hmem : aeval f (derivative Q) ∈ F :=
    Algebra.adjoin_le (S := F.toSubalgebra) (Set.singleton_subset_iff.2 hf)
      (aeval_mem_adjoin_singleton _ _)
  have h := derivative_aeval_sub_mem hf Q
  rw [hQ, map_zero, zero_sub, neg_mem_iff] at h
  rw [← inv_mul_cancel_left₀ hQ' (LaurentSeries.derivative k f)]
  exact mul_mem (inv_mem hmem) h

private def seriesOver (R : Subalgebra ℤ k) : Subring (LaurentSeries k) where
  carrier := {f | ∀ m, f.coeff m ∈ R}
  zero_mem' _ := zero_mem R
  one_mem' m := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [one_mem R, zero_mem R]
  add_mem' hf hg m := R.add_mem (hf m) (hg m)
  neg_mem' hf m := R.neg_mem (hf m)
  mul_mem' hf hg m := by
    rw [HahnSeries.coeff_mul]
    exact sum_mem fun i _ => mul_mem (hf i.1) (hg i.2)

private theorem coe_mem_seriesOver {R : Subalgebra ℤ k} {f : k⟦X⟧}
    (hf : ∀ n, PowerSeries.coeff n f ∈ R) : (f : LaurentSeries k) ∈ seriesOver R := by
  intro m
  rw [PowerSeries.coeff_coe]
  split_ifs
  exacts [zero_mem R, hf _]

private theorem coeff_inv_mem {R : Subalgebra ℤ k} {f : k⟦X⟧} (hf : ∀ n, PowerSeries.coeff n f ∈ R)
    (h₀ : (PowerSeries.constantCoeff f)⁻¹ ∈ R) (n : ℕ) : PowerSeries.coeff n f⁻¹ ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_inv]
    split_ifs
    · exact h₀
    · refine mul_mem (neg_mem h₀) (sum_mem fun i _ => ?_)
      split_ifs with hi
      exacts [mul_mem (hf _) (ih _ hi), zero_mem R]

private theorem inv_mem_seriesOver {R : Subalgebra ℤ k} {f : LaurentSeries k}
    (hf : f ∈ seriesOver R) (h₀ : (f.coeff f.order)⁻¹ ∈ R) : f⁻¹ ∈ seriesOver R := by
  rcases eq_or_ne f 0 with rfl | hne
  · rwa [inv_zero]
  have hconst : PowerSeries.constantCoeff f.powerSeriesPart = f.coeff f.order := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
  have hinv : (f.powerSeriesPart : LaurentSeries k)⁻¹ = (f.powerSeriesPart⁻¹ : k⟦X⟧) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simpa [hconst] using hne), map_one]
  intro m
  rw [← f.single_order_mul_powerSeriesPart, mul_inv, hinv, HahnSeries.inv_single,
    HahnSeries.coeff_single_mul, inv_one, one_mul]
  refine coe_mem_seriesOver (coeff_inv_mem (fun n => ?_) (by rwa [hconst])) _
  rw [LaurentSeries.powerSeriesPart_coeff]
  exact hf _

private theorem exists_finite_mem_seriesOver (f : RatFunc k) : ∃ t : Set k, t.Finite ∧
    ∀ R : Subalgebra ℤ k, t ⊆ R → algebraMap _ (LaurentSeries k) f ∈ seriesOver R := by
  let q : LaurentSeries k := (f.denom : k⟦X⟧)
  refine ⟨insert (q.coeff q.order)⁻¹ (Set.range f.num.coeff ∪ Set.range f.denom.coeff),
    (f.num.finite_range_coeff.union f.denom.finite_range_coeff).insert _, fun R hR => ?_⟩
  simp only [Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff] at hR
  obtain ⟨h₀, hnum, hden⟩ := hR
  rw [← f.num_div_denom, map_div₀, algebraMap_polynomial, algebraMap_polynomial, div_eq_mul_inv]
  exact mul_mem (coe_mem_seriesOver (by simpa using hnum))
    (inv_mem_seriesOver (coe_mem_seriesOver (by simpa using hden)) h₀)

theorem exists_fg_coeff {B : Subalgebra ℤ (RatFunc k)} (hB : B.FG) : ∃ R : Subalgebra ℤ k, R.FG ∧
    ∀ f ∈ B, ∀ m, (algebraMap _ (LaurentSeries k) f).coeff m ∈ R := by
  obtain ⟨s, hs, rfl⟩ := Subalgebra.fg_def.1 hB
  choose t ht hmem using exists_finite_mem_seriesOver (k := k)
  let R := Algebra.adjoin ℤ (⋃ g ∈ s, t g)
  refine ⟨R, Subalgebra.fg_def.2 ⟨_, hs.biUnion fun g _ => ht g, rfl⟩, fun f hf => ?_⟩
  change f ∈ (seriesOver R).comap (algebraMap (RatFunc k) (LaurentSeries k))
  induction hf using Algebra.adjoin_induction with
  | mem g hg => exact hmem g R ((Set.subset_biUnion_of_mem hg).trans Algebra.subset_adjoin)
  | algebraMap n =>
    rw [eq_intCast]
    exact intCast_mem _ n
  | add _ _ _ _ hf hg => exact add_mem hf hg
  | mul _ _ _ _ hf hg => exact mul_mem hf hg

end GrothendieckKatz

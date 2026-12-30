import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Valuation.Integral
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
section
open Polynomial AutomorphyLiftingStatement
open scoped Matrix
namespace WeightedShifting
namespace IntegralEigenvalues

theorem eig_mem {l n : ℕ} [Fact l.Prime] (M : Matrix (Fin n) (Fin n) (Ol l)) (x : Ql l)
    (hx : ((M.map (algebraMap (Ol l) (Ql l))).charpoly).eval x = 0) : x ∈ Ol l := by
  have hi : IsIntegral (Ol l) x := ⟨M.charpoly, Matrix.charpoly_monic M, by
    rw [eval₂_eq_eval_map, ← Matrix.charpoly_map]; exact hx⟩
  exact (Valuation.integer.integers (Valued.v : Valuation (Ql l) NNReal)).mem_of_integral hi

theorem aeval_transpose {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (q : K[X]) :
    (aeval M q)ᵀ = aeval Mᵀ q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

theorem aeval_comm {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (q : K[X]) :
    aeval M q * M = M * aeval M q := by
  have e := congrArg (aeval M) (mul_comm q X)
  rwa [map_mul, map_mul, aeval_X] at e

theorem conj_pow {K : Type} [Field K] {N : ℕ} (U : (Matrix (Fin N) (Fin N) K)ˣ) (T : Matrix (Fin N) (Fin N) K) :
    ∀ n : ℕ, (U⁻¹.val * T * U.val) ^ n = U⁻¹.val * T ^ n * U.val
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, conj_pow U T n, pow_succ]
    have e : U.val * U⁻¹.val = 1 := U.mul_inv
    calc U⁻¹.val * T ^ n * U.val * (U⁻¹.val * T * U.val) = U⁻¹.val * T ^ n * (U.val * U⁻¹.val) * T * U.val := by
          simp only [mul_assoc]
      _ = _ := by rw [e, mul_one, mul_assoc (U⁻¹.val) (T ^ n) T]

theorem aeval_conj {K : Type} [Field K] {N : ℕ} (U : (Matrix (Fin N) (Fin N) K)ˣ) (T : Matrix (Fin N) (Fin N) K)
    (q : K[X]) : aeval (U⁻¹.val * T * U.val) q = U⁻¹.val * aeval T q * U.val := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [conj_pow U T n, Matrix.mul_smul, Matrix.smul_mul]

theorem prod_lt {M : Type} [CommMonoid M] {N m : ℕ} (f : Fin N → M) (h : ∀ s : Fin m, s.val < N) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m), f i = ∏ s : Fin m, f ⟨s, h s⟩ := by
  refine Finset.prod_bij' (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) (fun s _ => ⟨s.val, h s⟩)
    (fun _ _ => Finset.mem_univ _) (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem prod_ge {M : Type} [CommMonoid M] {N m : ℕ} (f : Fin N → M) (h : m ≤ N) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin N => m ≤ i.val), f i = ∏ j : Fin (N - m), f ⟨m + j, by omega⟩ := by
  refine Finset.prod_bij' (fun i hi => ⟨i.val - m, by have := (Finset.mem_filter.1 hi).2; omega⟩)
    (fun j _ => ⟨m + j, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)
    (fun i hi => by have := (Finset.mem_filter.1 hi).2; ext; simp; omega) (fun j _ => by ext; simp)
    (fun i hi => by have := (Finset.mem_filter.1 hi).2; congr; ext; simp; omega)

end IntegralEigenvalues
end WeightedShifting
end
section
open NumberField Polynomial
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugateDeterminantSplit

theorem det_eq_prod_of_conj_blockTriangular {K : Type} [Field K] {N : ℕ} (X : GL (Fin N) K) (A : Matrix (Fin N) (Fin N) K) (c : Fin N → K)
    (hT : (X.val * A * X⁻¹.val).BlockTriangular id) (hd : ∀ i, (X.val * A * X⁻¹.val) i i = c i) :
    A.det = ∏ i, c i := by
  rw [← Matrix.det_units_conj X A, Matrix.det_of_isUpperTriangular hT]
  exact Finset.prod_congr rfl fun i _ => hd i

theorem not_dvd {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (w : AdelicSymplecticBasics.Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    ¬ p ∣ Ideal.absNorm w.asIdeal := by
  have := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  obtain ⟨l, hl⟩ := CharP.exists (𝓞 F ⧸ w.asIdeal)
  obtain ⟨n, hl', e⟩ := FiniteField.card (𝓞 F ⧸ w.asIdeal) l
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, e]
  intro hd
  have hpl : p = l := (Nat.prime_dvd_prime_iff_eq Fact.out hl').1 ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  subst hpl
  apply hw
  show (p : 𝓞 F) ∈ w.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem nat_val {p : ℕ} [Fact p.Prime] (n : ℕ) (h : ¬ p ∣ n) : (Valued.v : Valuation (Ql p) NNReal) (n : Ql p) = 1 := by
  have h1 : ‖(n : Ql p)‖ = 1 := by
    have : (n : Ql p) = algebraMap ℚ_[p] (Ql p) (n : ℚ_[p]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends p _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
  rw [PadicAlgCl.valuation_def]
  exact NNReal.coe_injective (by simpa using h1)

theorem mem_of_val {p : ℕ} [Fact p.Prime] (x : Ql p) (h : (Valued.v : Valuation (Ql p) NNReal) x = 1) : x ∈ Ol p :=
  (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h)

theorem inv_mem_of_val {p : ℕ} [Fact p.Prime] (x : Ql p) (h : (Valued.v : Valuation (Ql p) NNReal) x = 1) :
    x⁻¹ ∈ Ol p := mem_of_val _ (by rw [map_inv₀, h, inv_one])

theorem esymm_mem {p : ℕ} [Fact p.Prime] (s : Multiset (Ql p)) (hs : ∀ x ∈ s, x ∈ Ol p) (k : ℕ) :
    s.esymm k ∈ Ol p := by
  unfold Multiset.esymm
  refine Subring.multiset_sum_mem (Ol p).toSubring _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  refine Subring.multiset_prod_mem (Ol p).toSubring t fun y hy => hs y ?_
  exact Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy

theorem sum_split {M : Type} [AddCommMonoid M] {N m : ℕ} (hm : N = 2 * m) (f : Fin N → M) :
    ∑ i, f i = ∑ s : Fin m, f ⟨s, by omega⟩ + ∑ j : Fin (N - m), f ⟨m + j, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < m)]
  congr 1
  · refine Finset.sum_bij' (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) (fun s _ => ⟨s.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun s _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · refine Finset.sum_bij' (fun i hi => ⟨i.val - m, by have := (Finset.mem_filter.1 hi).2; omega⟩)
      (fun j _ => ⟨m + j, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩)
      (fun i hi => by have := (Finset.mem_filter.1 hi).2; ext; simp; omega) (fun j _ => by ext; simp)
      (fun i hi => by have := (Finset.mem_filter.1 hi).2; congr; ext; simp; omega)

theorem prod_split {M : Type} [CommMonoid M] {N m : ℕ} (hm : N = 2 * m) (f : Fin N → M) :
    ∏ i, f i = (∏ s : Fin m, f ⟨s, by omega⟩) * ∏ j : Fin (N - m), f ⟨m + j, by omega⟩ :=
  sum_split (M := Additive M) hm f

end ConjugateDeterminantSplit
end WeightedShifting
end
end

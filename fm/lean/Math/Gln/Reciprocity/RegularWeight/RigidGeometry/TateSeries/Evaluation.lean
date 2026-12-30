import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.RestrictedSeries
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] (I : Ideal A) {ι : Type*}

def monomialValue₄ (a : ι → A) (j : ι →₀ ℕ) : A := j.prod fun i e => a i ^ e

noncomputable def evF (f : MvPowerSeries ι A) (a : ι → A) : A :=
  adicSum₂ I (fun j => MvPowerSeries.coeff j f * monomialValue₄ a j)

variable {I}

theorem IsRes.isNull_terms {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) :
    IsNull I (fun j => MvPowerSeries.coeff j f * monomialValue₄ a j) :=
  IsNull.mono hf fun _ _ h => Ideal.mul_mem_right _ _ h

theorem IsRes.exists_poly {f : MvPowerSeries ι A} (hf : IsRes I f) (k : ℕ) :
    ∃ P : MvPolynomial ι (A ⧸ I ^ k),
      (P : MvPowerSeries ι (A ⧸ I ^ k)) = MvPowerSeries.map (Ideal.Quotient.mk (I ^ k)) f := by
  classical
  refine ⟨∑ j ∈ (hf k).toFinset, MvPolynomial.monomial j
    (Ideal.Quotient.mk (I ^ k) (MvPowerSeries.coeff j f)), ?_⟩
  ext n
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, MvPowerSeries.coeff_map]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [eq_comm, Ideal.Quotient.eq_zero_iff_mem]
    simpa using hn

theorem quotient_mk_mval (k : ℕ) (a : ι → A) (j : ι →₀ ℕ) :
    Ideal.Quotient.mk (I ^ k) (monomialValue₄ a j) = monomialValue₄ (fun i => Ideal.Quotient.mk (I ^ k) (a i)) j := by
  simp only [monomialValue₄, map_finsuppProd, map_pow]

theorem mk_restricted_eval_eq_polynomial_eval [IsAdicComplete I A] {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) (k : ℕ)
    (P : MvPolynomial ι (A ⧸ I ^ k))
    (hP : (P : MvPowerSeries ι (A ⧸ I ^ k)) = MvPowerSeries.map (Ideal.Quotient.mk (I ^ k)) f) :
    Ideal.Quotient.mk (I ^ k) (evF I f a) =
      MvPolynomial.eval (fun i => Ideal.Quotient.mk (I ^ k) (a i)) P := by
  classical
  set S := P.support ∪ (hf k).toFinset
  have hS : ∀ j ∉ S, MvPowerSeries.coeff j f * monomialValue₄ a j ∈ I ^ k := fun j hj => by
    refine Ideal.mul_mem_right _ _ ?_
    have : j ∉ (hf k).toFinset := fun h => hj (Finset.mem_union_right _ h)
    simpa using this
  have h1 := (isLimSum_nsum (hf.isNull_terms a)).sub_mem hS
  have hc : ∀ j, Ideal.Quotient.mk (I ^ k) (MvPowerSeries.coeff j f) = MvPolynomial.coeff j P := by
    intro j
    rw [← CompatibilityTheory.MvPolynomial.coeff_coe, hP, MvPowerSeries.coeff_map]
  rw [evF, ← Ideal.Quotient.eq.mpr h1, map_sum]
  conv_rhs => rw [CompatibilityTheory.MvPolynomial.as_sum P]
  rw [map_sum]
  simp only [MvPolynomial.eval_monomial, map_mul, quotient_mk_mval, hc]
  refine (Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_).symm
  rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hj, zero_mul]

theorem restricted_eval_eq_of_forall_mk_eq [IsAdicComplete I A] {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) {x : A}
    (h : ∀ (k : ℕ) (P : MvPolynomial ι (A ⧸ I ^ k)),
      (P : MvPowerSeries ι (A ⧸ I ^ k)) = MvPowerSeries.map (Ideal.Quotient.mk (I ^ k)) f →
      Ideal.Quotient.mk (I ^ k) x = MvPolynomial.eval (fun i => Ideal.Quotient.mk (I ^ k) (a i)) P) :
    evF I f a = x := by
  apply eq_of_forall_sub_mem I
  intro k
  obtain ⟨P, hP⟩ := hf.exists_poly k
  rw [← Ideal.Quotient.eq, mk_restricted_eval_eq_polynomial_eval hf a k P hP, h k P hP]

end ChangeOfWeight.TateRestrictedSeries

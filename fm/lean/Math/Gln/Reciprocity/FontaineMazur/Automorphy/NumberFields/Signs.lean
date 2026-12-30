import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Algebraic

open NumberField Filter
open scoped Classical

open private signOf signOf_weilInductionComplexReal signOf_twist realPlaces realPlaces_val from Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Algebraic

namespace FontaineMazurTheory.InducesExactly

open Character Character.Euler Traces.Galois Automorphy Automorphy.Completion Automorphy.Parameters Automorphy.CMFields Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves] (hF : InducesExactly F)

include hF

private theorem sum_signs (h : IsAttached σ.toRingHom w τ π) {d : (F →+* ℝ) → Gal(CharactersWithLocalConditions.Qb/F)}
    (hd : ∀ φ, IsConjugationOver φ (d φ)) :
    ∑ φ, (σ (τ (inclusion CharactersWithLocalConditions.Qb F (d φ))) - Complex.I ^ w * signOf ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re (realPlaces φ))) = 0 := by
  obtain ⟨φ, P, induced, writes, belongs⟩ := hF.exists_induction h
  obtain ⟨_, ⟨⟨bad, ar⟩, -⟩, -⟩ := h
  obtain ⟨e, c, hc⟩ := Serre.exists_isConj CharactersWithLocalConditions.Qb
  have total := belongs.trace_conjugation (isComplete _) ar.induce hc
  have blocks : (P.real.map (·.1.sign)).sum = signOf (φ.re realPlace) := by
    rw [writes.real, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl (by rintro ⟨_ | _, _⟩ - <;> rfl))
  rw [Serre.ind_conjugation ar.isTrace hc hd, blocks, re_of_isInd induced] at total
  simp only [map_add, map_sum, signOf_weilInductionComplexReal, Finset.sum_const_zero, add_zero] at total
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.mul_sum, realPlaces.sum_comp fun v => signOf ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re v)]
  exact total

private theorem sign_eq (h : IsAttached σ.toRingHom w τ π) {φ₀ : F →+* ℝ} {c : Gal(CharactersWithLocalConditions.Qb/F)}
    (hc : IsConjugationOver φ₀ c) : σ (τ (inclusion CharactersWithLocalConditions.Qb F c)) = Complex.I ^ w * signOf ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re (realPlaces φ₀)) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : (F →+* ℝ) → Gal(CharactersWithLocalConditions.Qb/F), (∀ φ, IsConjugationOver φ (d φ)) ∧ d φ₀ = c := by
    choose d hd using exists_isConjugationOver (F := F) CharactersWithLocalConditions.Qb
    exact ⟨Function.update d φ₀ c, (Function.forall_update_iff d IsConjugationOver).2 ⟨hc, fun φ _ => hd φ⟩, Function.update_self ..⟩
  obtain ⟨χ, finite, value⟩ := exists_odd_at CharactersWithLocalConditions.Qb (PadicAlgCl ℓ) φ₀
  obtain ⟨π', attached, twist⟩ := h.exists_twist finite
  have real (φ) := twist.real (realPlaces φ) (inclusion CharactersWithLocalConditions.Qb F (d φ)) ⟨_, rfl⟩
    ((hd φ).imp fun e k => ⟨congrArg InfinitePlace.mk (RingHom.ext k.1), k.2⟩)
  have zero := sub_eq_zero.2 ((sum_signs hF h hd).trans (sum_signs hF attached hd).symm)
  simp only [← Finset.sum_sub_distrib, real, Pi.mul_apply, Function.comp_apply, value _ _ (hd _)] at zero
  rw [Fintype.sum_eq_single φ₀ fun φ ne => by simp only [if_neg ne, map_one, if_true, one_mul, sub_self], if_pos rfl, if_neg (by norm_num),
    signOf_twist, neg_one_mul, map_neg] at zero
  linear_combination zero / 2

theorem isAlgebraicAtInfinity (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) : IsAlgebraicAtInfinity σ.toRingHom ρ w π := by
  refine ⟨hF.exponents h, fun v e c place conj => ?_⟩
  obtain ⟨φ, rfl⟩ := realPlaces.surjective v
  have real : Complex.ofRealHom.comp φ = e.comp (algebraMap F CharactersWithLocalConditions.Qb) :=
    (InfinitePlace.mk_eq_iff.1 (place.trans (realPlaces_val φ)).symm).elim id (.trans (RingHom.ext fun x => (Complex.conj_ofReal (φ x)).symm))
  rw [← extendedTrace_inclusion]
  exact sign_eq hF h ⟨e, RingHom.congr_fun real.symm, conj.eq⟩

end FontaineMazurTheory.InducesExactly

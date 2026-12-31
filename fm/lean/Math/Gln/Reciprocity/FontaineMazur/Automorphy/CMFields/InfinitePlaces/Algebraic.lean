import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Rational
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Signs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Angles

open NumberField Filter
open scoped Classical

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F}

private noncomputable def signOf : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom traceOfJ)

private theorem signOf_apply (R) : signOf R = (R.map traceOfJ).sum := rfl

private theorem signOf_weilInductionComplexReal (R) : signOf (AutomorphicRepresentationsGL.weilInductionComplexReal R) = 0 := by
  have zero (k t x) : ((SymmetricPowerDeduction.RI.D k t).map fun c => traceOfJ (c, x)).sum = 0 := by unfold SymmetricPowerDeduction.RI.D; split_ifs <;> simp [traceOfJ]
  simp [signOf_apply, AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.map_bind, zero]

private theorem signOf_twist (R : Multiset (SymmetricPowerDeduction.RI × ℝ)) : signOf (R.map signTwist) = -signOf R := by
  have neg : ∀ a, traceOfJ (signTwist a) = -traceOfJ a := by rintro ⟨⟨_ | _, _⟩ | _, _⟩ <;> simp [signTwist, traceOfJ]
  simp [signOf_apply, neg]

private noncomputable def realPlaces : (F →+* ℝ) ≃ AutomorphicRepresentationsGL.RP F :=
  .trans ⟨fun φ => ⟨Complex.ofRealHom.comp φ, RingHom.ext fun x => Complex.conj_ofReal (φ x)⟩, fun e => e.2.embedding, fun _ => rfl,
    fun e => Subtype.ext (RingHom.ext e.2.coe_embedding_apply)⟩ InfinitePlace.mkReal

private theorem realPlaces_val (φ : F →+* ℝ) : (realPlaces φ).1 = .mk (Complex.ofRealHom.comp φ) := rfl

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

private theorem sum_signs (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) {d : (F →+* ℝ) → Gal(CharactersWithLocalConditions.Qb/F)}
    (hd : ∀ φ, IsConjugationOver φ (d φ)) :
    ∑ φ, (σ (τ (inclusion CharactersWithLocalConditions.Qb F (d φ))) - Complex.I ^ w * signOf ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re (realPlaces φ))) = 0 := by
  obtain ⟨φ, P, induced, writes, belongs⟩ := h.exists_induction hF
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

private theorem sign_eq (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) {φ₀ : F →+* ℝ} {c : Gal(CharactersWithLocalConditions.Qb/F)}
    (hc : IsConjugationOver φ₀ c) : σ (τ (inclusion CharactersWithLocalConditions.Qb F c)) = Complex.I ^ w * signOf ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re (realPlaces φ₀)) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d : (F →+* ℝ) → Gal(CharactersWithLocalConditions.Qb/F), (∀ φ, IsConjugationOver φ (d φ)) ∧ d φ₀ = c := by
    choose d hd using exists_isConjugationOver (F := F) CharactersWithLocalConditions.Qb
    exact ⟨Function.update d φ₀ c, (Function.forall_update_iff d IsConjugationOver).2 ⟨hc, fun φ _ => hd φ⟩, Function.update_self ..⟩
  obtain ⟨χ, finite, value⟩ := exists_odd_at CharactersWithLocalConditions.Qb (PadicAlgCl ℓ) φ₀
  obtain ⟨π', attached, twist⟩ := h.exists_twist finite
  have real (φ) := twist.real (realPlaces φ) (inclusion CharactersWithLocalConditions.Qb F (d φ)) ⟨_, rfl⟩
    ((hd φ).imp fun e k => ⟨congrArg InfinitePlace.mk (RingHom.ext k.1), k.2⟩)
  have zero := sub_eq_zero.2 ((sum_signs h hF hd).trans (sum_signs attached hF hd).symm)
  simp only [← Finset.sum_sub_distrib, real, Pi.mul_apply, Function.comp_apply, value _ _ (hd _)] at zero
  rw [Fintype.sum_eq_single φ₀ fun φ ne => by simp only [if_neg ne, map_one, if_true, one_mul, sub_self], if_pos rfl, if_neg (by norm_num),
    signOf_twist, neg_one_mul, map_neg] at zero
  linear_combination zero / 2

theorem IsAttached.exponents (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) (e : F →+* ℂ) :
    ∀ x ∈ π.1.2.parameterAtEmbedding e, ∃ a ≤ w, x = ((w - 2 * a : ℤ), 0) := by
  intro x hx
  obtain ⟨φ, P, induced, writes, belongs⟩ := h.exists_induction hF
  obtain ⟨_, ⟨⟨bad, ar⟩, -⟩, -⟩ := h
  have mem : x ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re realPlace) := restrictRealToComplex_of_isInduced induced ▸ Multiset.mem_sum.2 ⟨e, Finset.mem_univ _, atEmbedding_recC π ▸ hx⟩
  obtain ⟨a, le, angle⟩ := belongs.exists_angle_eq (isComplete _) ar.induce (angles_of_writes writes ▸ Multiset.mem_map_of_mem Prod.fst mem)
  obtain ⟨b, hb, mem⟩ := Multiset.mem_bind.1 mem
  refine ⟨a, le, Prod.ext angle (.trans ?_ (belongs.real_shift_eq_zero (isComplete _) ar.induce (writes.real ▸ Multiset.mem_map_of_mem realBlock hb)))⟩
  rcases b with ⟨_ | _, _⟩ <;> simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at mem
  · subst mem; rfl
  · rcases mem with rfl | rfl <;> rfl

theorem IsAttached.isAlgebraicAtInfinity (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) (hF : IsTotallyReal F ∨ IsCMField F) :
    IsAlgebraicAtInfinity σ.toRingHom ρ w π := by
  refine ⟨h.exponents hF, fun v e c place conj => ?_⟩
  obtain ⟨φ, rfl⟩ := realPlaces.surjective v
  have real : Complex.ofRealHom.comp φ = e.comp (algebraMap F CharactersWithLocalConditions.Qb) :=
    (InfinitePlace.mk_eq_iff.1 (place.trans (realPlaces_val φ)).symm).elim id (.trans (RingHom.ext fun x => (Complex.conj_ofReal (φ x)).symm))
  rw [← extendedTrace_inclusion]
  exact sign_eq h hF ⟨e, RingHom.congr_fun real.symm, conj.eq⟩

end FontaineMazurTheory.Automorphy.CMFields

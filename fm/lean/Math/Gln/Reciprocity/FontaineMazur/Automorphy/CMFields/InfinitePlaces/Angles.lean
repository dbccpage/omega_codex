import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Defs

open NumberField InfinitePlace
open scoped Classical

namespace FontaineMazurTheory.Automorphy.CMFields

open Parameters Local.Parameters
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)

variable {F E : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField E]

noncomputable def atEmbedding (φ : TotallyRealAndCMFunctoriality.Fam F) (e : F →+* ℂ) : Multiset (ℤ × ℂ) :=
  if h : (InfinitePlace.mk e).IsReal then restrictRealParameterToComplex (φ.re ⟨_, h⟩) else
  if e = (InfinitePlace.mk e).embedding then φ.co ⟨_, not_isReal_iff_isComplex.1 h⟩
  else (φ.co ⟨_, not_isReal_iff_isComplex.1 h⟩).map fun a => (-a.1, a.2)

theorem atEmbedding_recC (π : AutomorphicRepresentationsGL.UC F) : atEmbedding (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) = π.1.2.parameterAtEmbedding := rfl

theorem atEmbedding_real (φ : TotallyRealAndCMFunctoriality.Fam F) {e : F →+* ℂ} {v : AutomorphicRepresentationsGL.RP F} (h : .mk e = v.1) : atEmbedding φ e = restrictRealParameterToComplex (φ.re v) := by
  obtain ⟨v, real⟩ := v
  subst h
  exact dif_pos real

theorem atEmbedding_complex (φ : TotallyRealAndCMFunctoriality.Fam F) {e : F →+* ℂ} {v : AutomorphicRepresentationsGL.CP F} (h : .mk e = v.1) :
    atEmbedding φ e = if e = v.1.embedding then φ.co v else (φ.co v).map fun a => (-a.1, a.2) := by
  obtain ⟨v, complex⟩ := v
  subst h
  exact dif_neg (not_isReal_iff_isComplex.2 complex)

theorem restrictRealToComplex_symm (φ) : (restrictRealParameterToComplex φ).map (fun a => (-a.1, a.2)) = restrictRealParameterToComplex φ := by
  rw [restrictRealParameterToComplex, Multiset.map_bind]
  refine Multiset.bind_congr ?_
  rintro ⟨c | c, x⟩ -
  · simp
  · exact .trans (by simp) (Multiset.pair_comm ..)

theorem resRC_weilInductionComplexReal (φ) : restrictRealParameterToComplex (weilInductionComplexReal φ) = φ + φ.map fun a => (-a.1, a.2) := by
  rw [restrictRealParameterToComplex, weilInductionComplexReal, Multiset.bind_assoc]
  refine (Multiset.bind_congr (g := fun a : ℤ × ℂ => {a, (-a.1, a.2)}) ?_).trans (by simp [Multiset.bind_singleton])
  rintro ⟨k, u⟩ -
  rcases lt_trichotomy k 0 with h | rfl | h
  · exact .trans (by simp [SymmetricPowerDeduction.RI.D, h.ne, abs_of_neg h]) (Multiset.pair_comm ..)
  · simp [SymmetricPowerDeduction.RI.D]
  · simp [SymmetricPowerDeduction.RI.D, h.ne', abs_of_pos h]

theorem comap_eq_realPlace (f : rationals →+* F) (v : InfinitePlace F) : v.comap f = realPlace.1 := by
  rw [← v.mk_embedding, comap_mk]
  exact congrArg _ ((RingHom.cancel_right (f := ratEquiv.symm.toRingHom) ratEquiv.symm.surjective).1 (Subsingleton.elim ..))

theorem re_of_isInd {le : rationals ≤ F} {φ' : TotallyRealAndCMFunctoriality.Fam F} {φ} (h : TotallyRealAndCMFunctoriality.IsInd le φ' φ) : φ.re realPlace = ∑ v, φ'.re v + ∑ v, weilInductionComplexReal (φ'.co v) := by
  simpa only [comap_eq_realPlace, Finset.filter_true] using h.2 realPlace

theorem restrictRealToComplex_of_isInduced {le : rationals ≤ F} {φ' : TotallyRealAndCMFunctoriality.Fam F} {φ} (h : TotallyRealAndCMFunctoriality.IsInd le φ' φ) : restrictRealParameterToComplex (φ.re realPlace) = ∑ e, atEmbedding φ' e := by
  let R : _ →+ _ := ⟨⟨restrictRealParameterToComplex, rfl⟩, fun _ _ => Multiset.add_bind ..⟩
  have fibre (v : InfinitePlace F) : ({e | InfinitePlace.mk e = v} : Finset (F →+* ℂ)) = {v.embedding, ComplexEmbedding.conjugate v.embedding} := by
    ext e
    simpa [eq_comm] using mk_eq_iff (φ := v.embedding) (ψ := e)
  change R _ = _
  rw [re_of_isInd h, map_add, map_sum, map_sum, ← Finset.sum_fiberwise _ InfinitePlace.mk, sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun v _ => ?_
  · rw [fibre, conjugate_embedding_eq_of_isReal v.2, Finset.pair_eq_singleton, Finset.sum_singleton, atEmbedding_real _ v.1.mk_embedding]
    rfl
  · have ne : ComplexEmbedding.conjugate v.1.embedding ≠ v.1.embedding := isComplex_iff.1 v.2
    rw [fibre, Finset.sum_pair ne.symm, atEmbedding_complex _ v.1.mk_embedding, atEmbedding_complex _ ((mk_conjugate_eq _).trans v.1.mk_embedding),
      if_pos rfl, if_neg ne]
    exact resRC_weilInductionComplexReal _

theorem angles_of_writes {P : Parameter chosen} {φ} (h : Writes P φ) : P.angles = (restrictRealParameterToComplex (φ.re realPlace)).map Prod.fst := by
  rw [Parameter.angles, h.real, restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr ?_
  rintro ⟨c | c, x⟩ - <;> rfl

theorem atEmbedding_isobaricParameter {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum F} (unitary : TotallyRealAndCMFunctoriality.Unitary S) (e) : atEmbedding (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) e = S.bind fun p => p.1.1.2.parameterAtEmbedding e := by
  have re (v) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v = S.bind fun p => p.1.1.2.parR v := Multiset.bind_congr fun p hp => by simp [unitary p hp, TotallyRealAndCMFunctoriality.cuspidalLocalParameters]
  have co (v) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co v = S.bind fun p => p.1.1.2.parC v := Multiset.bind_congr fun p hp => by simp [unitary p hp, TotallyRealAndCMFunctoriality.cuspidalLocalParameters]
  unfold atEmbedding AutomorphicRepresentationsGL.Cusp.parameterAtEmbedding
  split_ifs <;> simp only [re, co, restrictRealParameterToComplex, Multiset.bind_assoc, Multiset.map_bind]

theorem atEmbedding_of_isRes [IsTotallyReal F] {le : F ≤ E} {φ : TotallyRealAndCMFunctoriality.Fam F} {φ'} (h : TotallyRealAndCMFunctoriality.IsRes le φ φ') (e : E →+* ℂ) :
    atEmbedding φ' e = atEmbedding φ (e.comp (AutomorphicRepresentationsGL.incl le)) := by
  let v : AutomorphicRepresentationsGL.RP F := ⟨.mk (e.comp (AutomorphicRepresentationsGL.incl le)), IsTotallyReal.isReal _⟩
  rw [atEmbedding_real φ (v := v) rfl]
  rcases (InfinitePlace.mk e).isReal_or_isComplex with k | k
  · rw [atEmbedding_real φ' (v := ⟨_, k⟩) rfl, h.2.1 v _ rfl]
  · rw [atEmbedding_complex φ' (v := ⟨_, k⟩) rfl, h.2.2 v _ rfl, restrictRealToComplex_symm, ite_self]

end FontaineMazurTheory.Automorphy.CMFields

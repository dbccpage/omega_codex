import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.FieldHypotheses

set_option maxHeartbeats 400000

open NumberField Filter

namespace ReciprocityAllWeights.AdmissibleFields₃

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.EveryField FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Automorphy.Parameters
  FontaineMazurTheory.Automorphy.CMFields

section

open IntermediateField Polynomial

variable {L : Type} [Field L] [CharZero L] {i : L}

theorem finrank_adjoin (F : IntermediateField ℚ L) (hi : i ^ 2 = -1) (no : ∀ b : F, b ^ 2 ≠ -1) : Module.finrank F F⟮i⟯ = 2 := by
  have min := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two no)
    (x := i) (by simp [hi]) (monic_X_pow_sub_C _ two_ne_zero)
  have integral : _root_.IsIntegral F i := .of_pow two_pos (hi ▸ isIntegral_one.neg)
  rw [adjoin.finrank integral, ← min, natDegree_X_pow_sub_C]

theorem numberField_adjoin (F : IntermediateField ℚ L) [NumberField F] (hi : i ^ 2 = -1) : NumberField F⟮i⟯ :=
  have integral : _root_.IsIntegral F i := .of_pow two_pos (hi ▸ isIntegral_one.neg)
  have := adjoin.finiteDimensional integral
  .of_module_finite F _

theorem exists_cm (N : IntermediateField ℚ L) [NumberField N] [IsTotallyReal N] (hi : i ^ 2 = -1) :
    ∃ (K : IntermediateField ℚ L) (_ : NumberField K), IsCMField K ∧ N ≤ K ∧ ∀ E, N ≤ E → i ∈ E → K ≤ E := by
  obtain ⟨φ⟩ : Nonempty (N →+* ℂ) := inferInstance
  have real {K : Type} [Field K] {φ : K →+* ℂ} (h : ComplexEmbedding.IsReal φ) (x : K) : x ^ 2 ≠ -1 := fun e =>
    (sq_nonneg (h.embedding x)).not_gt (by simp [← map_pow, e])
  have := Module.Free.of_divisionRing N N⟮i⟯
  have : Algebra.IsQuadraticExtension N N⟮i⟯ := ⟨finrank_adjoin N hi (real (IsTotallyReal.complexEmbedding_isReal φ))⟩
  have field := numberField_adjoin N hi
  have : IsTotallyComplex N⟮i⟯ := ⟨fun v => InfinitePlace.isComplex_iff.2 fun h => real h (AdjoinSimple.gen N i) (Subtype.ext hi)⟩
  exact ⟨N⟮i⟯.toSubfield.toIntermediateField fun q => N⟮i⟯.algebraMap_mem ⟨_, N.algebraMap_mem q⟩, field,
    IsCMField.ofCMExtension N N⟮i⟯, fun x hx => N⟮i⟯.algebraMap_mem ⟨x, hx⟩,
    fun E le mem x hx => (adjoin_simple_le_iff (K := extendScalars le)).2 mem hx⟩

theorem Fields.exists_sqrt [IsAlgClosed L] (fields : Fields) (F : IntermediateField ℚ L) [NumberField F] (h : SolubleTowers.Admissible F) :
    ∃ (i : L) (E : IntermediateField ℚ L) (_ : NumberField E), i ^ 2 = -1 ∧ F ≤ E ∧ i ∈ E ∧ SolubleTowers.Admissible E := by
  by_cases no : ∀ b : F, b ^ 2 ≠ -1
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
    have field := numberField_adjoin F hi
    exact ⟨i, F⟮i⟯.toSubfield.toIntermediateField fun q => F⟮i⟯.algebraMap_mem ⟨_, F.algebraMap_mem q⟩, field, hi,
      fun x hx => F⟮i⟯.algebraMap_mem ⟨x, hx⟩, mem_adjoin_simple_self F i, fields.quadratic (K := F⟮i⟯) h (finrank_adjoin F hi no)⟩
  · obtain ⟨b, hb⟩ := not_forall.1 no
    exact ⟨b, F, ‹_›, by simpa using congrArg Subtype.val (not_not.1 hb), le_rfl, b.2, h⟩

theorem Fields.exists_fields [IsAlgClosed L] (fields : Fields) (F : IntermediateField ℚ L) [NumberField F] (h : SolubleTowers.Admissible F) :
    ∃ (K E : IntermediateField ℚ L) (_ : NumberField K) (_ : NumberField E), IsCMField K ∧ K ≤ E ∧ F ≤ E ∧ (∀ x ∈ realOrCMPart F, ↑x ∈ K) ∧
      SolubleTowers.Admissible E := by
  obtain ⟨M, kind, eq⟩ := Weights.exists_eq_realOrCMPart F
  obtain ⟨N, e, value⟩ : ∃ (N : IntermediateField ℚ L) (e : M ≃+* N), ∀ x, (e x : L) = (x : F) :=
    ⟨((algebraMap F L).comp M.subtype).toRatAlgHom.fieldRange, ((algebraMap F L).comp M.subtype).rangeRestrictFieldEquiv, fun _ => rfl⟩
  have : NumberField N := .of_ringEquiv M _ e
  have below : N ≤ F := fun x hx => by
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact (show ((y : F) : L) = x from (value y).symm.trans (congrArg Subtype.val hy)) ▸ (y : F).2
  obtain ⟨i, E, field, hi, le, mem, admissible⟩ := fields.exists_sqrt F h
  obtain ⟨K, fieldK, cm, leN, leE⟩ : ∃ (K : IntermediateField ℚ L) (_ : NumberField K), IsCMField K ∧ N ≤ K ∧ K ≤ E := by
    rcases kind with _ | _
    · have := IsTotallyReal.ofRingEquiv e
      obtain ⟨K, fieldK, cm, leN, least⟩ := exists_cm N hi
      exact ⟨K, fieldK, cm, leN, least E (below.trans le) mem⟩
    · exact ⟨N, this, isCMField_of_equiv e, le_rfl, below.trans le⟩
  exact ⟨K, E, fieldK, field, cm, leE, le, fun x mem => leN (value ⟨x, eq.le mem⟩ ▸ (e _).2), admissible⟩

end

variable {F E K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField E] [NumberField K] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {A : (F →+* ℂ) → Multiset ℂ} {W : (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) → Multiset ℤ}

theorem corresponds_baseChange (h : Corresponds σ w A W) (transfers : Transfers) (hF : SolubleTowers.Admissible F) (hE : SolubleTowers.Admissible E) (le : F ≤ E) :
    Corresponds σ w (fun φ : E →+* ℂ => A (φ.comp (AutomorphicRepresentationsGL.incl le))) W := by
  obtain ⟨τ, Z, trace, same, forms⟩ := h
  obtain ⟨bad, outside⟩ := same.exists_outside
  let _ := (AutomorphicRepresentationsGL.incl le).toAlgebra
  have : IsScalarTower F E CharactersWithLocalConditions.Qb := .of_algebraMap_eq' rfl
  have above := (outside.mono (bad' := bad ∪ Primes.ramified E) fun _ k _ => Finset.mem_union_left _ k).baseChangeTo E fun q hq k =>
    Finset.mem_union_right _ (Primes.mem_ramified.2 ⟨hq, k⟩)
  exact ⟨_, _, trace.res (fun g mem => mem_range_inclusion fun x => mem_range_inclusion_iff.1 mem (AutomorphicRepresentationsGL.incl le x)) above.1.isOpen, above.matches,
    forms.baseChange (transfers.pair F E hF hE).2⟩

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

theorem eq_centred (h : Corresponds σ w A W) (transfers : Transfers) [IsCMField K] (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K)
    (hE : SolubleTowers.Admissible E) (exact : InducesExactly E) (leK : K ≤ E) (leF : F ≤ E) (holds : ∀ x ∈ realOrCMPart F, ↑x ∈ K)
    (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : A (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = centred w (W e) := by
  obtain ⟨e', partner⟩ := exists_partner σ exact (transfers.tensor E hE) (σ.toRingHom.comp (e.comp (algebraMap E CharactersWithLocalConditions.Qb)))
  obtain ⟨_, _, _, character, separates⟩ := exists_separating σ (σ.toRingHom.comp (e.comp (algebraMap K CharactersWithLocalConditions.Qb)))
  have same := separates e' (partner (corresponds_baseChange character transfers hK hE leK))
  refine (partner (corresponds_baseChange h transfers hF hE leF)).trans (congrArg _ ?_)
  obtain ⟨_, _, trace, -⟩ := h
  exact trace.descends isComplete fun x mem => σ.injective (RingHom.congr_fun same ⟨x, holds x mem⟩)

variable {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {π : AutomorphicRepresentationsGL.UC F}

theorem matchesWeights (transfers : Transfers) [IsCMField K] (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) (hE : SolubleTowers.Admissible E)
    (exactF : InducesExactly F) (exactE : InducesExactly E) (leK : K ≤ E) (leF : F ≤ E) (holds : ∀ x ∈ realOrCMPart F, ↑x ∈ K)
    (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) (cont : Continuous ρ) (deRham : HasDeRhamCoefficients ρ) :
    MatchesWeights σ.toRingHom ρ w π := fun e => by
  choose W weights splits using exists_tateWeights cont deRham
  have exponents := exactF.exponents h (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))
  obtain ⟨Z, same, satake⟩ := h
  have eq := eq_centred ⟨_, Z, ⟨same.1, hasDeRhamTranslates deRham, weights⟩, same, hasForms_of_hasSatake satake⟩ transfers hF hK hE exactE leK leF holds e
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param] at eq
  generalize π.1.2.parameterAtEmbedding _ = B at eq exponents ⊢
  obtain ⟨k, rfl⟩ : ∃ k : Multiset ℕ, B = k.map fun a : ℕ => ((w - 2 * a : ℤ), 0) := by
    choose! a _ value using exponents
    exact ⟨B.map a, by rw [Multiset.map_map]; exact B.map_id.symm.trans (Multiset.map_congr rfl value)⟩
  have list : W e = k.map Nat.cast := Multiset.map_injective (f := fun a : ℤ => (w / 2 - a : ℂ)) (fun a b => by simp) <|
    eq.symm.trans (by simp [AutomorphicRepresentationsGL.pz, sub_div])
  exact ⟨k, by simpa [list] using splits e, rfl⟩

theorem At.of_form_of_realOrCM (fields : Fields) (transfers : Transfers) (kind : IsTotallyReal F ∨ IsCMField F) (form : TracesHaveForms F) : At F := by
  obtain ⟨K, _, cm, le⟩ : ∃ (K : CharactersWithLocalConditions.Fld) (_ : NumberField K), IsCMField K ∧ F ≤ K :=
    kind.elim (fun _ => exists_cm_above F) fun cm => ⟨F, ‹_›, cm, le_rfl⟩
  have hK := fields.realOrCM K (.inr cm)
  exact ⟨form, .of_totallyReal_or_cm kind, fun h cont deRham => matchesWeights transfers (fields.realOrCM F kind) hK hK (.of_totallyReal_or_cm kind)
    (.of_totallyReal_or_cm (.inr cm)) le_rfl le (fun x _ => le x.2) h cont deRham⟩

theorem At.of_form_of_admissible (fields : Fields) (transfers : Transfers) (exact : Exact) (hF : SolubleTowers.Admissible F) (form : TracesHaveForms F) : At F := by
  obtain ⟨K, E, _, _, cm, leK, leF, holds, hE⟩ : ∃ (K E : CharactersWithLocalConditions.Fld) (_ : NumberField K) (_ : NumberField E),
    IsCMField K ∧ K ≤ E ∧ F ≤ E ∧ (∀ x ∈ realOrCMPart F, ↑x ∈ K) ∧ SolubleTowers.Admissible E := fields.exists_fields F hF
  exact ⟨form, exact F hF, fun h cont deRham => matchesWeights transfers hF (fields.realOrCM K (.inr cm)) hE (exact F hF) (exact E hE) leK leF holds
    h cont deRham⟩

end ReciprocityAllWeights.AdmissibleFields₃

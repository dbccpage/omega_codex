import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Forms
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Weights
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.Descent

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.EveryField

open Character Character.Euler Traces.Galois Completion Parameters CMFields
open FontaineMazurTheory.Weights (IsGeometricTrace)

theorem isCMField_of_equiv {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsCMField K] (e : K ≃+* L) : IsCMField L := by
  let _ := e.toRingHom.toAlgebra
  have : IsTotallyComplex L := isTotallyComplex_of_algebra K L
  have : Algebra.IsQuadraticExtension (maximalRealSubfield K) L :=
    ⟨(AlgEquiv.ofRingEquiv (f := e) (R := maximalRealSubfield K) fun _ => rfl).toLinearEquiv.finrank_eq.symm.trans
      (Algebra.IsQuadraticExtension.finrank_eq_two _ K)⟩
  exact .ofCMExtension (maximalRealSubfield K) L

theorem exists_fields {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (F : IntermediateField ℚ L) [NumberField F] :
    ∃ (K E : IntermediateField ℚ L) (_ : NumberField K) (_ : NumberField E), IsCMField K ∧ K ≤ E ∧ F ≤ E ∧ ∀ x ∈ realOrCMPart F, ↑x ∈ K := by
  obtain ⟨M, kind, eq⟩ := Weights.exists_eq_realOrCMPart F
  obtain ⟨N, e, value⟩ : ∃ (N : IntermediateField ℚ L) (e : M ≃+* N), ∀ x, (e x : L) = (x : F) :=
    ⟨((algebraMap F L).comp M.subtype).toRatAlgHom.fieldRange, ((algebraMap F L).comp M.subtype).rangeRestrictFieldEquiv, fun _ => rfl⟩
  have : NumberField N := .of_ringEquiv M _ e
  obtain ⟨K, field, cm, le⟩ : ∃ (K : IntermediateField ℚ L) (_ : NumberField K), IsCMField K ∧ N ≤ K :=
    kind.elim (fun _ => have := IsTotallyReal.ofRingEquiv e; exists_cm_above N) fun _ => ⟨N, this, isCMField_of_equiv e, le_rfl⟩
  exact ⟨K, K ⊔ F, field, { to_finiteDimensional := IntermediateField.finiteDimensional_sup K F }, cm, le_sup_left, le_sup_right,
    fun x mem => le (value ⟨x, eq.le mem⟩ ▸ (e _).2)⟩

noncomputable def centred (w : ℕ) (h : Multiset ℤ) : Multiset ℂ := h.map fun a : ℤ => (w / 2 - a : ℂ)

variable {F E : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField E] {ℓ r w w' : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {A A' : (F →+* ℂ) → Multiset ℂ} {W W' : (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) → Multiset ℤ}

def Corresponds (σ : PadicAlgCl ℓ ≃+* ℂ) (w : ℕ) (A : (F →+* ℂ) → Multiset ℂ) (W : (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) → Multiset ℤ) : Prop :=
  ∃ τ Z, IsGeometricTrace (galois F) w τ W ∧ Matches σ.toRingHom w τ Z ∧ HasForms Z A

theorem Corresponds.mul (h : Corresponds σ w A W) (h' : Corresponds σ w' A' W') (tensor : SolubleTowers.TensorProductWithTemperedFactor F) :
    Corresponds σ (w + w') (fun φ => Weights.sums (A φ) (A' φ)) fun e => Weights.sums (W e) (W' e) :=
  have ⟨_, _, trace, same, forms⟩ := h
  have ⟨_, _, trace', same', forms'⟩ := h'
  ⟨_, _, trace.mul trace', same.product same', forms.mul forms' tensor (same.eventually_unitary.mono fun _ k => k.2)⟩

theorem Corresponds.baseChange (h : Corresponds σ w A W) (transfers : TransfersOverEveryField) (le : F ≤ E) :
    Corresponds σ w (fun φ : E →+* ℂ => A (φ.comp (AutomorphicRepresentationsGL.incl le))) W := by
  obtain ⟨τ, Z, trace, same, forms⟩ := h
  obtain ⟨bad, outside⟩ := same.exists_outside
  let _ := (AutomorphicRepresentationsGL.incl le).toAlgebra
  have : IsScalarTower F E CharactersWithLocalConditions.Qb := .of_algebraMap_eq' rfl
  have above := (outside.mono (bad' := bad ∪ Primes.ramified E) fun _ k _ => Finset.mem_union_left _ k).baseChangeTo E fun q hq k =>
    Finset.mem_union_right _ (Primes.mem_ramified.2 ⟨hq, k⟩)
  exact ⟨_, _, trace.res (fun g mem => mem_range_inclusion fun x => mem_range_inclusion_iff.1 mem (AutomorphicRepresentationsGL.incl le x)) above.1.isOpen, above.matches,
    forms.baseChange (transfers.baseChange F E)⟩

variable (F) in
theorem exists_trivial_form : ∃ π : AutomorphicRepresentationsGL.UC F, (∀ v, Equations.HasSatake v π.1.2 {1}) ∧ ∀ φ, π.1.2.parameterAtEmbedding φ = {(0, 0)} := by
  have one (v u) : (AutomorphicRepresentationsGL.Hecke.one F).loc v u = 1 := by rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl
  exact ⟨⟨⟨1, (AutomorphicRepresentationsGL.Hecke.one F).cusp⟩, one_pos, BaseChangeAndInduction.Ar.one_unitary⟩, fun v => ⟨_, UnitaryConverseTheorem.EulerProductLogSums.hm (AutomorphicRepresentationsGL.Hecke.one F) fun u _ => one v u, by simp [one, AutomorphicRepresentationsGL.ms]⟩,
    fun φ => AutomorphicRepresentationsGL.Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ φ 0 0 fun z => by simp [AutomorphicRepresentationsGL.chC, AutomorphicRepresentationsGL.Hecke.one]⟩

variable (σ) in
theorem exists_separating [IsCMField F] (φ₀ : F →+* ℂ) : ∃ (w : ℕ) (A : (F →+* ℂ) → Multiset ℂ) (W : _), Corresponds σ w A W ∧
    ∀ e, A φ₀ = centred w (W e) → σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)) = φ₀ := by
  classical
  obtain ⟨k, odd, separates⟩ : ∃ k : (F →+* ℂ) → ℤ, (∀ φ, k (ComplexEmbedding.conjugate φ) = -k φ) ∧ ∀ φ, k φ₀ = k φ → φ = φ₀ := by
    have complex : ComplexEmbedding.conjugate φ₀ ≠ φ₀ := IsTotallyComplex.complexEmbedding_not_isReal φ₀
    refine ⟨fun φ => (if φ = φ₀ then 1 else 0) - if ComplexEmbedding.conjugate φ = φ₀ then 1 else 0, fun φ => by simp, fun φ eq => by_contra fun ne => ?_⟩
    simp only [if_neg ne, if_neg complex, if_true] at eq
    split_ifs at eq <;> omega
  obtain ⟨N, pos, m, ψ, z, T, twist⟩ := exists_isAlgebraicTwist σ odd
  obtain ⟨π, satake, parameter⟩ := exists_trivial_form F
  refine ⟨2 * m, (T π).1.2.inf, _, ⟨_, _, ⟨twist.values.1, hasDeRhamTranslates twist.deRham, twist.weights⟩, twist.values,
    hasForms_of_hasSatake ((twist.satake π).mono fun v k => by simpa using k _ (satake v))⟩, fun e eq => separates _ ?_⟩
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, twist.parE, parameter] at eq
  simpa [AutomorphicRepresentationsGL.pz, centred, pos.ne'] using eq

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

theorem Corresponds.total (h : Corresponds σ w A W) (hF : InducesExactly F) {ι : Type} [Fintype ι] {e : ι → CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}
    (each : Function.Bijective fun i => (e i).comp (algebraMap F CharactersWithLocalConditions.Qb)) : ∑ φ, A φ = ∑ i, centred w (W (e i)) := by
  obtain ⟨τ, Z, trace, same, forms⟩ := h
  obtain ⟨n, π, attached, eq⟩ := forms.exists_areAttached same
  obtain ⟨P, belongs, angles⟩ := hF.exists_angles attached
  have total := congrArg (Multiset.map fun k : ℤ => (k / 2 : ℂ)) <|
    angles.symm.trans (angles_eq_sum isComplete trace.arith.choose_spec trace.deRham belongs each fun i => trace.weights (e i))
  simp only [CMFields.map_finset_sum, Multiset.map_map] at total
  refine .trans (Fintype.sum_congr _ _ fun φ => (eq φ).trans (Fintype.sum_congr _ _ fun i => ?_))
    (total.trans (Fintype.sum_congr _ _ fun i => Multiset.map_congr rfl fun a _ => by simp [sub_div]))
  refine (BaseChangeAndInduction.Ar.infChar_eq_pPart_param ..).trans (Multiset.map_congr rfl fun x mem => ?_)
  obtain ⟨a, -, rfl⟩ := hF.exponents_sum attached i φ x mem
  exact zero_add _

variable (σ) in
theorem exists_partner (hF : InducesExactly F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (φ : F →+* ℂ) :
    ∃ e, ∀ {w A W}, Corresponds σ w A W → A φ = centred w (W e) := by
  choose e lifts using fun φ : F →+* ℂ => exists_extension_embedding (Ω := CharactersWithLocalConditions.Qb) (σ.symm.toRingHom.comp φ)
  have each : Function.Bijective fun φ => (e φ).comp (algebraMap F CharactersWithLocalConditions.Qb) := by
    simp only [lifts]
    exact Function.bijective_iff_has_inverse.2 ⟨σ.toRingHom.comp, fun _ => RingHom.ext fun _ => σ.apply_symm_apply _,
      fun _ => RingHom.ext fun _ => σ.symm_apply_apply _⟩
  obtain ⟨φ', eq⟩ := Weights.exists_eq_of_sums (fun A B => ∃ w W, Corresponds σ w A W ∧ B = fun φ => centred w (W (e φ)))
    (by
      rintro A _ A' _ ⟨w, W, h, rfl⟩ ⟨w', W', h', rfl⟩
      exact ⟨_, _, h.mul h' tensor, funext fun φ => (Weights.map_sums (fun a b => by push_cast; ring) _ _).symm⟩)
    (by rintro A _ ⟨w, W, h, rfl⟩; exact h.total hF each) φ
  exact ⟨e φ', fun h => eq _ _ ⟨_, _, h, rfl⟩⟩

theorem Corresponds.eq_centred (h : Corresponds σ w A W) (transfers : TransfersOverEveryField) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) :
    A (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = centred w (W e) := by
  obtain ⟨K, E, _, _, cm, leK, leF, holds⟩ : ∃ (K E : CharactersWithLocalConditions.Fld) (_ : NumberField K) (_ : NumberField E),
    IsCMField K ∧ K ≤ E ∧ F ≤ E ∧ ∀ x ∈ realOrCMPart F, ↑x ∈ K := exists_fields F
  obtain ⟨e', partner⟩ := exists_partner σ (transfers.exact E) (transfers.tensor E) (σ.toRingHom.comp (e.comp (algebraMap E CharactersWithLocalConditions.Qb)))
  obtain ⟨_, _, _, character, separates⟩ := exists_separating σ (σ.toRingHom.comp (e.comp (algebraMap K CharactersWithLocalConditions.Qb)))
  have same := separates e' (partner (character.baseChange transfers leK))
  refine (partner (h.baseChange transfers leF)).trans (congrArg _ ?_)
  obtain ⟨_, _, trace, -⟩ := h
  exact trace.descends isComplete fun x mem => σ.injective (RingHom.congr_fun same ⟨x, holds x mem⟩)

variable {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {π : AutomorphicRepresentationsGL.UC F}

theorem matchesWeights (transfers : TransfersOverEveryField) (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) (cont : Continuous ρ)
    (deRham : HasDeRhamCoefficients ρ) : MatchesWeights σ.toRingHom ρ w π := fun e => by
  choose W weights splits using exists_tateWeights cont deRham
  have exponents := (transfers.exact F).exponents h (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))
  obtain ⟨Z, same, satake⟩ := h
  have eq := Corresponds.eq_centred ⟨_, Z, ⟨same.1, hasDeRhamTranslates deRham, weights⟩, same, hasForms_of_hasSatake satake⟩ transfers e
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param] at eq
  generalize π.1.2.parameterAtEmbedding _ = B at eq exponents ⊢
  obtain ⟨k, rfl⟩ : ∃ k : Multiset ℕ, B = k.map fun a : ℕ => ((w - 2 * a : ℤ), 0) := by
    choose! a _ value using exponents
    exact ⟨B.map a, by rw [Multiset.map_map]; exact B.map_id.symm.trans (Multiset.map_congr rfl value)⟩
  have list : W e = k.map Nat.cast := Multiset.map_injective (f := fun a : ℤ => (w / 2 - a : ℂ)) (fun a b => by simp) <|
    eq.symm.trans (by simp [AutomorphicRepresentationsGL.pz, sub_div])
  exact ⟨k, by simpa [list] using splits e, rfl⟩

end FontaineMazurTheory.Automorphy.EveryField

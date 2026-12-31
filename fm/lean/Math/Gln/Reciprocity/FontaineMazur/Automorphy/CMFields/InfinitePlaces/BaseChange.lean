import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Angles
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Spherical
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

open IntermediateField Polynomial in
theorem exists_cm_above {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] (F : IntermediateField ℚ L) [NumberField F] [IsTotallyReal F] :
    ∃ (E : IntermediateField ℚ L) (_ : NumberField E), IsCMField E ∧ F ≤ E := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have real {K : Type} [Field K] {φ : K →+* ℂ} (h : ComplexEmbedding.IsReal φ) (x : K) : x ^ 2 ≠ -1 := fun e =>
    (sq_nonneg (h.embedding x)).not_gt (by simp [← map_pow, e])
  have min := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two (real (IsTotallyReal.complexEmbedding_isReal φ)))
    (x := i) (by simp [hi]) (monic_X_pow_sub_C _ two_ne_zero)
  have integral : _root_.IsIntegral F i := .of_pow two_pos (hi ▸ isIntegral_one.neg)
  have := adjoin.finiteDimensional integral
  have := Module.Free.of_divisionRing F F⟮i⟯
  have : Algebra.IsQuadraticExtension F F⟮i⟯ := ⟨by rw [adjoin.finrank integral, ← min, natDegree_X_pow_sub_C]⟩
  have field : NumberField F⟮i⟯ := .of_module_finite F _
  have : IsTotallyComplex F⟮i⟯ := ⟨fun v => InfinitePlace.isComplex_iff.2 fun h => real h (AdjoinSimple.gen F i) (Subtype.ext hi)⟩
  exact ⟨F⟮i⟯.toSubfield.toIntermediateField fun q => F⟮i⟯.algebraMap_mem ⟨_, F.algebraMap_mem q⟩, field,
    IsCMField.ofCMExtension F F⟮i⟯, fun x hx => F⟮i⟯.algebraMap_mem ⟨x, hx⟩⟩

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

def AreAttached (σ : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) (π : Fin n → AutomorphicRepresentationsGL.UC F) : Prop :=
  ∃ Z : Fin n → Completion.System F, Matches σ w τ (fun v => ∑ i, Z i v) ∧ ∀ i, ∀ᶠ v in cofinite, Equations.HasSatake v (π i).1.2 (Z i v)

theorem map_finset_sum {ι α β : Type} [Fintype ι] (f : α → β) (s : ι → Multiset α) : (∑ i, s i).map f = ∑ i, (s i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) ..

variable [Correspondence]

theorem AreAttached.exists_angles {π : Fin n → AutomorphicRepresentationsGL.UC F} (h : AreAttached σ w τ π) (hF : IsTotallyReal F ∨ IsCMField F) :
    ∃ P, Belongs σ cuspidal w (ind (galois F) τ) P ∧ P.angles = ∑ e, (∑ i, (π i).1.2.parameterAtEmbedding e).map Prod.fst := by
  obtain ⟨Z, h, sat⟩ := h
  obtain ⟨φ, P, each, belongs⟩ := exists_induction_sum h sat hF
  refine ⟨_, belongs, (map_sum (⟨⟨Parameter.angles, rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : Parameter chosen →+ _) P _).trans ?_⟩
  simp only [map_finset_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (angles_of_writes (each i).2).trans ?_
  rw [restrictRealToComplex_of_isInduced (each i).1, map_finset_sum, atEmbedding_recC]

open SymmetricPowerDeduction.Loc in
theorem IsAttached.exists_baseChange {π : AutomorphicRepresentationsGL.UC F} (h : IsAttached σ w τ π) (hF : IsTotallyReal F ∨ IsCMField F) :
    ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E) (le : F ≤ E) (n : ℕ) (π' : Fin n → AutomorphicRepresentationsGL.UC E), IsCMField E ∧ AreAttached σ w (res (galois E) τ) π' ∧
      ∀ e, ∑ i, (π' i).1.2.parameterAtEmbedding e = π.1.2.parameterAtEmbedding (e.comp (AutomorphicRepresentationsGL.incl le)) := by
  obtain ⟨Z, h, satake⟩ := h
  obtain ⟨bad, outside⟩ := h.exists_outside
  rcases hF with real | cm
  swap
  · have same : res (galois F) τ = τ := Set.indicator_eq_self.2 (Function.support_subset_iff'.2 outside.1.isTrace.zero)
    exact ⟨F, ‹_›, le_rfl, 1, fun _ => π, cm, ⟨fun _ => Z, by simpa [same] using h, fun _ => satake⟩, fun e => Fin.sum_univ_one _⟩
  obtain ⟨E, field, cm, le⟩ : ∃ (E : CharactersWithLocalConditions.Fld) (_ : NumberField E), IsCMField E ∧ F ≤ E := exists_cm_above F
  obtain ⟨S, unitary, restricts⟩ := Correspondence.transfers.isobaricBaseChangeCM F E le cm π
  obtain ⟨n, f, list⟩ : ∃ (n : ℕ) (f : Fin n → _), S = Finset.univ.val.map f := ⟨_, S.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have sum {α : Type} (g : _ → Multiset α) : S.bind g = ∑ i, g (f i) := by rw [list, Multiset.bind_map]; rfl
  let _ := (AutomorphicRepresentationsGL.incl le).toAlgebra
  have : IsScalarTower F E CharactersWithLocalConditions.Qb := .of_algebraMap_eq' rfl
  have all : ∀ᶠ u in cofinite, Unr (∑ i, (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (f i).1).fin u) ∧ sat (∑ i, (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (f i).1).fin u) = baseChangeTo E Z u := by
    filter_upwards [tendsto_residueChar.eventually (eventually_above satake)] with u k
    obtain ⟨unr, eq⟩ := unramified_of_hasSatake (k (u.under (𝓞 F)) u.residueChar_under)
    obtain ⟨above, restriction⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds F E le (fun _ => rfl) u
    have fin : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin u = ∑ i, (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (f i).1).fin u :=
      .trans (Multiset.bind_congr fun p hp => by simp [unitary p hp, shift]) (sum fun p => (TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin u)
    rw [← fin, restricts.1 _ u above, baseChangeTo, ← eq]
    exact restriction _ unr
  refine ⟨E, field, le, n, fun i => (f i).1, cm, ⟨fun i u => sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters (f i).1).fin u), ?_, fun i => all.mono fun u k => ?_⟩, fun e => ?_⟩
  · exact ((outside.mono (bad' := bad ∪ Primes.ramified E) fun _ k _ => Finset.mem_union_left _ k).baseChangeTo E fun q hq k =>
      Finset.mem_union_right _ (Primes.mem_ramified.2 ⟨hq, k⟩)).matches.congr (all.mono fun u k => k.2.symm.trans (map_finset_sum ..))
  · exact hasSatake_of_unr fun a ha => k.1 a (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, ha⟩)
  · exact ((atEmbedding_isobaricParameter unitary e).trans (sum _)).symm.trans (atEmbedding_of_isRes restricts e)

end FontaineMazurTheory.Automorphy.CMFields

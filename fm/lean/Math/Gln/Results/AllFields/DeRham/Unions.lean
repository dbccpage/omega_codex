import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.AllFields.DeRham.GaloisStableLattice
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.FiniteExtensions
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.DeRhamQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.NumberFieldsOfAgreement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison ReciprocityAllWeights.EtaleCohomologyOfVarieties.Constancy

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}}

theorem acycMap {Λ B B' : Type} [CommRing Λ] [CommRing B] [CommRing B'] {q : X ⟶ Spec (.of B)} (pbc : EtaleCohomologyTheory.UniversalPushforwardBaseChange Λ q) {j : B →+* B'}
    (base : EtaleCohomologyTheory.AcycMap Λ (spectrumMap₂ j)) {q' : Y ⟶ Spec (.of B')} {g : Y ⟶ X} (square : IsPullback g q' q (spectrumMap₂ j)) : EtaleCohomologyTheory.AcycMap Λ g := by
  intro M ⟨b, hb⟩
  obtain ⟨L, φ, hL, push⟩ := EtaleCohomologyTheory.DerivedArrowOver.exists_push q M b
  obtain ⟨φ', change⟩ := EtaleCohomologyTheory.exists_isBC square φ (EtaleCohomologyTheory.DerivedArrowOver.cartesianArrow g M) (EtaleCohomologyTheory.DerivedArrowOver.cartesianArrow _ L) (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _) (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have push' := pbc.baseChangeAlong_of_properBaseChange _ φ' φ _ _ change ⟨b, hb⟩ push
  refine EtaleCohomologyTheory.DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ q) rfl (add_zero 0) ?_ push.acyc
  rw [← change.w]
  exact push'.acyc.comp (base L ⟨b, hL⟩) _ _

section

variable {k F Ω Ω' : Type} [Field k] [CharZero k] [Field F] [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω'] {f : X ⟶ Spec (.of k)}

theorem bijective_closed (hf : EtaleCohomologyTheory.IsProj f) {a : k →+* Ω} {a' : k →+* Ω'} (j : Ω →+* Ω') (h : j.comp a = a') (i : ℕ) :
    Function.Bijective (integralCohomologyPullback ℓ (along f j h) i) :=
  integralCohomologyPullback_bijective (fun n => (acycMap (EtaleCohomologyTheory.properBaseChange_of_isProj (n := ℓ ^ (n + 1)) (by rw [Nat.cast_pow]; exact (Functor.isUnit ℓ a).pow _)
    (hf.bc a (IsPullback.of_hasPullback f (spectrumMap₂ a)))) (fun _ _ => (EtaleCohomologyTheory.DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _))
    (isPullback_along h)).acyc (EtaleCohomologyTheory.DerivedArrowOver.cst_isCartesianOfDegree _) (EtaleCohomologyTheory.bounded_single₂ _)) i

theorem corresponds [Algebra k Ω] [Algebra F Ω'] (hf : EtaleCohomologyTheory.IsProj f) (i : ℕ) {a : k →+* F} {s : Ω →+* Ω'}
    (h : s.comp (algebraMap k Ω) = (algebraMap F Ω').comp a) :
    Corresponds ℓ f (pullback.snd f (spectrumMap₂ a)) i fun (σ : Gal(Ω/k)) (g : Gal(Ω'/F)) => ∀ x, s (σ x) = g (s x) := by
  obtain ⟨c, hc⟩ := exists_equiv (ℓ := ℓ) (Ω := Ω') (IsPullback.of_hasPullback f (spectrumMap₂ a)) i
  have bij := bijective_closed (ℓ := ℓ) hf s h i
  obtain ⟨c', hc'⟩ := exists_conj ((LinearEquiv.ofBijective _ bij).trans c)
  refine ⟨c', fun σ g comm => hc' _ _ ?_⟩
  have fix : (g : Ω' →+* Ω').comp ((algebraMap F Ω').comp a) = (algebraMap F Ω').comp a := RingHom.ext fun z => g.commutes (a z)
  refine Number.trans_apply₂ bij ?_ (hc g fix)
  rw [← integralCohomologyPullback_comp, ← integralCohomologyPullback_comp, galMap_eq_along (comp_algebraMap σ),
    Number.along_square h (comp_algebraMap σ) fix (RingHom.ext comm)]

end

theorem deR_local (stable : St_Stable) (Q : SimpleWeightsOverQp₂) (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] F]
    {f : X ⟶ Spec (.of F)} (hf : IsUnion f) {i r : ℕ} {ρ : Gal(PadicAlgCl ℓ/F) →* GL (Fin r) (PadicAlgCl ℓ)} {L : PadicHodge.LRep ℓ r}
    (h : IsCohomology f i ρ) (hL : ∀ g : Gal(PadicAlgCl ℓ/F), L (g.restrictScalars ℚ_[ℓ]) = ρ g) : PadicHodge.DeR F.fixingSubgroup L := by
  obtain ⟨m, R, b, cont, hb, wt⟩ := Q ℓ _ (stable.restrict (K := ℚ_[ℓ]) f hf) i
  have := (stable.proj f hf).isProper
  exact Summand.deR (summand_of_isCohomology _ F f _ rfl ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).mapMatrix.toMonoidHom.comp R) b
    (cont.matrix_map continuous_subtype_val) (adm_of_hasWeights cont wt) hb h hL) F.fixingSubgroup_isOpen

theorem union (stable : St_Stable) (fin : St_Fin) (Q : SimpleWeightsOverQp₂) : St_Union := by
  intro k _ ℓ _ E f hf i ι
  have proj := stable.proj f hf
  have := proj.isProper
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated E := EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom f
  obtain ⟨r, ρ, hρ, cont⟩ := exists_continuous (Ω := CharactersWithLocalConditions.Qb) f
    (fin ℓ CharactersWithLocalConditions.Qb _ (stable.bc f (algebraMap k CharactersWithLocalConditions.Qb) _ _ (IsPullback.of_hasPullback _ _) hf)) i
  refine ⟨r, ρ, hρ, (ReciprocityAllWeights.LocalGlobalCompatibility.deRhamAgrees k ℓ r _ (cont.comp (Number.continuous_autCongr ι))).2.2 fun e H L loc => ?_⟩
  obtain ⟨group, value⟩ := loc
  obtain ⟨F, a, _, ha, fixes⟩ := Number.exists_field ℚ_[ℓ] (e.comp (algebraMap k (AlgebraicClosure k)))
  obtain rfl : F.fixingSubgroup = H := Subgroup.ext fun g => (fixes g).trans (group g).symm
  obtain ⟨ρ', coh, same⟩ := (corresponds (ℓ := ℓ) (Ω' := PadicAlgCl ℓ) proj i (a := a) (s := e.comp ι.toRingEquiv.toRingHom)
    (RingHom.ext fun x => (congrArg e (ι.commutes x)).trans (ha x).symm)).exists_isCohomology hρ
  refine deR_local stable Q F (stable.bc f a _ _ (IsPullback.of_hasPullback _ _) hf) coh fun g => ?_
  obtain ⟨s, hs⟩ := Number.exists_restriction (k := k) e g.toRingEquiv fun x =>
    (congrArg g (ha x).symm).trans ((g.commutes (a x)).trans (ha x))
  exact (value (g.restrictScalars ℚ_[ℓ]) s hs).trans
    (same (ι.autCongr.symm s) g fun x => (congrArg e (Number.autCongr_symm_apply ι s x)).trans (hs (ι x)))

end MainClauses.ArithmeticGeometry.Mixed.Dr

import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.RankOneValuations
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B B' B'' : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing B''] {X Y Z : Scheme.{0}}
  {f : X ⟶ Spec (.of A)} {d : ℕ}


theorem Functor.acycMap {Λ : Type} [CommRing Λ] {p : X ⟶ Spec (.of B)} (good : EtaleCohomologyTheory.Good Λ d p) {j : B →+* B'}
    (base : EtaleCohomologyTheory.AcycMap Λ (spectrumMap₂ j)) {p' : Y ⟶ Spec (.of B')} {g : Y ⟶ X} (square : IsPullback g p' p (spectrumMap₂ j)) : EtaleCohomologyTheory.AcycMap Λ g := by
  intro M ⟨b, hb⟩
  obtain ⟨L, φ, hL, push⟩ := EtaleCohomologyTheory.DerivedArrowOver.exists_push p M b
  obtain ⟨φ', change⟩ := EtaleCohomologyTheory.exists_isBC square φ (EtaleCohomologyTheory.DerivedArrowOver.cartesianArrow g M) (EtaleCohomologyTheory.DerivedArrowOver.cartesianArrow _ L) (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _) (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have push' := good.pbc.baseChangeAlong_of_properBaseChange _ φ' φ _ _ change ⟨b, hb⟩ push
  refine EtaleCohomologyTheory.DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ p) rfl (add_zero 0) ?_ push.acyc
  rw [← change.w]
  exact push'.acyc.comp (base L ⟨b, hL⟩) _ _

variable (ℓ) in
theorem Functor.isUnit [Algebra ℚ A] (a : A →+* B) : IsUnit (ℓ : B) := by
  have unit : IsUnit (ℓ : ℚ) := (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit
  have := unit.map (a.comp (algebraMap ℚ A))
  rwa [map_natCast] at this

variable (ℓ) in
theorem Functor.good [Algebra ℚ A] (hf : SP d f) (a : A →+* B) (n : ℕ) :
    EtaleCohomologyTheory.Good (ZMod (ℓ ^ (n + 1))) d (pullback.snd f (spectrumMap₂ a)) := EtaleCohomologyTheory.good_of_smoothProper (Functor.isUnit ℓ a) (EtaleCohomologyTheory.sp_pullback_snd_spm hf a) n

variable [Algebra ℚ A] {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']

theorem bijective_closed (hf : SP d f) {a : A →+* Ω} {a' : A →+* Ω'} (j : Ω →+* Ω') (h : j.comp a = a') (i : ℕ) :
    Function.Bijective (integralCohomologyPullback ℓ (along f j h) i) :=
  integralCohomologyPullback_bijective (fun n => (Functor.acycMap (Functor.good ℓ hf a n)
    (fun _ _ => (EtaleCohomologyTheory.DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (EtaleCohomologyTheory.DerivedArrowOver.cart_isCartesianOfDegree _ _)) (isPullback_along h)).acyc
    (EtaleCohomologyTheory.DerivedArrowOver.cst_isCartesianOfDegree _) (EtaleCohomologyTheory.bounded_single₂ _)) i

variable {O : ValuationSubring Ω}

theorem IsRankOne.trait (h : IsRankOne O) : EtaleCohomologyTheory.Trait O Ω :=
  have := isAlgClosed_residueField O
  { toHenselianLocalRing := henselianLocalRing O
    sep := (inferInstance : IsSepClosed (IsLocalRing.ResidueField O))
    dom := inferInstance
    fr := inferInstance
    icl := inferInstance
    cl := inferInstance
    cl' := this
    two := h.two
    op := h.isOpenImmersion }

theorem bijective_generic (hf : SP d f) (hO : IsRankOne O) {a : A →+* O} {a' : A →+* Ω} (h : (algebraMap O Ω).comp a = a') (i : ℕ) :
    Function.Bijective (integralCohomologyPullback ℓ (along f (algebraMap O Ω) h) i) :=
  have := hO.trait
  integralCohomologyPullback_bijective (fun n => (EtaleCohomologyTheory.isPush_u_genericFibre (K := Ω) (Functor.isUnit ℓ a) (Functor.good ℓ hf a n) (isPullback_along h)).acyc) i

theorem bijective_special (hf : SP d f) (hO : IsRankOne O) {a : A →+* O} {a' : A →+* IsLocalRing.ResidueField O}
    (h : (IsLocalRing.residue O).comp a = a') (i : ℕ) : Function.Bijective (integralCohomologyPullback ℓ (along f (IsLocalRing.residue O) h) i) :=
  have := hO.trait
  integralCohomologyPullback_bijective (fun n => (EtaleCohomologyTheory.acycMap_specialFibre (K := Ω) (Functor.isUnit ℓ a) (Functor.good ℓ hf a n) (isPullback_along h)).acyc
    (EtaleCohomologyTheory.DerivedArrowOver.cst_isCartesianOfDegree _) (EtaleCohomologyTheory.bounded_single₂ _)) i

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

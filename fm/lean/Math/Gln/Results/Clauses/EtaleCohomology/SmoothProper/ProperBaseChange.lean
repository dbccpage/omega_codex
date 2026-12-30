import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison
import Gln.AlgebraicGeometry.Flattening.Chow.Main

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedCategory EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Proper

theorem exists_univ {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B}
    (adj : F ⊣ G) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (I : A) [Injective I] :
    ∃ φ : F.mapDerivedCategory.obj ((singleFunctor B 0).obj (G.obj I)) ⟶ (singleFunctor A 0).obj I, Univ F.mapDerivedCategory φ := by
  have k (n) : Injective (((CochainComplex.singleFunctor A 0).obj I).X n) := by
    by_cases h : n = 0
    · exact .of_iso (HomologicalComplex.singleObjXIsoOfEq _ 0 I n h).symm ‹_›
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 I n h).injective
  have : ∀ n, Injective (((G.mapHomologicalComplex _).obj ((CochainComplex.singleFunctor A 0).obj I)).X n) := fun n => adj.map_injective _ (k n)
  have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex _).obj ((CochainComplex.singleFunctor A 0).obj I)) 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj => G.map_isZero (CochainComplex.isZero_of_isStrictlyGE _ 0 j hj)
  have := CochainComplex.isKInjective_of_injective ((CochainComplex.singleFunctor A 0).obj I) 0
  have := CochainComplex.isKInjective_of_injective ((G.mapHomologicalComplex _).obj ((CochainComplex.singleFunctor A 0).obj I)) 0
  exact ⟨_, univ_iso_comp _ (Q.mapIso ((G.mapCochainComplexSingleFunctor 0).app I).symm) (univ_derivedCounit adj _)⟩

variable {Λ : Type} [CommRing Λ] {X Y S : Scheme.{0}}

theorem exists_push (q : Y ⟶ X) (I : Sh Λ Y) [Injective I] : ∃ φ : DerivedArrowOver q 0 ((singleTerm₂ Λ Y).obj I) ((singleTerm₂ Λ X).obj ((push Λ q).obj I)), φ.IsPush := by
  obtain ⟨φ, univ⟩ := exists_univ (etalePullbackPushAdj Λ q) I
  exact ⟨DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl φ), (DerivedArrowOver.isPush_iff_univ _).2 (univ_comp_iso _ univ ((shiftFunctorZero' (D Λ Y) (0 : ℤ) rfl).symm.app _))⟩

theorem acycMap_of_cover {X₀ Y₀ : Scheme.{0}} {q : Y ⟶ X} [Surjective q] {i : X₀ ⟶ X} {j : Y₀ ⟶ Y} {q₀ : Y₀ ⟶ X₀} (sq : IsPullback j q₀ q i)
    (hq : BCAlong Λ q i) (hj : AcycMap Λ j) : AcycMap Λ i := by
  refine acycMap_of_embed i fun F => ?_
  obtain ⟨φ, hφ⟩ := exists_push q (Injective.under ((pb Λ q).obj F))
  have := (etalePullbackPushAdj Λ q).isRightAdjoint
  refine ⟨_, (etalePullbackPushAdj Λ q).unit.app F ≫ (push Λ q).map (Injective.ι _), mono_comp' (mono_unit q F) inferInstance, ?_⟩
  obtain ⟨φ', bc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow j _) (DerivedArrowOver.cartesianArrow i _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine DerivedArrowOver.Acyc.of_comp_left bc.sq.w.symm (add_zero 0) ?_ (hq _ _ _ _ bc (bounded_single₂ _) hφ).acyc
  rw [bc.w]
  exact (hj _ (bounded_single₂ _)).comp hφ.acyc _ _

theorem properBaseChange_of_cover (π : Y ⟶ X) [Surjective π] (p : X ⟶ S) [IsProper p] (hπ : UniversalPushforwardBaseChange Λ π) (h : UniversalPushforwardBaseChange Λ (π ≫ p)) : UniversalPushforwardBaseChange Λ p := by
  refine PStalk.pbc fun A _ _ g XA X₀ pA gA i p₀ s₁ s₂ => ?_
  have : IsProper pA := MorphismProperty.of_isPullback s₁ ‹_›
  have : IsProper p₀ := MorphismProperty.of_isPullback s₂ ‹_›
  have := IsQuasiCompactSeparated.of_hom pA
  have := IsQuasiCompactSeparated.of_hom p₀
  have t₁ := IsPullback.of_hasPullback π gA
  have t₂ := IsPullback.of_hasPullback (pullback.snd π gA) i
  exact acycMap_of_cover t₂ ((hπ.bc t₁).baseChangeAlong_of_properBaseChange i) (h.pstalk A g _ _ _ _ (t₁.paste_vert s₁) (t₂.paste_vert s₂))

theorem pbc {n : ℕ} [Tor Λ n] {R : Type} [CommRing R] (u : IsUnit (n : R)) (f : X ⟶ Sp R) [IsProper f] : UniversalPushforwardBaseChange Λ f := by
  obtain ⟨Y, π, -, _, _, -, pr⟩ := FlatteningTheory.Chow.headAll _ X f
  obtain ⟨m, e, _, he⟩ := (SchemeModifications.isHProjective_iff _).1 (pr ‹_›)
  have h : UniversalPushforwardBaseChange Λ (π ≫ f) := properBaseChange_of_isProj u ⟨m, e, inferInstance, he⟩
  have : IsClosedImmersion (pullback.lift π (𝟙 Y) (Category.id_comp _).symm ≫ pullback.snd f (π ≫ f)) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (pullback.lift π (𝟙 Y) (Category.id_comp _).symm) (pullback.snd f (π ≫ f))
  have k := (universalPushforwardBaseChange_integral (Λ := Λ) (pullback.lift π (𝟙 Y) (Category.id_comp _).symm)).comp (h.bc (IsPullback.of_hasPullback f (π ≫ f)).flip)
  rw [pullback.lift_fst] at k
  exact properBaseChange_of_cover π f k h

end MainClauses.ArithmeticGeometry.Proper

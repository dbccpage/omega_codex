import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StalkStatements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TransposeSpecialWeights
open IntegralModel₂ MiddleDegreeVanishing SpecialFibreFiniteness

variable {Λ : Type} [CommRing Λ]

theorem isWtS_comp_iff {X G Γ Y' : SmallScheme₂} {p : G ⟶ X} (jΓ : Γ ⟶ G) {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P K' : D Λ X}
    (φ : DerivedArrowOver p 0 JG P) (u : DerivedArrowOver (𝟙 X) 0 K' P) {Ω : Type} [Field Ω] {x₁ x₂ : Sp Ω ⟶ X} (e : x₁ = x₂)
    {y : Sp Ω ⟶ Y'} {g : Y' ⟶ X} {N : D Λ Y'} (α : DerivedArrowOver y 0 (done Λ (Sp Ω)) N) (β : DerivedArrowOver g 0 N K')
    (h₁ : y ≫ g = x₁) (h₂ : y ≫ g = x₂) (m : (Sp Ω ⟶ Γ) → Λ) :
    IsStalkWeight jΓ eG φ u x₁ (α.comp β x₁ 0 h₁) m ↔ IsStalkWeight jΓ eG φ u x₂ (α.comp β x₂ 0 h₂) m := by
  subst e; rfl

theorem fin_s {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (hL : LiftP O K) {A : IntegralModel₂ O K}
    (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (hQ : γ.flip.HasFiniteTargets s.Y s.Y) {V V' : A.M.Opens} (hV : V ≤ s.Y) (hV' : V' ≤ s.Y)
    (L : LocalCompactificationData (Λ := Λ) A γ V V') ⦃Xs' Vs' Gs Γs : SmallScheme₂⦄ (is' : Xs' ⟶ L.X') (fs' : Xs' ⟶ Sp (ResidueField O))
    (sqs' : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O))) (js' : Vs' ⟶ Xs') (specialOpenToSecondOpen : Vs' ⟶ V'.toScheme)
    (secondSpecialOpenSquare : IsPullback specialOpenToSecondOpen js' L.j' is') (ig : Gs ⟶ L.G) (p₁s : Gs ⟶ Xs') (sq₁ : IsPullback ig p₁s L.p₁ is')
    (jΓs : Γs ⟶ Gs) (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (sqΓ : IsPullback iΓ jΓs L.jΓ ig) (q₁s : Γs ⟶ Vs')
    (hq₁ : jΓs ≫ p₁s = q₁s ≫ js') (firstProjection_comm : q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁) (x : Sp (ResidueField O) ⟶ Vs')
    (hx : x ≫ js' ≫ fs' = 𝟙 _) : {a : Sp (ResidueField O) ⟶ Γs | a ≫ q₁s = x}.Finite := by
  have hx' : (x ≫ specialOpenToSecondOpen) ≫ V'.ι ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [← L.hj', Category.assoc, ← Category.assoc specialOpenToSecondOpen, secondSpecialOpenSquare.w, Category.assoc, sqs'.w, ← Category.assoc,
      ← Category.assoc, Category.assoc x, hx, Category.id_comp]
  have hF := finite_rationalPoints_over hL γ s hQ hV hV' (x ≫ specialOpenToSecondOpen) hx'
  refine Set.Finite.of_finite_image (f := fun a => a ≫ iΓ) (hF.subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    show (a ≫ iΓ) ≫ (γ.Γo V' V).ι ≫ γ.c₁ = (x ≫ specialOpenToSecondOpen) ≫ V'.ι
    rw [← L.hq₁, Category.assoc, ← Category.assoc iΓ, ← firstProjection_comm, ← Category.assoc, ← Category.assoc]
    have ha' : a ≫ q₁s = x := ha
    rw [ha', Category.assoc]
  · intro a₁ h₁ a₂ h₂ h
    have h₁' : a₁ ≫ q₁s = x := h₁
    have h₂' : a₂ ≫ q₁s = x := h₂
    have h' : a₁ ≫ iΓ = a₂ ≫ iΓ := h
    apply sqΓ.hom_ext h'
    apply sq₁.hom_ext
    · rw [Category.assoc, Category.assoc, ← sqΓ.w, ← Category.assoc, ← Category.assoc, h']
    · rw [Category.assoc, Category.assoc, hq₁, ← Category.assoc, ← Category.assoc, h₁', h₂']

end TransposeSpecialWeights

open TransposeSpecialWeights in
theorem transposeVanishesOnDivisor_of (Λ : Type) [CommRing Λ] (l : ℕ) (hR : RestrictionVanishing.ResVan Λ) (hW : WtL Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hG : GcEx Λ l)
    (hD : OpDef Λ l) : TransposeVanishesOnDivisor Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hY V V' hV hV' aV aV' L
  intro Xs' Vs' Gs Γs is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare _ ig p₁s sq₁ jΓs _ iΓ sqΓ q₁s hq₁ firstProjection_comm t' hZt' Js' JGs es' eGs
    hes' special_isExtensionByZero as' ag has' hag Ps' φs' χ' hb' us' hus'
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  have hfs' : IsProj fs' := L.pf'.bc _ sqs'
  have : IsProper fs' := hfs'.isProper
  have : SmoothOfRelativeDimension n (V'.ι ≫ A.f) := by
    have h : SmoothOfRelativeDimension (0 + n) (A.M.homOfLE hV' ≫ s.Y.ι ≫ A.f) := inferInstance
    rw [zero_add, ← Category.assoc, Scheme.homOfLE_ι] at h
    exact h
  have h0' : SmoothOfRelativeDimension n (L.j' ≫ L.f') := by rw [L.hj']; infer_instance
  have : SmoothOfRelativeDimension n (js' ≫ fs') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (secondSpecialOpenSquare.paste_vert sqs') h0'
  have : Smooth (js' ≫ fs') := SmoothOfRelativeDimension.smooth n _
  have : LocallyOfFiniteType (js' ≫ fs') := inferInstance
  have : IsProper p₁s := MorphismProperty.of_isPullback sq₁ L.pr₁
  have hP₁ : UniversalPushforwardBaseChange Λ p₁s := L.pb₁.bc sq₁
  have : IsAffine V'.toScheme := aV'
  have : IsAffineHom is' := MorphismProperty.of_isPullback sqs'.flip inferInstance
  have : IsAffineHom specialOpenToSecondOpen := MorphismProperty.of_isPullback secondSpecialOpenSquare.flip inferInstance
  have : IsAffine Vs' := isAffine_of_isAffineHom specialOpenToSecondOpen
  have : IsProper L.f' := L.pf'.isProper
  have : IsQuasiCompactSeparated L.X' := IsQuasiCompactSeparated.of_hom L.f'
  have : IsQuasiCompactSeparated Xs' := IsQuasiCompactSeparated.of_hom fs'
  have hφs' : φs'.IsPush := (L.pb₁.baseChangeAlong_of_properBaseChange is') φs' L.φ' ag χ' hb' (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hG) L.hφ'
  have hw : ∀ x : Sp (ResidueField O) ⟶ Vs', x ≫ js' ≫ fs' = 𝟙 _ → x (closedPoint _) ∈ SectionZeroSet t' →
      IsStalkWeight jΓs eGs φs' us' (x ≫ js') ((DerivedArrowOver.u x).comp es' (x ≫ js') 0) fun _ => 0 := by
    intro x hx hxZ
    have hx' : (x ≫ specialOpenToSecondOpen) ≫ V'.ι ≫ A.f = specMapOfRingHom₂ (residue O) := by
      rw [← L.hj', Category.assoc, ← Category.assoc specialOpenToSecondOpen, secondSpecialOpenSquare.w, Category.assoc, sqs'.w, ← Category.assoc,
        ← Category.assoc, Category.assoc x, hx, Category.id_comp]
    have hxZ' : ((x ≫ specialOpenToSecondOpen) ≫ V'.ι) (closedPoint _) ∈ Z := by
      exact (hZt' (x (closedPoint _))).1 hxZ
    have H0 := ZeroWeightVanishing.wt_zero hW hU hG hD hl hLP A γ n s Z hY hV hV' L (x ≫ specialOpenToSecondOpen) hx' hxZ'
    have eF : (x ≫ js') ≫ is' = (x ≫ specialOpenToSecondOpen) ≫ L.j' := by
      rw [Category.assoc, Category.assoc, secondSpecialOpenSquare.w]
    have hfr : ((DerivedArrowOver.u x).comp es' (x ≫ js') 0).comp as' ((x ≫ specialOpenToSecondOpen) ≫ L.j') 0 (by rw [← eF]) =
        (DerivedArrowOver.u (x ≫ specialOpenToSecondOpen)).comp L.eV' ((x ≫ specialOpenToSecondOpen) ≫ L.j') 0 := by
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) es' as' (fg := js' ≫ is') (a := 0) (b := 0) (c := 0) rfl rfl (by rw [← eF, Category.assoc]) (by omega)
        (by omega) (by omega), has',
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u x) (DerivedArrowOver.u specialOpenToSecondOpen) L.eV' (ef := x ≫ specialOpenToSecondOpen) (a := 0) (b := 0) (c := 0) rfl (by rw [secondSpecialOpenSquare.w]) rfl (by omega)
        (by omega) (by omega), DerivedArrowOver.cst_comp]
    rw [← hfr] at H0
    have H1 := (isWtS_comp_iff L.jΓ L.eG L.φ' L.u' eF.symm ((DerivedArrowOver.u x).comp es' (x ≫ js') 0) as' eF rfl _).1 H0
    have H2 := weightBaseChange_holds Λ L.p₁ p₁s is' ig sq₁ L.jΓ jΓs iΓ sqΓ L.eG eGs ag L.hG special_isExtensionByZero hag L.φ' φs' χ' hb' L.u' us'
      as' hus' (x ≫ js') ((DerivedArrowOver.u x).comp es' (x ≫ js') 0) (fun _ => (0 : Λ)) H1
    exact H2
  obtain ⟨Q', ρ', hρ'⟩ : ∃ (Q' : D Λ Xs') (ρ' : DerivedArrowOver (𝟙 Xs') 0 Q' Js'), IsRes (js' '' SectionZeroSet t') ρ' :=
    RestrictionExistence.res_ex js' t' hes'
  exact ⟨Q', ρ', hρ', hR (ResidueField O) fs' js' p₁s hP₁ jΓs q₁s hq₁
    (fun x hx => fin_s hLP γ s hY.qf' hV hV' L is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare ig p₁s sq₁ jΓs iΓ sqΓ q₁s hq₁ firstProjection_comm x hx)
    es' eGs hes' special_isExtensionByZero φs' hφs' us' t' hw ρ' hρ'⟩

end NearbyCycles

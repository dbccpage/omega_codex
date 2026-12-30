import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SuperspecialStep
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceSpecialLeg
open IntegralModel₂
variable {Λ : Type} [CommRing Λ]

theorem fib_fin {k : Type} [Field k] [IsAlgClosed k] {F : SmallScheme₂} (pF : F ⟶ Sp k) [IsProper pF]
    (h : ∀ z₁ z₂ : Sp k ⟶ F, z₁ ≫ pF = 𝟙 _ → z₂ ≫ pF = 𝟙 _ → z₁ = z₂) : IsFinite pF := by
  have : IsIntegralHom pF := MiddleDegreeVanishing.properQuasiFiniteIntegral_holds (𝟙 (Sp k)) pF fun x => by
    have hx : x.1 = 𝟙 _ := by simpa using x.2
    refine Set.Subsingleton.finite fun a ha b hb => h a b ?_ ?_
    · rw [Set.mem_ofPred_eq] at ha; rw [ha, hx]
    · rw [Set.mem_ofPred_eq] at hb; rw [hb, hx]
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType pF).2 ⟨inferInstance, inferInstance⟩

theorem bij_sub {α β : Type*} {f : α → β} (hf : Function.Bijective f) : Subsingleton β ↔ Subsingleton α :=
  (Equiv.ofBijective f hf).subsingleton_congr.symm


theorem isClosedImmersion_spm_residue (O : Type) [CommRing O] [IsLocalRing O] : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem leg {A C : IntegralModel₂ O K} (c : C.M ⟶ A.M) (oc : c ≫ A.f = C.f) [IsProper c] (hc : UniversalPushforwardBaseChange Λ c)
    (Y : A.M.Opens) (U : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → ∃! z : C.SpecialFibrePoints₂, z.map c oc = x)
    {As Cs : SmallScheme₂} (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O)) (sq : IsPullback i fs A.f (specMapOfRingHom₂ (residue O)))
    (iC : Cs ⟶ C.M) (fC : Cs ⟶ Sp (ResidueField O)) (sqC : IsPullback iC fC C.f (specMapOfRingHom₂ (residue O)))
    (cs : Cs ⟶ As) (w₁ : cs ≫ i = iC ≫ c) (w₂ : cs ≫ fs = fC)
    {Jx : D Λ As} {ι : DerivedArrowOver (𝟙 As) 0 (done Λ As) Jx} (hι : IsSub (i ⁻¹' (Y : Set A.M)ᶜ) ι)
    {JC : D Λ Cs} {ιC : DerivedArrowOver (𝟙 Cs) 0 (done Λ Cs) JC} (hιC : IsSub (cs ⁻¹' (i ⁻¹' (Y : Set A.M)ᶜ)) ιC)
    (b : ℤ) : Subsingleton (EtaleHypercohomology Jx b) ↔ Subsingleton (EtaleHypercohomology JC b) := by
  have := (inferInstance : Trait O K).cl'
  have sqc : IsPullback iC cs c i := IsPullback.of_bot (by rw [w₂, oc]; exact sqC) w₁.symm sq
  have hcs : UniversalPushforwardBaseChange Λ cs := hc.bc sqc
  have : IsProper cs := MorphismProperty.of_isPullback (P := @IsProper) sqc inferInstance
  have : LocallyOfFiniteType fs := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) := isClosedImmersion_spm_residue O
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have : IsQuasiCompactSeparated As := IsQuasiCompactSeparated.of_hom i
  have hcl : IsClosed (cs ⁻¹' (i ⁻¹' (Y : Set A.M)ᶜ)) :=
    (Y.isOpen.isClosed_compl.preimage i.continuous).preimage cs.continuous
  obtain ⟨ψ, hψ, -⟩ := IsSub.lift (DerivedArrowOver.u cs) hιC hι hcl subset_rfl
  have hψc : ψ.IsCartesianOfDegree := IsSub.lift_isCartesianOfDegree (DerivedArrowOver.u cs) hιC hι (DerivedArrowOver.cst_isCartesianOfDegree _) hψ
  obtain ⟨n₀, hn₀⟩ : Bdd (done Λ As) := bounded_single₂ _
  have hB : Bdd Jx := ⟨n₀, hι.isGE n₀⟩
  have hA : ψ.Acyc := by
    refine AcyclicFibreCriterion.acyc_fib cs hcs fs hB ψ hψc fun x hx => ?_
    by_cases hY : i (x (closedPoint _)) ∈ Y
    · right
      intro F pF xF hF
      have : IsProper pF := MorphismProperty.of_isPullback (P := @IsProper) hF inferInstance
      let Qx : A.SpecialFibrePoints₂ := ⟨x ≫ i, by rw [Category.assoc, sq.w, ← Category.assoc, hx, Category.id_comp]⟩
      obtain ⟨z, hz, hzu⟩ := U Qx hY
      have hz1 : z.1 ≫ c = x ≫ i := congrArg Subtype.val hz
      have hCs : ∀ a a' : Sp (ResidueField O) ⟶ Cs, a ≫ fC = 𝟙 _ → a' ≫ fC = 𝟙 _ → a ≫ iC = a' ≫ iC → a = a' :=
        fun a a' ha ha' h => sqC.hom_ext h (by rw [ha, ha'])
      have qt : ∀ a : Sp (ResidueField O) ⟶ Cs, a ≫ fC = 𝟙 _ → (a ≫ iC) ≫ C.f = specMapOfRingHom₂ (residue O) := fun a ha => by
        rw [Category.assoc, sqC.w, ← Category.assoc, ha, Category.id_comp]
      have onF : ∀ a : Sp (ResidueField O) ⟶ F, a ≫ pF = 𝟙 _ → (a ≫ xF) ≫ fC = 𝟙 _ ∧ (a ≫ xF) ≫ cs = x := fun a ha => by
        have e : (a ≫ xF) ≫ cs = x := by rw [Category.assoc, hF.w, ← Category.assoc, ha, Category.id_comp]
        refine ⟨?_, e⟩
        rw [← w₂, ← Category.assoc, e, hx]
      refine ⟨fib_fin pF fun a a' ha ha' => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := onF a ha
        obtain ⟨h1', h2'⟩ := onF a' ha'
        have e1 : (⟨(a ≫ xF) ≫ iC, qt _ h1⟩ : C.SpecialFibrePoints₂) = z := hzu _ (Subtype.ext (by
          show ((a ≫ xF) ≫ iC) ≫ c = x ≫ i
          rw [Category.assoc, ← w₁, ← Category.assoc, h2]))
        have e2 : (⟨(a' ≫ xF) ≫ iC, qt _ h1'⟩ : C.SpecialFibrePoints₂) = z := hzu _ (Subtype.ext (by
          show ((a' ≫ xF) ≫ iC) ≫ c = x ≫ i
          rw [Category.assoc, ← w₁, ← Category.assoc, h2']))
        have e3 : a ≫ xF = a' ≫ xF := hCs _ _ h1 h1' (congrArg Subtype.val (e1.trans e2.symm))
        exact hF.hom_ext e3 (by rw [ha, ha'])
      · have hw : z.1 ≫ C.f = 𝟙 _ ≫ specMapOfRingHom₂ (residue O) := by rw [z.2, Category.id_comp]
        let w := sqC.lift z.1 (𝟙 _) hw
        have hwx : w ≫ cs = x := sq.hom_ext (by rw [Category.assoc, w₁, ← Category.assoc, sqC.lift_fst, hz1])
          (by rw [Category.assoc, w₂, sqC.lift_snd, hx])
        refine ⟨hF.lift w (𝟙 _) (by rw [hwx, Category.id_comp]), hF.lift_snd _ _ _, fun a ha => ?_⟩
        obtain ⟨h1, h2⟩ := onF a ha
        have e1 : (⟨(a ≫ xF) ≫ iC, qt _ h1⟩ : C.SpecialFibrePoints₂) = z := hzu _ (Subtype.ext (by
          show ((a ≫ xF) ≫ iC) ≫ c = x ≫ i
          rw [Category.assoc, ← w₁, ← Category.assoc, h2]))
        have e3 : a ≫ xF = w := hCs _ _ h1 (sqC.lift_snd _ _ _)
          ((congrArg Subtype.val e1).trans (sqC.lift_fst _ _ _).symm)
        exact hF.hom_ext (by rw [e3, hF.lift_fst]) (by rw [ha, hF.lift_snd])
    · left
      exact hι.1 ⟨_, x⟩ hY
  exact (CorrespondenceSpecialLeg.bij_sub (hA b b (zero_add b))).symm

end CorrespondenceSpecialLeg
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialPointExtensionality
open IntegralModel₂
variable {Λ : Type} [CommRing Λ]

theorem eq_of_pts {k : Type} [Field k] [IsAlgClosed k] {X : SmallScheme₂} (f : X ⟶ Sp k) [LocallyOfFiniteType f]
    {Z₁ Z₂ : Set X} (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (h : ∀ x : Sp k ⟶ X, x ≫ f = 𝟙 _ → (x (closedPoint k) ∈ Z₁ ↔ x (closedPoint k) ∈ Z₂)) : Z₁ = Z₂ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have e : Z₁ ∩ closedPoints X = Z₂ ∩ closedPoints X := by
    ext y
    refine ⟨fun ⟨hy, hc⟩ => ⟨?_, hc⟩, fun ⟨hy, hc⟩ => ⟨?_, hc⟩⟩
    · have := (h _ (pointOfClosedPoint_comp f y hc)).1
      have ha : (pointOfClosedPoint f y hc) (closedPoint k) = y := pointOfClosedPoint_apply f y hc _
      rw [ha] at this
      exact this hy
    · have := (h _ (pointOfClosedPoint_comp f y hc)).2
      have ha : (pointOfClosedPoint f y hc) (closedPoint k) = y := pointOfClosedPoint_apply f y hc _
      rw [ha] at this
      exact this hy
  rw [← h₁.closure_eq, ← h₂.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure h₁.isLocallyClosed,
    ← JacobsonSpace.closure_inter_closedPoints_eq_closure h₂.isLocallyClosed, e]


variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem pt_comp {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (p : X) : (f ≫ g) p = g (f p) := Scheme.Hom.comp_apply f g p

theorem ext_one {A' A C : IntegralModel₂ O K} (c₁ : C.M ⟶ A'.M) (c₂ : C.M ⟶ A.M) (o₁ : c₁ ≫ A'.f = C.f)
    (o₂ : c₂ ≫ A.f = C.f) [IsProper c₁] [IsProper c₂] (h₁ : UniversalPushforwardBaseChange Λ c₁) (h₂ : UniversalPushforwardBaseChange Λ c₂)
    (Y' : A'.M.Opens) (Y : A.M.Opens) (hR : ∀ z : C.SpecialFibrePoints₂, ((z.map c₁ o₁).pt ∈ Y' ↔ (z.map c₂ o₂).pt ∈ Y))
    (U₂ : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → ∃! z : C.SpecialFibrePoints₂, z.map c₂ o₂ = x)
    (U₁ : ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ Y' → ∃! z : C.SpecialFibrePoints₂, z.map c₁ o₁ = x') (n : ℕ) :
    ExtensionByZeroVanishingBelow Λ n A' Y' → ExtensionByZeroVanishingBelow Λ n A Y := by
  intro hE As i fs sq Jx ι hι b hb
  have := (inferInstance : Trait O K).cl'
  have sqC := IsPullback.of_hasPullback C.f (specMapOfRingHom₂ (residue O))
  have sq' := IsPullback.of_hasPullback A'.f (specMapOfRingHom₂ (residue O))
  have : LocallyOfFiniteType (pullback.snd C.f (specMapOfRingHom₂ (residue O))) := inferInstance
  have e₂ : (pullback.fst C.f (specMapOfRingHom₂ (residue O)) ≫ c₂) ≫ A.f = pullback.snd C.f (specMapOfRingHom₂ (residue O)) ≫ specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, o₂, sqC.w]
  have e₁ : (pullback.fst C.f (specMapOfRingHom₂ (residue O)) ≫ c₁) ≫ A'.f = pullback.snd C.f (specMapOfRingHom₂ (residue O)) ≫ specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, o₁, sqC.w]
  let cs₂ := sq.lift _ _ e₂
  let cs₁ := sq'.lift _ _ e₁
  have hT : cs₁ ⁻¹' (pullback.fst A'.f (specMapOfRingHom₂ (residue O)) ⁻¹' (Y' : Set A'.M)ᶜ) = cs₂ ⁻¹' (i ⁻¹' (Y : Set A.M)ᶜ) := by
    refine SpecialPointExtensionality.eq_of_pts (pullback.snd C.f (specMapOfRingHom₂ (residue O)))
      ((Y'.isOpen.isClosed_compl.preimage (Scheme.Hom.continuous _)).preimage cs₁.continuous)
      ((Y.isOpen.isClosed_compl.preimage i.continuous).preimage cs₂.continuous) fun x hx => ?_
    have hq : (x ≫ pullback.fst C.f (specMapOfRingHom₂ (residue O))) ≫ C.f = specMapOfRingHom₂ (residue O) := by
      rw [Category.assoc, sqC.w, ← Category.assoc, hx, Category.id_comp]
    have := hR ⟨_, hq⟩
    have a₁ : pullback.fst A'.f (specMapOfRingHom₂ (residue O)) (cs₁ (x (closedPoint _))) =
        c₁ (pullback.fst C.f (specMapOfRingHom₂ (residue O)) (x (closedPoint _))) := by
      rw [← pt_comp, ← pt_comp, sq'.lift_fst]
    have a₂ : i (cs₂ (x (closedPoint _))) = c₂ (pullback.fst C.f (specMapOfRingHom₂ (residue O)) (x (closedPoint _))) := by
      rw [← pt_comp, ← pt_comp, sq.lift_fst]
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, a₁, a₂]
    exact not_congr this
  obtain ⟨J', P', R, hs', -, -, -⟩ := exists_res_tri (Λ := Λ)
    (Y'.isOpen.isClosed_compl.preimage (Scheme.Hom.continuous (pullback.fst A'.f (specMapOfRingHom₂ (residue O))))) (done Λ _)
  obtain ⟨JC, PC, RC, hsC, -, -, -⟩ := exists_res_tri (Λ := Λ)
    ((Y.isOpen.isClosed_compl.preimage i.continuous).preimage cs₂.continuous) (done Λ (pullback C.f (specMapOfRingHom₂ (residue O))))
  have h0 := hE _ _ sq' R.a hs' b hb
  have l₁ := CorrespondenceSpecialLeg.leg c₁ o₁ h₁ Y' U₁ _ _ sq' _ _ sqC cs₁ (sq'.lift_fst _ _ _) (sq'.lift_snd _ _ _) hs'
    (hT ▸ hsC) b
  have l₂ := CorrespondenceSpecialLeg.leg c₂ o₂ h₂ Y U₂ i fs sq _ _ sqC cs₂ (sq.lift_fst _ _ _) (sq.lift_snd _ _ _) hι hsC b
  exact l₂.2 (l₁.1 h0)

end SpecialPointExtensionality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂
namespace ProperBaseChangeLeg₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem fst_leg_mem_iff_snd_leg_mem (hL : LiftP O K) {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (Y' : A'.M.Opens) (Y : A.M.Opens)
    (hR : ∀ y' y, γ.Rel y' y → (y'.red.pt ∈ Y' ↔ y.red.pt ∈ Y)) (z : γ.C.SpecialFibrePoints₂) :
    (z.map γ.c₁ γ.o₁).pt ∈ Y' ↔ (z.map γ.c₂ γ.o₂).pt ∈ Y := by
  obtain ⟨y, hy, -⟩ := hL γ.C z ⊤ (by simp)
  have e₁ : (y.map γ.c₁ γ.o₁).red = z.map γ.c₁ γ.o₁ := Subtype.ext (by
    rw [← hy]; exact (Category.assoc _ _ _).symm)
  have e₂ : (y.map γ.c₂ γ.o₂).red = z.map γ.c₂ γ.o₂ := Subtype.ext (by
    rw [← hy]; exact (Category.assoc _ _ _).symm)
  rw [← e₁, ← e₂]
  exact hR _ _ ⟨y, rfl, rfl⟩


theorem surj_of {X Y : SmallScheme₂} (f : X ⟶ Y) [IsDominant f] [UniversallyClosed f] : Surjective f := by
  refine ⟨fun y => ?_⟩
  have hc : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hd : closure (Set.range f) = Set.univ := f.denseRange.closure_range
  rw [hc.closure_eq] at hd
  show y ∈ Set.range f
  rw [hd]; trivial

omit [Trait O K] in
theorem properBaseChange_leg (Λ : Type) [CommRing Λ] {B A C : IntegralModel₂ O K} (hB : B.HasProperBaseChange Λ) (d : C.M ⟶ B.M) (c : C.M ⟶ A.M)
    (w : d ≫ B.f = c ≫ A.f) [IsFinite (pullback.lift d c w)] [IsProper c] : UniversalPushforwardBaseChange Λ c := by
  set g := pullback.lift d c w
  let c' := g.imageι ≫ pullback.snd B.f A.f
  have hc : g.toImage ≫ c' = c := by
    show g.toImage ≫ g.imageι ≫ pullback.snd B.f A.f = c
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]; exact pullback.lift_snd _ _ _
  have : IsFinite g.toImage := by
    have : IsFinite (g.toImage ≫ g.imageι) := by simpa
    exact IsFinite.of_comp _ g.imageι
  have : Surjective g.toImage := surj_of _
  have : UniversallyClosed (g.toImage ≫ c') := by rw [hc]; infer_instance
  have : UniversallyClosed c' := UniversallyClosed.of_comp_surjective g.toImage c'
  have : IsProper c' := ⟨⟩
  have hi : pullback.lift (g.imageι ≫ pullback.fst B.f A.f) c' (by simp [c', pullback.condition]) = g.imageι :=
    pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd])
  have h₁ : UniversalPushforwardBaseChange Λ c' := hB A.f (g.imageι ≫ pullback.fst B.f A.f) c' (by simp [c', pullback.condition])
    (by rw [hi]; infer_instance) inferInstance
  rw [← hc]
  exact (universalPushforwardBaseChange_integral _).comp h₁

end ProperBaseChangeLeg₂

theorem extV_iff_of_properBaseChange (l : ℕ) : ForallTraits l fun O K _ _ _ _ => ∀ (Λ : Type) [CommRing Λ] (n : ℕ)
    (A' A : IntegralModel₂ O K) (γ : ModelCorrespondence A' A) (Y' : A'.M.Opens) (Y : A.M.Opens), UniversalPushforwardBaseChange Λ γ.c₁ → UniversalPushforwardBaseChange Λ γ.c₂ →
    (∀ y' y, γ.Rel y' y → (y'.red.pt ∈ Y' ↔ y.red.pt ∈ Y)) →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₂ γ.o₂ = x) →
    (∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ Y' → ∃! z : γ.C.SpecialFibrePoints₂, z.map γ.c₁ γ.o₁ = x') →
    (ExtensionByZeroVanishingBelow Λ n A' Y' ↔ ExtensionByZeroVanishingBelow Λ n A Y) := by
  intro O K _ _ _ _ _ _ hLP Λ _ n A' A γ Y' Y h₁ h₂ hR U₂ U₁
  have hq := ProperBaseChangeLeg₂.fst_leg_mem_iff_snd_leg_mem hLP γ Y' Y hR
  exact ⟨SpecialPointExtensionality.ext_one γ.c₁ γ.c₂ γ.o₁ γ.o₂ h₁ h₂ Y' Y hq U₂ U₁ n,
    SpecialPointExtensionality.ext_one γ.c₂ γ.c₁ γ.o₂ γ.o₁ h₂ h₁ Y Y' (fun z => (hq z).symm) U₁ U₂ n⟩

theorem extRot (l : ℕ) (hM : ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k], ModelProperties Λ l) : ExtRot l := by
  intro O K _ _ _ _ _ hl hLP Λ _ k _ n A' A γ Y' Y hA' hA hR U₂ U₁
  have hPB := (hM Λ k O K hl hLP).2.1
  have h₂ : UniversalPushforwardBaseChange Λ γ.c₂ := ProperBaseChangeLeg₂.properBaseChange_leg Λ (hPB A' hA') γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm)
  have e : pullback.lift γ.c₂ γ.c₁ (γ.o₂.trans γ.o₁.symm) =
      pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) ≫ (pullbackSymmetry A'.f A.f).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
    · rw [pullback.lift_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
  have : IsFinite (pullback.lift γ.c₂ γ.c₁ (γ.o₂.trans γ.o₁.symm)) := by rw [e]; infer_instance
  have h₁ : UniversalPushforwardBaseChange Λ γ.c₁ := ProperBaseChangeLeg₂.properBaseChange_leg Λ (hPB A hA) γ.c₂ γ.c₁ (γ.o₂.trans γ.o₁.symm)
  exact extV_iff_of_properBaseChange l O K hl hLP Λ n A' A γ Y' Y h₁ h₂ hR U₂ U₁

end NearbyCycles
end
end

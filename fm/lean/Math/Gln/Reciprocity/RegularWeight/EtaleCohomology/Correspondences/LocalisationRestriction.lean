import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace LocalisationRestrictionCartesian
variable {Λ : Type} [CommRing Λ]

theorem localisationRestriction_isCartesian {X Z : SmallScheme₂} (t : ClosedPair X) (K : D Λ X) (x : Z ⟶ X) (hT : Set.range x.base ⊆ t.T) :
    ((DerivedArrowOver.cartesianArrow x (lc t K).P).comp (lc t K).ρ x 0).IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun z _ => ?_
  have c1 : ((DerivedArrowOver.cartesianArrow (z.x ≫ x) (lc t K).P).comp (lc t K).ρ (z.x ≫ x) 0).IsCartesianOfDegree :=
    (lc t K).hρ.2 (z.map x) (hT ⟨z.pt, rfl⟩)
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow z.x _) (DerivedArrowOver.cartesianArrow x (lc t K).P) (lc t K).ρ rfl (Category.comp_id x)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact (res_comp_iff c1 _).1 ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (add_zero 0))

theorem comp_inj {X Z : SmallScheme₂} (x : Z ⟶ X) {P K : D Λ X} (ρ : DerivedArrowOver (𝟙 X) 0 P K)
    (hρ : ((DerivedArrowOver.cartesianArrow x P).comp ρ x 0).IsCartesianOfDegree) {N : D Λ Z} (c₁ c₂ : DerivedArrowOver x 0 N P)
    (h : c₁.comp ρ x 0 = c₂.comp ρ x 0) : c₁ = c₂ := by
  obtain ⟨α₁, hα₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x P).bij (𝟙 Z) x (Category.id_comp x) 0 0 (add_zero 0) N).2 c₁
  obtain ⟨α₂, hα₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x P).bij (𝟙 Z) x (Category.id_comp x) 0 0 (add_zero 0) N).2 c₂
  simp only at hα₁ hα₂
  subst hα₁ hα₂
  have e : α₁ = α₂ := by
    apply (hρ.bij (𝟙 Z) x (Category.id_comp x) 0 0 (add_zero 0) N).1
    simp only
    rw [← DerivedArrowOver.comp_assoc α₁ (DerivedArrowOver.cartesianArrow x P) ρ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
      (add_zero 0) (add_zero 0) (add_zero 0), h,
      DerivedArrowOver.comp_assoc α₂ (DerivedArrowOver.cartesianArrow x P) ρ (Category.id_comp x) (Category.comp_id x) (Category.comp_id x)
      (add_zero 0) (add_zero 0) (add_zero 0)]
  rw [e]

end LocalisationRestrictionCartesian
open LocalisationRestrictionCartesian in
theorem FibreTransportAtPoint.trEx (Λ : Type) [CommRing Λ] : FibreTransportAtPoint.TrEx Λ := by
  intro _ X Z s x hx K _ N β
  have hT : Set.range x.base ⊆ s.t.T := fun p hp => (hx hp).2.1
  have hY : Set.range x.base ⊆ Set.range s.Y.ι.base := by
    rw [Scheme.Opens.range_ι]; exact fun p hp => (hx hp).1
  have hρ := localisationRestriction_isCartesian s.t K x hT
  obtain ⟨α₀, hα₀⟩ := (hρ.bij (𝟙 Z) x (Category.id_comp x) 0 0 (add_zero 0) N).2 β
  simp only at hα₀
  obtain ⟨c, hc⟩ : ∃ c : DerivedArrowOver x 0 N (lc s.t K).P, c.comp (lc s.t K).ρ x 0 = β := by
    refine ⟨α₀.comp (DerivedArrowOver.cartesianArrow x (lc s.t K).P) x 0, ?_⟩
    rw [DerivedArrowOver.comp_assoc α₀ (DerivedArrowOver.cartesianArrow x (lc s.t K).P) (lc s.t K).ρ (Category.id_comp x) (Category.comp_id x)
      (Category.comp_id x) (add_zero 0) (add_zero 0) (add_zero 0)]
    exact hα₀
  obtain ⟨v, hv⟩ : ∃ v : Z ⟶ s.Y.toScheme, v ≫ s.Y.ι = x := ⟨_, IsOpenImmersion.lift_fac _ _ hY⟩
  obtain ⟨a, ha⟩ : ∃ a : DerivedArrowOver v 0 N (s.inn K), a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) x 0 hv = c.comp (lc s.t K).ι x 0 :=
    ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij v x hv 0 0 (add_zero 0) N).2 (c.comp (lc s.t K).ι x 0)
  refine ⟨a.comp (s.res K) x 0 hv, ⟨v, hv, a, c, rfl, hc, ha⟩, fun e he => ?_⟩
  obtain ⟨v', hv', a', c', he', hc', ha'⟩ := he
  have hvv : v' = v := by rw [← cancel_mono s.Y.ι, hv, hv']
  subst hvv
  have hcc : c' = c := by
    apply comp_inj x (lc s.t K).ρ hρ
    rw [hc', hc]
  subst hcc
  have haa : a' = a := by
    have key := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)).bij v' x hv 0 0 (add_zero 0) N).1
    exact key (ha'.trans ha.symm)
  subst haa
  rw [← he']

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

namespace FibreTransportCut
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem assoc0 {W X Y Z : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {J : D Λ W} {K₁ : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (α : DerivedArrowOver e 0 J K₁) (φ : DerivedArrowOver f 0 K₁ L) (ψ : DerivedArrowOver g 0 L M) {ef : W ⟶ Y} {fg : X ⟶ Z} {efg : W ⟶ Z}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) :
    (α.comp φ ef 0 h₁).comp ψ efg 0 h₃ = α.comp (φ.comp ψ fg 0 h₂) efg 0 h₄ :=
  DerivedArrowOver.comp_assoc α φ ψ h₁ h₂ h₃ (by omega) (by omega) (by omega)
theorem trAt_pre {X Z W : SmallScheme₂} {s : TruncationPiece X} {x : Z ⟶ X} {K : D Λ X} {N : D Λ Z} {β : DerivedArrowOver x 0 N K}
    {e : DerivedArrowOver x 0 N (s.ob K)} (he : FibreTransportAtPoint.TrAt Λ s x β e) (z : W ⟶ Z) {N' : D Λ W} (ζ : DerivedArrowOver z 0 N' N) (zx : W ⟶ X)
    (h : z ≫ x = zx) : FibreTransportAtPoint.TrAt Λ s zx (ζ.comp β zx 0 h) (ζ.comp e zx 0 h) := by
  obtain ⟨v, hv, a, c, ha, hc, hac⟩ := he
  have hv' : (z ≫ v) ≫ s.Y.ι = zx := by rw [Category.assoc, hv, h]
  have hzv : z ≫ (v ≫ s.Y.ι) = zx := by rw [hv, h]
  refine ⟨z ≫ v, hv', ζ.comp a (z ≫ v) 0 rfl, ζ.comp c zx 0 h, ?_, ?_, ?_⟩
  · rw [assoc0 ζ a (s.res K) rfl hv hv' h, ha]
  · rw [assoc0 ζ c (lc s.t K).ρ h (Category.comp_id x) (Category.comp_id zx) h, hc]
  · exact (assoc0 ζ a (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) rfl hv hv' h).trans
      ((congrArg (fun q => DerivedArrowOver.comp ζ q zx 0 h) hac).trans
        (assoc0 ζ c (lc s.t K).ι h (Category.comp_id x) (Category.comp_id zx) h).symm)
theorem comp_inj {X Y₀ W : SmallScheme₂} (j : Y₀ ⟶ X) {K L : D Λ X} (η : DerivedArrowOver (𝟙 X) 0 K L)
    (hη : ((DerivedArrowOver.cartesianArrow j K).comp η j 0).IsCartesianOfDegree) (x : W ⟶ X) (w : W ⟶ Y₀) (hw : w ≫ j = x) {N : D Λ W}
    (e₁ e₂ : DerivedArrowOver x 0 N K) (h : e₁.comp η x 0 = e₂.comp η x 0) : e₁ = e₂ := by
  obtain ⟨β₁, hβ₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij w x hw 0 0 (by omega) N).2 e₁
  obtain ⟨β₂, hβ₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij w x hw 0 0 (by omega) N).2 e₂
  simp only at hβ₁ hβ₂
  subst hβ₁ hβ₂
  have e : β₁ = β₂ := by
    apply (hη.bij w x hw 0 0 (by omega) N).1
    simp only
    rw [← assoc0 β₁ (DerivedArrowOver.cartesianArrow j K) η hw (Category.comp_id j) (Category.comp_id x) hw, h,
      assoc0 β₂ (DerivedArrowOver.cartesianArrow j K) η hw (Category.comp_id j) (Category.comp_id x) hw]
  rw [e]
theorem frC_spec' {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M}
    {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) :
    (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ _) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁) :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) =>
    r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 rfl = s'.fr Λ (a ≫ κ.c₁))
    ((DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _) a (a ≫ κ.c₁) rfl 0 0 (by simp) _).2 _)
theorem frB_spec' {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M}
    {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))} (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') :
    (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a.up 0 (done Λ (Sp (ResidueField O))) J' => r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1)
    ((DerivedArrowOver.IsCartesianOfDegree.bij hψ a.up a.1 a.up_spec.2 0 0 (by simp) _).2 _)
end FibreTransportCut
namespace FibreTransportCut
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
def CutEta : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A)
  (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∀ ⦃G'' : SmallScheme₂⦄ ⦃g'' : G'' ⟶ γ.C.M⦄ ⦃p'' : G'' ⟶ Sp (ResidueField O)⦄ ⦃J'' : D Λ G''⦄
    ⦃P'' : D Λ (Sp (ResidueField O))⦄ (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)), IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' →
  ∀ ⦃JΨ : D Λ G''⦄ ⦃PΨ : D Λ (Sp (ResidueField O))⦄ (φΨ : DerivedArrowOver p'' 0 JΨ PΨ) (ψΨ : DerivedArrowOver g'' 0 JΨ (γ.C.Ψ Λ))
    (χΨ : DerivedArrowOver x.1 0 PΨ (γ.PP Λ)), IsBC φΨ (derivedPushArrow γ.c₂ (γ.C.Ψ Λ)) ψΨ χΨ →
  ∀ (i : G' ⟶ G'') (hi : i ≫ g'' = g' ≫ cι γ s), i ≫ p'' = p' →
  ∀ (θC : DerivedArrowOver g'' 0 JΨ (XcP γ s Λ)), FibreTransportAtPoint.TrAt Λ (s.pre γ.c₂) g'' ψΨ θC →
  ∀ (θS : DerivedArrowOver g' 0 ((derivedEtalePullback Λ i).obj JΨ) ((derivedEtalePullback Λ (cι γ s)).obj (XcP γ s Λ))),
    θS.comp (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (g' ≫ cι γ s) 0 = (DerivedArrowOver.cartesianArrow i JΨ).comp θC (g' ≫ cι γ s) 0 hi →
  ∀ (ρ' : DerivedArrowOver (𝟙 G') 0 ((derivedEtalePullback Λ i).obj JΨ) J'), ρ'.comp ψ g' 0 = θS.comp (rCut γ s' s Λ) g' 0 →
  ∀ (a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p')
    (η : DerivedArrowOver (𝟙 (Sp (ResidueField O))) 0 ((derivedEtalePullback Λ a.up).obj ((derivedEtalePullback Λ i).obj JΨ)) (done Λ _)),
    η.comp (DerivedArrowOver.u (a.up ≫ i ≫ g'')) (a.up ≫ i ≫ g'') 0 =
      ((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) (a.up ≫ i ≫ g'') 0).comp
        (γ.C.eta Λ) (a.up ≫ i ≫ g'') 0 →
    (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ρ' a.up 0 =
      η.comp ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a) a.up 0
end FibreTransportCut

open FibreTransportCut CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
theorem FibreTransportCut.cutEta (Λ : Type) [CommRing Λ] (l : ℕ) : FibreTransportCut.CutEta Λ l := by
  intro hP hM O K _ _ _ _ _ hl hL' hL A' A γ s' s hPB hB hA hQ hLim' hLim V _ JC eC hC κC hκ x hxL hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' JΨ PΨ φΨ ψΨ χΨ hbcΨ i hi hip θC hθC θS hθS
    ρ' hρ' a η hηd
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  obtain ⟨h1, -, -, -, h5⟩ := hM O K hl hL'
  have hKC : Bdd (γ.C.Ψ Λ) := ⟨0, (h1 γ.C).2.2.1⟩
  have hK' : Bdd (A'.Ψ Λ) := ⟨0, (h1 A').2.2.1⟩
  obtain ⟨-, -, -, Y₀, hsm, hY₀⟩ := hLim'
  have : Smooth (Y₀.ι ≫ A'.f) := hsm
  have hη' : ((DerivedArrowOver.cartesianArrow Y₀.ι (A'.Ψ Λ)).comp (A'.eta Λ) Y₀.ι 0).IsCartesianOfDegree :=
    h5 A' Y₀.ι (A'.eta Λ) (LiftedPointFrames.eta_spec (h1 A').2.2.2.1)
  obtain ⟨hax, haL, -⟩ := a.2
  have hup := a.up_spec
  have hy₀ : a.up ≫ i ≫ g'' = a.1 ≫ cι γ s := by
    rw [hi, ← Category.assoc]; exact congrArg (· ≫ cι γ s) hup.2
  have hyg : (a.up ≫ i ≫ g'') ≫ γ.c₁ = a.1 ≫ cι γ s ≫ γ.c₁ := by
    rw [hy₀]; exact Category.assoc _ _ _
  have hygL : (a.1 ≫ cι γ s ≫ γ.c₁) (closedPoint (ResidueField O)) ∈ s'.L := haL
  have hy₀L : (a.up ≫ i ≫ g'') (closedPoint (ResidueField O)) ∈ (s.pre γ.c₂).L := by
    have e2 : γ.c₂ ((a.up ≫ i ≫ g'') (closedPoint (ResidueField O))) = x.pt := CutPointsEquivalence.pt_x x (a.up ≫ i ≫ g'') γ.c₂ (by
      rw [hy₀]; exact (Category.assoc _ _ _).trans hax)
    show γ.c₂ ((a.up ≫ i ≫ g'') (closedPoint (ResidueField O))) ∈ s.L
    rw [e2]; exact hxL
  have rg₀ : Set.range (a.up ≫ i ≫ g'').base ⊆ (s.pre γ.c₂).L := by
    rw [CutPointsEquivalence.range_pt, Set.singleton_subset_iff]; exact hy₀L
  have rgg : Set.range (a.1 ≫ cι γ s ≫ γ.c₁).base ⊆ s'.L := by
    rw [CutPointsEquivalence.range_pt, Set.singleton_subset_iff]; exact hygL
  have T1 := trAt_pre hθC (a.up ≫ i) ((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp (DerivedArrowOver.cartesianArrow i JΨ) (a.up ≫ i) 0)
    (a.up ≫ i ≫ g'') (Category.assoc _ _ _)
  have T2 := FibreTransportAtPoint.trNat Λ hP hA (psi Λ γ.c₁ γ.d₁ γ.w₁) hKC hK' (a.up ≫ i ≫ g'') (a.1 ≫ cι γ s ≫ γ.c₁) hyg rg₀ rgg _ _ T1
  have T3 := trAt_pre (LiftedPointFrames.fr_spec hP s' hK' Y₀ hη' hY₀ ⟨ResidueField O, a.1 ≫ cι γ s ≫ γ.c₁⟩ hygL).1 (𝟙 _) η (a.1 ≫ cι γ s ≫ γ.c₁)
    (Category.id_comp _)
  have hpsi : (γ.C.φΨ Λ).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (γ.C.g ≫ γ.c₁) 0 =
      (DerivedArrowOver.u γ.d₁).comp (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) 0 γ.w₁ :=
    Classical.epsilon_spec (p := fun ψ => (γ.C.φΨ Λ).comp ψ (γ.C.g ≫ γ.c₁) 0 =
      (DerivedArrowOver.u γ.d₁).comp (A'.φΨ Λ) (γ.C.g ≫ γ.c₁) 0 γ.w₁)
      (((h1 γ.C).2.2.2.1.bij γ.c₁ (γ.C.g ≫ γ.c₁) rfl 0 0 (add_zero 0) (A'.Ψ Λ)).2 _)
  have P1 := NearbyCyclesUnit.psi_eta γ.c₁ γ.d₁ γ.w₁ (h1 γ.C).2.2.2.1 (h1 A').2.2.2.1 hpsi
  obtain ⟨w, hw⟩ : ∃ w : Sp (ResidueField O) ⟶ Y₀.toScheme, w ≫ Y₀.ι = a.1 ≫ cι γ s ≫ γ.c₁ :=
    ⟨_, IsOpenImmersion.lift_fac _ _ (by
      rw [Scheme.Opens.range_ι, CutPointsEquivalence.range_pt, Set.singleton_subset_iff]; exact hY₀ hygL)⟩
  have hfrm := (LiftedPointFrames.frm_spec Y₀ hη' (a.1 ≫ cι γ s ≫ γ.c₁) (hY₀ hygL)).1
  have hζψ : ((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp (DerivedArrowOver.cartesianArrow i JΨ) (a.up ≫ i) 0).comp ψΨ (a.up ≫ i ≫ g'') 0
      (Category.assoc _ _ _) = (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0)
      (a.up ≫ i ≫ g'') 0 :=
    assoc0 _ _ _ rfl rfl (Category.assoc _ _ _) rfl
  have E1 : (((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp (DerivedArrowOver.cartesianArrow i JΨ) (a.up ≫ i) 0).comp ψΨ (a.up ≫ i ≫ g'') 0
      (Category.assoc _ _ _)).comp (psi Λ γ.c₁ γ.d₁ γ.w₁) (a.1 ≫ cι γ s ≫ γ.c₁) 0 hyg =
      η.comp (A'.frm Λ (a.1 ≫ cι γ s ≫ γ.c₁)) (a.1 ≫ cι γ s ≫ γ.c₁) 0 (Category.id_comp _) := by
    apply comp_inj Y₀.ι (A'.eta Λ) hη' _ w hw
    rw [assoc0 η (A'.frm Λ (a.1 ≫ cι γ s ≫ γ.c₁)) (A'.eta Λ) (Category.id_comp _) (Category.comp_id _)
      (Category.comp_id _) (Category.id_comp _), hfrm,
      assoc0 _ (psi Λ γ.c₁ γ.d₁ γ.w₁) (A'.eta Λ) hyg (Category.comp_id _) (Category.comp_id _) hyg, P1,
      ← assoc0 _ (γ.C.eta Λ) (DerivedArrowOver.u γ.c₁) (Category.comp_id _) (Category.id_comp _) hyg hyg, hζψ, ← hηd,
      assoc0 η (DerivedArrowOver.u (a.up ≫ i ≫ g'')) (DerivedArrowOver.u γ.c₁) (Category.id_comp _) hyg hyg (Category.id_comp _),
      CompositePresentationTrace.u_comp]
  have KEY := (FibreTransportAtPoint.trEx Λ hP s' (a.1 ≫ cι γ s ≫ γ.c₁) rgg hK' _).unique (E1 ▸ T2) T3
  have hg4 : a.up ≫ g' ≫ cι γ s ≫ γ.c₁ = a.1 ≫ cι γ s ≫ γ.c₁ := by
    rw [← Category.assoc]; exact congrArg (· ≫ cι γ s ≫ γ.c₁) hup.2
  have hg5 : a.up ≫ g' ≫ cι γ s = a.up ≫ i ≫ g'' := by rw [hi]
  have R : ((η.comp ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a) a.up 0 (Category.id_comp _)).comp ψ a.1 0
      hup.2).comp (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (a.1 ≫ cι γ s ≫ γ.c₁) 0 rfl =
      η.comp (s'.fr Λ (a.1 ≫ cι γ s ≫ γ.c₁)) (a.1 ≫ cι γ s ≫ γ.c₁) 0 (Category.id_comp _) := by
    have B1 := frB_spec' (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) hbc.c₁ a
    have C1 := frC_spec' (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) a.1
    exact (congrArg (fun q => DerivedArrowOver.comp q (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (a.1 ≫ cι γ s ≫ γ.c₁) 0 rfl)
      ((assoc0 η _ ψ (Category.id_comp _) hup.2 hup.2 (Category.id_comp _)).trans
        (congrArg (fun q => DerivedArrowOver.comp η q a.1 0 (Category.id_comp _)) B1))).trans
      ((assoc0 η _ (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (Category.id_comp _) rfl rfl (Category.id_comp _)).trans
        (congrArg (fun q => DerivedArrowOver.comp η q (a.1 ≫ cι γ s ≫ γ.c₁) 0 (Category.id_comp _)) C1))
  have L : (((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ρ' a.up 0 (Category.comp_id _)).comp ψ a.1 0
      hup.2).comp (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (a.1 ≫ cι γ s ≫ γ.c₁) 0 rfl =
      (((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp (DerivedArrowOver.cartesianArrow i JΨ) (a.up ≫ i) 0).comp θC (a.up ≫ i ≫ g'') 0
        (Category.assoc _ _ _)).comp (TruncationPiece.lo (s.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)) (a.1 ≫ cι γ s ≫ γ.c₁) 0 hyg := by
    have S1 := (assoc0 (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) ρ' ψ (Category.comp_id _) (Category.id_comp _) hup.2 hup.2).trans
      (congrArg (fun q => DerivedArrowOver.comp (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) q a.1 0 hup.2) hρ')
    have S2 := (assoc0 (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) (θS.comp (rCut γ s' s Λ) g' 0)
        (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) hup.2 rfl rfl hg4).trans
      (congrArg (fun q => DerivedArrowOver.comp (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) q (a.1 ≫ cι γ s ≫ γ.c₁) 0 hg4)
        ((assoc0 θS (rCut γ s' s Λ) (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (Category.comp_id _) rfl rfl rfl).trans
          (congrArg (fun q => DerivedArrowOver.comp θS q (g' ≫ cι γ s ≫ γ.c₁) 0 rfl) (rCut_spec γ s' s Λ))))
    have S3 := congrArg (fun q => DerivedArrowOver.comp (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) q (a.1 ≫ cι γ s ≫ γ.c₁) 0 hg4)
      ((assoc0 θS (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (piecePullbackArrow γ s' s Λ) rfl rfl (Category.assoc _ _ _) rfl).symm.trans
        (congrArg (fun q => DerivedArrowOver.comp q (piecePullbackArrow γ s' s Λ) (g' ≫ cι γ s ≫ γ.c₁) 0 (Category.assoc _ _ _)) hθS))
    have S4 := (assoc0 (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) ((DerivedArrowOver.cartesianArrow i JΨ).comp θC (g' ≫ cι γ s) 0 hi) (piecePullbackArrow γ s' s Λ)
      hg5 (Category.assoc _ _ _) hyg hg4).symm
    have S5 := (assoc0 (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)) (DerivedArrowOver.cartesianArrow i JΨ) θC rfl hi (Category.assoc _ _ _) hg5).symm
    exact (congrArg (fun q => DerivedArrowOver.comp q (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (a.1 ≫ cι γ s ≫ γ.c₁) 0 rfl) S1).trans
      (S2.trans (S3.trans (S4.trans (congrArg (fun q => DerivedArrowOver.comp q (piecePullbackArrow γ s' s Λ) (a.1 ≫ cι γ s ≫ γ.c₁) 0 hyg) S5))))
  have F := L.trans (KEY.trans R.symm)
  apply (hbc.c₁.bij a.up a.1 hup.2 0 0 (add_zero 0) _).1
  apply ((DerivedArrowOver.cart_isCartesianOfDegree (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))).bij a.1 (a.1 ≫ cι γ s ≫ γ.c₁) rfl 0 0 (add_zero 0) _).1
  exact F
end NearbyCycles
end
end

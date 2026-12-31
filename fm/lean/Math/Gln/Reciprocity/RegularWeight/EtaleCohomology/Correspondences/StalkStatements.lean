import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.IntegralSections
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def LocVan {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A)
    (Z : Set A.M) {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V') : Prop :=
  ∀ (k : ℕ) [Coef Λ l k] {ζ : O} (hζ : Prim (l ^ k) ζ) (n : ℕ) [SmoothOfRelativeDimension n (V.ι ≫ A.f)]
  [SmoothOfRelativeDimension n (V'.ι ≫ A.f)]
  ⦃Xs Vs Xs' Vs' Gs Γs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
  (sqs : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (js : Vs ⟶ Xs) (jse : Vs ⟶ V.toScheme)
  (specialOpenSquare : IsPullback jse js L.j is) [IsOpenImmersion js]
  (is' : Xs' ⟶ L.X') (fs' : Xs' ⟶ Sp (ResidueField O)) (sqs' : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O)))
  (js' : Vs' ⟶ Xs') (specialOpenToSecondOpen : Vs' ⟶ V'.toScheme) (secondSpecialOpenSquare : IsPullback specialOpenToSecondOpen js' L.j' is') [IsOpenImmersion js']
  (ig : Gs ⟶ L.G) (p₁s : Gs ⟶ Xs') (p₂s : Gs ⟶ Xs) (sq₁ : IsPullback ig p₁s L.p₁ is')
  (sq₂ : IsPullback ig p₂s L.p₂ is) (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (iΓ : Γs ⟶ (γ.Γo V' V).toScheme)
  (sqΓ : IsPullback iΓ jΓs L.jΓ ig) (q₁s : Γs ⟶ Vs') (q₂s : Γs ⟶ Vs) (hq₁ : jΓs ≫ p₁s = q₁s ≫ js')
  (hq₂ : jΓs ≫ p₂s = q₂s ≫ js) (firstProjection_comm : q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁) (secondProjection_comm : q₂s ≫ jse = iΓ ≫ L.q₂)
  (t' : Γ(Vs', ⊤)) (t : Γ(Vs, ⊤)), HasTransversalTangentAtZeros (js' ≫ fs') t' → HasTransversalTangentAtZeros (js ≫ fs) t →
  (∀ v : Vs', v ∈ SectionZeroSet t' ↔ (specialOpenToSecondOpen ≫ V'.ι) v ∈ Z) →
  (∀ z : Γs, q₁s z ∈ SectionZeroSet t' ↔ q₂s z ∈ SectionZeroSet t) →
  ∀ ⦃Js : D Λ Xs⦄ ⦃Js' : D Λ Xs'⦄ ⦃JGs : D Λ Gs⦄ (es : DerivedArrowOver js 0 (done Λ Vs) Js) (es' : DerivedArrowOver js' 0 (done Λ Vs') Js')
    (eGs : DerivedArrowOver jΓs 0 (done Λ Γs) JGs), es.IsExt0 → es'.IsExt0 → eGs.IsExt0 →
  ∀ (as : DerivedArrowOver is 0 Js L.JV) (as' : DerivedArrowOver is' 0 Js' L.JV') (ag : DerivedArrowOver ig 0 JGs L.JG),
    es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp L.eV (js ≫ is) 0 (by rw [specialOpenSquare.w]) →
    es'.comp as' (js' ≫ is') 0 = (DerivedArrowOver.u specialOpenToSecondOpen).comp L.eV' (js' ≫ is') 0 (by rw [secondSpecialOpenSquare.w]) →
    eGs.comp ag (jΓs ≫ ig) 0 = (DerivedArrowOver.u iΓ).comp L.eG (jΓs ≫ ig) 0 (by rw [sqΓ.w]) →
  ∀ ⦃Ps : D Λ Xs⦄ ⦃Ps' : D Λ Xs'⦄ (φs : DerivedArrowOver p₂s 0 JGs Ps) (φs' : DerivedArrowOver p₁s 0 JGs Ps') (χ : DerivedArrowOver is 0 Ps L.P)
    (χ' : DerivedArrowOver is' 0 Ps' L.P'), IsBC φs L.φ ag χ → IsBC φs' L.φ' ag χ' →
  ∀ (us : DerivedArrowOver (𝟙 Xs) 0 Js Ps) (us' : DerivedArrowOver (𝟙 Xs') 0 Js' Ps'), us.comp χ is 0 = as.comp L.u is 0 →
    us'.comp χ' is' 0 = as'.comp L.u' is' 0 →
  ∀ ⦃QΓ : D Λ Γs⦄ (ρΓ : DerivedArrowOver (𝟙 Γs) 0 QΓ (done Λ Γs)) (hρΓ : IsRes (SectionZeroSet (fn q₁s t')) ρΓ)
    (hζΓ : Prim (l ^ k) (cn (q₁s ≫ js' ≫ fs') (residue O ζ)))
    ⦃QG : D Λ Gs⦄ (eQ : DerivedArrowOver jΓs 0 QΓ QG), eQ.IsExt0 → ∀ (θG : DerivedArrowOver (𝟙 Gs) 2 JGs QG),
    (kummerGysinArrow (l ^ k) hζΓ (fn q₁s t') hρΓ).comp eQ jΓs 2 = eGs.comp θG jΓs 2 →
  ∀ ⦃PZ : D Λ Xs⦄ (φZ : DerivedArrowOver p₂s 0 QG PZ), φZ.IsPush → PZ.IsLE 0 → ∀ (θ : DerivedArrowOver (𝟙 Xs) 2 Ps PZ),
    φs.comp θ p₂s 2 = θG.comp φZ p₂s 2 → us.comp θ (𝟙 Xs) 2 = 0

def TrVan {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A)
    (Z : Set A.M) {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V') : Prop :=
  ∀ ⦃Xs' Vs' Gs Γs : SmallScheme₂⦄ (is' : Xs' ⟶ L.X') (fs' : Xs' ⟶ Sp (ResidueField O))
  (sqs' : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O)))
  (js' : Vs' ⟶ Xs') (specialOpenToSecondOpen : Vs' ⟶ V'.toScheme) (secondSpecialOpenSquare : IsPullback specialOpenToSecondOpen js' L.j' is') [IsOpenImmersion js']
  (ig : Gs ⟶ L.G) (p₁s : Gs ⟶ Xs') (sq₁ : IsPullback ig p₁s L.p₁ is')
  (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (iΓ : Γs ⟶ (γ.Γo V' V).toScheme)
  (sqΓ : IsPullback iΓ jΓs L.jΓ ig) (q₁s : Γs ⟶ Vs') (hq₁ : jΓs ≫ p₁s = q₁s ≫ js') (firstProjection_comm : q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁)
  (t' : Γ(Vs', ⊤)), (∀ v : Vs', v ∈ SectionZeroSet t' ↔ (specialOpenToSecondOpen ≫ V'.ι) v ∈ Z) →
  ∀ ⦃Js' : D Λ Xs'⦄ ⦃JGs : D Λ Gs⦄ (es' : DerivedArrowOver js' 0 (done Λ Vs') Js') (eGs : DerivedArrowOver jΓs 0 (done Λ Γs) JGs),
    es'.IsExt0 → eGs.IsExt0 → ∀ (as' : DerivedArrowOver is' 0 Js' L.JV') (ag : DerivedArrowOver ig 0 JGs L.JG),
    es'.comp as' (js' ≫ is') 0 = (DerivedArrowOver.u specialOpenToSecondOpen).comp L.eV' (js' ≫ is') 0 (by rw [secondSpecialOpenSquare.w]) →
    eGs.comp ag (jΓs ≫ ig) 0 = (DerivedArrowOver.u iΓ).comp L.eG (jΓs ≫ ig) 0 (by rw [sqΓ.w]) →
  ∀ ⦃Ps' : D Λ Xs'⦄ (φs' : DerivedArrowOver p₁s 0 JGs Ps') (χ' : DerivedArrowOver is' 0 Ps' L.P'), IsBC φs' L.φ' ag χ' →
  ∀ (us' : DerivedArrowOver (𝟙 Xs') 0 Js' Ps'), us'.comp χ' is' 0 = as'.comp L.u' is' 0 →
  ∃ (Q' : D Λ Xs') (ρ' : DerivedArrowOver (𝟙 Xs') 0 Q' Js'), IsRes (js' '' SectionZeroSet t') ρ' ∧ ρ'.comp us' (𝟙 Xs') 0 = 0

def TransposeVanishesOnDivisor : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y →
  IsAffineOpen V → IsAffineOpen V' → ∀ L : LocalCompactificationData (Λ := Λ) A γ V V', TrVan Λ A γ Z L

def LocalDataVanishing : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y →
  IsAffineOpen V → IsAffineOpen V' → ∀ L : LocalCompactificationData (Λ := Λ) A γ V V', LocVan Λ l A γ Z L

def StalkVanishingOfLocalData : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N)
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) → s.Y.ι (x (closedPoint _)) ∈ Z →
  (∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
    ∀ L : LocalCompactificationData (Λ := Λ) A γ V V', LocVan Λ l A γ Z L) →
    (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp a x 0 = 0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles

theorem specialFibreStalkCondition_of (Λ : Type) [CommRing Λ] (l : ℕ) (hS : StalkVanishingOfLocalData Λ l) (hU : LocalDataVanishing Λ l) : SpecialFibreStalkCondition Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι a ha x hx hxZ
  exact hS k O K hl hL A γ n s Z hY ι hι a ha x hx hxZ fun V V' hV hV' aV aV' L =>
    hU O K hl hL A γ n s Z hY V V' hV hV' aV aV' L

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace BaseChangeActionLemmas
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem isBC_act_act {X' S' S X : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} {K : D Λ X}
    {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' 0 K' L'} {φ : DerivedArrowOver p 0 K L} {ψ : DerivedArrowOver g' 0 K' K}
    {χ : DerivedArrowOver g 0 L' L} (hb : IsBC φ' φ ψ χ) (m : ℤ) (w : EtaleHypercohomology L m) : φ'.act (χ.act w m) m = ψ.act (φ.act w m) m := by
  rw [DerivedArrowOver.act_act (ef := g' ≫ p) (a := m) (b := m) (d := 0) φ' χ w hb.sq.w.symm (by omega) (by omega)
      (by omega), hb.w,
    ← DerivedArrowOver.act_act (ef := g' ≫ p) (a := m) (b := m) (d := 0) ψ φ w rfl (by omega) (by omega) (by omega)]

theorem compAct {X Y : SmallScheme₂} {e : X ⟶ Y} {J K : D Λ X} {L : D Λ Y} (α : DerivedArrowOver (𝟙 X) 0 J K) (φ : DerivedArrowOver e 0 K L)
    (m : ℤ) (w : EtaleHypercohomology L m) : α.act (φ.act w m) m = (α.comp φ e 0).act w m :=
  DerivedArrowOver.act_act (ef := e) (a := m) (b := m) (d := 0) α φ w (Category.id_comp _) (by omega) (by omega) (by omega)

theorem qs_of_isProper {X Y : SmallScheme₂} (f : X ⟶ Y) [IsProper f] [IsQuasiCompactSeparated Y] : IsQuasiCompactSeparated X := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  refine ⟨inferInstance, ⟨?_⟩⟩
  rw [show terminal.from X = f ≫ terminal.from Y from terminal.hom_ext _ _]
  infer_instance

theorem range_pullback_eq_preimage {P X Y S : SmallScheme₂} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} [IsOpenImmersion f]
    (sq : IsPullback a b f g) : Set.range b = g ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨a p, ?_⟩
    have := congrArg (fun h => h.base p) sq.w
    simpa using this
  · intro h
    have hy : y ∈ Set.range (pullback.snd f g) := by rw [IsOpenImmersion.range_pullbackSnd]; exact h
    obtain ⟨q, hq⟩ := hy
    refine ⟨sq.isoPullback.inv q, ?_⟩
    have := congrArg (fun h => h.base q) sq.isoPullback_inv_snd
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [this, hq]

end BaseChangeActionLemmas
open BaseChangeActionLemmas ProperBaseChangeSpecialization

theorem localDataVanishing_of (Λ : Type) [CommRing Λ] (l : ℕ) (hP : SmoothDivisorPurity Λ l) (hS : SymLc Λ l) (hT : TransposeVanishesOnDivisor Λ l) : LocalDataVanishing Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n0 s Z _ hY V V' hV hV' aV aV' L k _ ζ hζ n _ _ Xs Vs Xs' Vs' Gs Γs is fs sqs js jse specialOpenSquare _ is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare _ ig p₁s p₂s sq₁ sq₂
    jΓs _ iΓ sqΓ q₁s q₂s hq₁ hq₂ firstProjection_comm secondProjection_comm t' t hDt' hDt hZt' hZΓ Js Js' JGs es es' eGs hes hes' special_isExtensionByZero
    as as' ag has has' hag Ps Ps' φs φs' χ χ' hb hb' us us' hus hus' QΓ ρΓ hρΓ hζΓ QG eQ heQ θG hθG
    PZ φZ hφZ hPZ θ hθ
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  have hlO : IsUnit ((l ^ k : ℕ) : O) := by rw [Nat.cast_pow]; exact hl.pow k
  have hlk : IsUnit ((l ^ k : ℕ) : ResidueField O) := by simpa using hlO.map (residue O)
  have hfs : IsProj fs := L.pf.bc _ sqs
  have hfs' : IsProj fs' := L.pf'.bc _ sqs'
  have : IsProper fs := hfs.isProper
  have : IsProper fs' := hfs'.isProper
  have : IsProper L.f := L.pf.isProper
  have : IsProper L.f' := L.pf'.isProper
  have hPf : UniversalPushforwardBaseChange Λ L.f := properBaseChange_of_isProj (n := l ^ k) hlO L.pf
  have hPfs : UniversalPushforwardBaseChange Λ fs := properBaseChange_of_isProj (n := l ^ k) hlk hfs
  have hPfs' : UniversalPushforwardBaseChange Λ fs' := properBaseChange_of_isProj (n := l ^ k) hlk hfs'
  have h0 : SmoothOfRelativeDimension n (L.j ≫ L.f) := by rw [L.hj]; infer_instance
  have h0' : SmoothOfRelativeDimension n (L.j' ≫ L.f') := by rw [L.hj']; infer_instance
  have : SmoothOfRelativeDimension n (js ≫ fs) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (specialOpenSquare.paste_vert sqs) h0
  have : SmoothOfRelativeDimension n (js' ≫ fs') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback (secondSpecialOpenSquare.paste_vert sqs') h0'
  have hps : p₁s ≫ fs' = p₂s ≫ fs := by
    have : Mono (specMapOfRingHom₂ (residue O)) := by
      have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) := IsClosedImmersion.spec_of_surjective _ (residue_surjective)
      infer_instance
    rw [← cancel_mono (specMapOfRingHom₂ (residue O)), Category.assoc, Category.assoc, ← sqs'.w, ← sqs.w,
      ← Category.assoc, ← Category.assoc, ← sq₁.w, ← sq₂.w, Category.assoc, Category.assoc, L.hp]
  have hP₁ : UniversalPushforwardBaseChange Λ p₁s := L.pb₁.bc sq₁
  have hrng : Set.range jΓs = p₁s ⁻¹' Set.range js' ∩ p₂s ⁻¹' Set.range js := by
    rw [range_pullback_eq_preimage sqΓ, L.rng, range_pullback_eq_preimage specialOpenSquare, range_pullback_eq_preimage secondSpecialOpenSquare]
    ext z
    have e₁ := congrArg (fun h => h.base z) sq₁.w
    have e₂ := congrArg (fun h => h.base z) sq₂.w
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e₁ e₂
    simp only [Set.mem_preimage, Set.mem_inter_iff, e₁, e₂]
  have : IsQuasiCompactSeparated (Sp O) := qs_spec_commRing _
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := qs_spec_commRing _
  have : IsQuasiCompactSeparated L.X := qs_of_isProper L.f
  have : IsQuasiCompactSeparated L.X' := qs_of_isProper L.f'
  have : IsQuasiCompactSeparated Xs := qs_of_isProper fs
  have : IsQuasiCompactSeparated Xs' := qs_of_isProper fs'
  have hBG0 : Bdd L.JG := bounded_of_isExtensionByZero L.hG
  have hφs : φs.IsPush := L.pb₂.baseChangeAlong_of_properBaseChange is φs L.φ ag χ hb hBG0 L.hφ
  have hφs' : φs'.IsPush := L.pb₁.baseChangeAlong_of_properBaseChange is' φs' L.φ' ag χ' hb' hBG0 L.hφ'
  have hP₂ : UniversalPushforwardBaseChange Λ p₂s := L.pb₂.bc sq₂
  obtain ⟨ts, hPs, hNs⟩ := exists_perfOn_norm_of_smooth (hζ.map (residue O)) (d := n) hPfs hes
  obtain ⟨ts', hPs', hNs'⟩ := exists_perfOn_norm_of_smooth (hζ.map (residue O)) (d := n) hPfs' hes'
  obtain ⟨Q', ρ', hρ', hρu⟩ := hT O K hl hLP A γ n0 s Z hY V V' hV hV' aV aV' L is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare ig p₁s
    sq₁ jΓs iΓ sqΓ q₁s hq₁ firstProjection_comm t' hZt' es' eGs hes' special_isExtensionByZero as' ag has' hag φs' χ' hb' us' hus'
  refine shLoc Λ l hP k (ResidueField O) (hζ.map (residue O)) n fs fs' hPfs hPfs' js js' p₁s p₂s hps hP₁ hP₂
    jΓs q₁s q₂s hq₁ hq₂ hrng t' t hDt' hDt hZΓ es es' eGs hes hes' special_isExtensionByZero φs φs' hφs hφs' us us' ts ts' hNs hNs'
    hPs hPs' ?_ ρ' hρ' hρu ρΓ hρΓ hζΓ eQ heQ θG hθG φZ hφZ hPZ θ hθ
  intro w₂ w₁ hw
  have hproperBaseChange : UniversalPushforwardBaseChange Λ L.f' := properBaseChange_of_isProj (n := l ^ k) hlO L.pf'
  have hA : AcycMap Λ is := properBaseChange_closedPoint hPf sqs
  have hA' : AcycMap Λ is' := properBaseChange_closedPoint hproperBaseChange sqs'
  have hAg : AcycMap Λ ig := properBaseChange_closedPoint (L.pb₂.comp hPf) (sq₂.paste_vert sqs)
  have hBG : Bdd L.JG := bounded_of_isExtensionByZero L.hG
  have bχ := hA.acyc hb.c₂ (L.hφ.bdd hBG) (2 * (n : ℤ)) (2 * (n : ℤ)) (zero_add _)
  have bχ' := hA'.acyc hb'.c₂ (L.hφ'.bdd hBG) (2 * (n : ℤ)) (2 * (n : ℤ)) (zero_add _)
  have bg := hAg.acyc hb.c₁ hBG (2 * (n : ℤ)) (2 * (n : ℤ)) (zero_add _)
  obtain ⟨v₂, rfl⟩ := bχ.2 w₂
  obtain ⟨v₁, rfl⟩ := bχ'.2 w₁
  have e2 : ag.act (L.φ.act v₂ (2 * (n : ℤ))) (2 * (n : ℤ)) = ag.act (L.φ'.act v₁ (2 * (n : ℤ))) (2 * (n : ℤ)) := by
    rw [← isBC_act_act hb, ← isBC_act_act hb']
    exact hw
  have key := hS k O K hl hLP A γ n V V' hY.pb aV aV' L hζ is fs sqs js jse specialOpenSquare is' fs' sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare es es'
    hes hes' as as' has has' ts ts' hNs hNs' v₂ v₁ (bg.1 e2)
  have c₂ : us.act (χ.act v₂ (2 * (n : ℤ))) (2 * (n : ℤ)) = as.act (L.u.act v₂ (2 * (n : ℤ))) (2 * (n : ℤ)) := by
    rw [compAct us χ, hus, DerivedArrowOver.act_act (ef := is) (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) as L.u v₂
      (Category.comp_id _) (by omega) (by omega) (by omega)]
  have c₁ : us'.act (χ'.act v₁ (2 * (n : ℤ))) (2 * (n : ℤ)) = as'.act (L.u'.act v₁ (2 * (n : ℤ))) (2 * (n : ℤ)) := by
    rw [compAct us' χ', hus', DerivedArrowOver.act_act (ef := is') (a := 2 * (n : ℤ)) (b := 2 * (n : ℤ)) (d := 0) as' L.u' v₁
      (Category.comp_id _) (by omega) (by omega) (by omega)]
  rw [c₂, c₁]
  exact key

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def HasTransversalEquationOn (A : IntegralModel₂ O K) (Z : Set A.M) (V : A.M.Opens) : Prop :=
  ∃ h : Γ(A.M, V), (∀ x' : A.SpecialFibrePoints₂, x'.pt ∈ V → (x'.pt ∈ Z ↔ x'.pt ∉ A.M.basicOpen h)) ∧
    ∀ x' : A.SpecialFibrePoints₂, x'.pt ∈ V → x'.pt ∈ Z → ∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ V),
      ξ ≫ A.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x'.1 ∧ ξ.appLE V ⊤ hξ h ≠ 0

def PartVan {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (Y : A.M.Opens) (N : D Λ A.M)
    (a : DerivedArrowOver (𝟙 Y.toScheme) 0 ((derivedEtalePullback Λ Y.ι).obj N) ((derivedEtalePullback Λ Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))))
    {T : SmallScheme₂} (x : T ⟶ Y.toScheme) (U : γ.C.M.Opens) : Prop :=
  ∀ ⦃JF : D Λ γ.C.M⦄ (e : DerivedArrowOver U.ι 0 ((derivedEtalePullback Λ U.ι).obj ((derivedEtalePullback Λ γ.c₁).obj N)) JF), e.IsExt0 →
  ∀ κ : DerivedArrowOver (𝟙 γ.C.M) 0 ((derivedEtalePullback Λ γ.c₁).obj N) JF, (DerivedArrowOver.cartesianArrow U.ι ((derivedEtalePullback Λ γ.c₁).obj N)).comp κ U.ι 0 = e →
    (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ Y.ι).obj N)).comp (a.comp (pullbackArrow₃ Y.ι (chosenDerivedPushMap γ.c₂ κ)) (𝟙 _) 0) x 0 = 0

end

def DivNbhd : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (n : ℕ) (Y : A.M.Opens) (Z : Set A.M)
  [SmoothOfRelativeDimension n (Y.ι ≫ A.f)], DivLoc A Y Z → IsClosed Z → Z ⊆ A.sp → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → x.pt ∈ Z →
  ∃ W : A.M.Opens, x.pt ∈ W ∧ W ≤ Y ∧ ∀ V : A.M.Opens, V ≤ W → HasTransversalEquationOn A Z V

def FibSpl : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N)
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) → s.Y.ι (x (closedPoint _)) ∈ Z →
  (∀ z : Sp (ResidueField O) ⟶ γ.C.M, z ≫ γ.c₂ = x ≫ s.Y.ι → γ.c₁ (z (closedPoint _)) ∈ Z →
    γ.c₁ (z (closedPoint _)) ∈ s.Y → ∃ U : γ.C.M.Opens, z (closedPoint _) ∈ U ∧ PartVan Λ γ s.Y N a x U) →
    (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp a x 0 = 0

def PartId : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N),
  IsUnivY Λ s.Y Z ι → ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N)
    ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) → s.Y.ι (x (closedPoint _)) ∈ Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' → s.Y.ι (x (closedPoint _)) ∈ V →
  HasTransversalEquationOn A Z V → HasTransversalEquationOn A Z V' → ∀ L : LocalCompactificationData (Λ := Λ) A γ V V', LocVan Λ l A γ Z L →
    PartVan Λ γ s.Y N a x (γ.Γo V' V)

namespace StalkVanishingAssembly

theorem stalkVanishingOfLocalData_of_hypotheses (hD : DivNbhd l) (hE : LcEx Λ l) (hF : FibSpl Λ l) (hP : PartId Λ l) : StalkVanishingOfLocalData Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι a ha x hx hxZ hLV
  apply hF O K hl hL A γ n s Z hY ι hι a ha x hx hxZ
  intro z hz hzZ hzY
  let xq : A.SpecialFibrePoints₂ := ⟨x ≫ s.Y.ι, by rw [Category.assoc]; exact hx⟩
  have hzf : (z ≫ γ.c₁) ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, γ.o₁, ← γ.o₂, ← Category.assoc, hz, Category.assoc]; exact hx
  let zq : A.SpecialFibrePoints₂ := ⟨z ≫ γ.c₁, hzf⟩
  have hxq : xq.pt = s.Y.ι (x (closedPoint _)) := rfl
  have hzq : zq.pt = γ.c₁ (z (closedPoint _)) := rfl
  have hxY : xq.pt ∈ s.Y := by
    have h0 : s.Y.ι (x (closedPoint _)) ∈ Set.range s.Y.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h0
    rw [hxq]; exact h0
  obtain ⟨W, hxW, hWY, hWe⟩ := hD O K hl hL A n s.Y Z hY.dv hY.cl hY.zs xq hxY (by rw [hxq]; exact hxZ)
  obtain ⟨W', hzW, hW'Y, hW'e⟩ := hD O K hl hL A n s.Y Z hY.dv hY.cl hY.zs zq (by rw [hzq]; exact hzY)
    (by rw [hzq]; exact hzZ)
  obtain ⟨V, V', hxV, hzV, hVW, hV'W, aV, aV', ⟨L⟩⟩ := hE O K hl hL A γ n s hY.pb hY.ys hY.fs hY.adm hY.qf hY.qf'
    xq zq W W' hxW hzW hWY hW'Y
  have hc₂ : γ.c₂ (z (closedPoint _)) = xq.pt := by
    show (z ≫ γ.c₂) (closedPoint _) = _
    rw [hz]; rfl
  refine ⟨γ.Γo V' V, ⟨?_, ?_⟩, ?_⟩
  · show γ.c₂ (z (closedPoint _)) ∈ V
    rw [hc₂]; exact hxV
  · show γ.c₁ (z (closedPoint _)) ∈ V'
    rw [← hzq]; exact hzV
  · exact hP k O K hl hL A γ n s Z hY ι hι a ha x hx hxZ V V' (hVW.trans hWY) (hV'W.trans hW'Y) aV aV' hxV
      (hWe V hVW) (hW'e V' hV'W) L (hLV V V' (hVW.trans hWY) (hV'W.trans hW'Y) aV aV' L)

end StalkVanishingAssembly

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

structure SpecialFibreData (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (Z : Set A.M) {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V') (k : ℕ)
    [Coef Λ l k] where
  ζ : O
  hζ : Prim (l ^ k) ζ
  n : ℕ
  sm : SmoothOfRelativeDimension n (V.ι ≫ A.f)
  sm' : SmoothOfRelativeDimension n (V'.ι ≫ A.f)
  Xs : SmallScheme₂
  Vs : SmallScheme₂
  Xs' : SmallScheme₂
  Vs' : SmallScheme₂
  Gs : SmallScheme₂
  Γs : SmallScheme₂
  is : Xs ⟶ L.X
  fs : Xs ⟶ Sp (ResidueField O)
  sqs : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))
  js : Vs ⟶ Xs
  jse : Vs ⟶ V.toScheme
  specialOpenSquare : IsPullback jse js L.j is
  specialOpen_isOpenImmersion : IsOpenImmersion js
  is' : Xs' ⟶ L.X'
  fs' : Xs' ⟶ Sp (ResidueField O)
  sqs' : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O))
  js' : Vs' ⟶ Xs'
  specialOpenToSecondOpen : Vs' ⟶ V'.toScheme
  secondSpecialOpenSquare : IsPullback specialOpenToSecondOpen js' L.j' is'
  isOpenImmersionTarget : IsOpenImmersion js'
  ig : Gs ⟶ L.G
  p₁s : Gs ⟶ Xs'
  p₂s : Gs ⟶ Xs
  sq₁ : IsPullback ig p₁s L.p₁ is'
  sq₂ : IsPullback ig p₂s L.p₂ is
  jΓs : Γs ⟶ Gs
  ojΓ : IsOpenImmersion jΓs
  iΓ : Γs ⟶ (γ.Γo V' V).toScheme
  sqΓ : IsPullback iΓ jΓs L.jΓ ig
  q₁s : Γs ⟶ Vs'
  q₂s : Γs ⟶ Vs
  hq₁ : jΓs ≫ p₁s = q₁s ≫ js'
  hq₂ : jΓs ≫ p₂s = q₂s ≫ js
  firstProjection_comm : q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁
  secondProjection_comm : q₂s ≫ jse = iΓ ≫ L.q₂
  t' : Γ(Vs', ⊤)
  t : Γ(Vs, ⊤)
  dt' : HasTransversalTangentAtZeros (js' ≫ fs') t'
  dt : HasTransversalTangentAtZeros (js ≫ fs) t
  zt' : ∀ v : Vs', v ∈ SectionZeroSet t' ↔ (specialOpenToSecondOpen ≫ V'.ι) v ∈ Z
  zt : ∀ v : Vs, v ∈ SectionZeroSet t ↔ (jse ≫ V.ι) v ∈ Z
  zΓ : ∀ z : Γs, q₁s z ∈ SectionZeroSet t' ↔ q₂s z ∈ SectionZeroSet t
  Js : D Λ Xs
  Js' : D Λ Xs'
  JGs : D Λ Gs
  es : DerivedArrowOver js 0 (done Λ Vs) Js
  es' : DerivedArrowOver js' 0 (done Λ Vs') Js'
  eGs : DerivedArrowOver jΓs 0 (done Λ Γs) JGs
  hes : es.IsExt0
  hes' : es'.IsExt0
  special_isExtensionByZero : eGs.IsExt0
  as : DerivedArrowOver is 0 Js L.JV
  as' : DerivedArrowOver is' 0 Js' L.JV'
  ag : DerivedArrowOver ig 0 JGs L.JG
  has : es.comp as (js ≫ is) 0 = (DerivedArrowOver.u jse).comp L.eV (js ≫ is) 0 (by rw [specialOpenSquare.w])
  has' : es'.comp as' (js' ≫ is') 0 = (DerivedArrowOver.u specialOpenToSecondOpen).comp L.eV' (js' ≫ is') 0 (by rw [secondSpecialOpenSquare.w])
  hag : eGs.comp ag (jΓs ≫ ig) 0 = (DerivedArrowOver.u iΓ).comp L.eG (jΓs ≫ ig) 0 (by rw [sqΓ.w])
  Ps : D Λ Xs
  Ps' : D Λ Xs'
  φs : DerivedArrowOver p₂s 0 JGs Ps
  φs' : DerivedArrowOver p₁s 0 JGs Ps'
  χ : DerivedArrowOver is 0 Ps L.P
  χ' : DerivedArrowOver is' 0 Ps' L.P'
  bc : IsBC φs L.φ ag χ
  bc' : IsBC φs' L.φ' ag χ'
  us : DerivedArrowOver (𝟙 Xs) 0 Js Ps
  us' : DerivedArrowOver (𝟙 Xs') 0 Js' Ps'
  hus : us.comp χ is 0 = as.comp L.u is 0
  hus' : us'.comp χ' is' 0 = as'.comp L.u' is' 0
  QΓ : D Λ Γs
  ρΓ : DerivedArrowOver (𝟙 Γs) 0 QΓ (done Λ Γs)
  hρΓ : IsRes (SectionZeroSet (fn q₁s t')) ρΓ
  hζΓ : Prim (l ^ k) (cn (q₁s ≫ js' ≫ fs') (residue O ζ))
  QG : D Λ Gs
  eQ : DerivedArrowOver jΓs 0 QΓ QG
  heQ : eQ.IsExt0
  θG : DerivedArrowOver (𝟙 Gs) 2 JGs QG
  hθG : (kummerGysinArrow (l ^ k) hζΓ (fn q₁s t') hρΓ).comp eQ jΓs 2 = eGs.comp θG jΓs 2
  PZ : D Λ Xs
  φZ : DerivedArrowOver p₂s 0 QG PZ
  hφZ : φZ.IsPush
  hPZ : PZ.IsLE 0
  θ : DerivedArrowOver (𝟙 Xs) 2 Ps PZ
  hθ : φs.comp θ p₂s 2 = θG.comp φZ p₂s 2

end

def LocDat : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' → HasTransversalEquationOn A Z V → HasTransversalEquationOn A Z V' →
  ∀ L : LocalCompactificationData (Λ := Λ) A γ V V', Nonempty (SpecialFibreData Λ l A γ Z L k)

def PartIdent : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (a : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj N) ((derivedEtalePullback Λ s.Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N)))),
  (pullbackArrow₃ s.Y.ι ι).comp a (𝟙 _) 0 = pullbackArrow₃ s.Y.ι ((γ.opA Λ s).comp (chosenDerivedPushMap γ.c₂ (pullbackArrow₃ γ.c₁ ι)) (𝟙 A.M) 0) →
  ∀ x : Sp (ResidueField O) ⟶ s.Y.toScheme, x ≫ s.Y.ι ≫ A.f = specMapOfRingHom₂ (residue O) → s.Y.ι (x (closedPoint _)) ∈ Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' → s.Y.ι (x (closedPoint _)) ∈ V →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k), S.us.comp S.θ (𝟙 _) 2 = 0 →
    PartVan Λ γ s.Y N a x (γ.Γo V' V)

namespace PartIdentification

theorem partId_of (hD : LocDat Λ l) (hI : PartIdent Λ l) : PartId Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hι a ha x hx hxZ V V' hV hV' aV aV' hxV eV eV' L hLV
  obtain ⟨S⟩ := hD k O K hl hL A γ n s Z hY V V' hV hV' aV aV' eV eV' L
  have := S.sm
  have := S.sm'
  have := S.specialOpen_isOpenImmersion
  have := S.isOpenImmersionTarget
  have := S.ojΓ
  exact hI k O K hl hL A γ n s Z hY ι hι a ha x hx hxZ V V' hV hV' aV aV' hxV L S
    (hLV k S.hζ S.n S.is S.fs S.sqs S.js S.jse S.specialOpenSquare S.is' S.fs' S.sqs' S.js' S.specialOpenToSecondOpen S.secondSpecialOpenSquare S.ig S.p₁s S.p₂s
      S.sq₁ S.sq₂ S.jΓs S.iΓ S.sqΓ S.q₁s S.q₂s S.hq₁ S.hq₂ S.firstProjection_comm S.secondProjection_comm S.t' S.t S.dt' S.dt S.zt' S.zΓ
      S.es S.es' S.eGs S.hes S.hes' S.special_isExtensionByZero S.as S.as' S.ag S.has S.has' S.hag S.φs S.φs' S.χ S.χ' S.bc S.bc'
      S.us S.us' S.hus S.hus' S.ρΓ S.hρΓ S.hζΓ S.eQ S.heQ S.θG S.hθG S.φZ S.hφZ S.hPZ S.θ S.hθ)

end PartIdentification

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def LocEqn : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → HasTransversalEquationOn A Z V → HasTransversalEquationOn A Z V' → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V')
  ⦃Xs Vs Xs' Vs' Γs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
  (_ : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (js : Vs ⟶ Xs) (jse : Vs ⟶ V.toScheme)
  (_ : IsPullback jse js L.j is) (is' : Xs' ⟶ L.X') (fs' : Xs' ⟶ Sp (ResidueField O))
  (_ : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O))) (js' : Vs' ⟶ Xs') (specialOpenToSecondOpen : Vs' ⟶ V'.toScheme)
  (_ : IsPullback specialOpenToSecondOpen js' L.j' is') (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (q₁s : Γs ⟶ Vs') (q₂s : Γs ⟶ Vs),
  q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁ → q₂s ≫ jse = iΓ ≫ L.q₂ →
  (∃ ζ : O, Prim (l ^ k) ζ) ∧ ∃ (t' : Γ(Vs', ⊤)) (t : Γ(Vs, ⊤)), HasTransversalTangentAtZeros (js' ≫ fs') t' ∧ HasTransversalTangentAtZeros (js ≫ fs) t ∧
    (∀ v : Vs', v ∈ SectionZeroSet t' ↔ (specialOpenToSecondOpen ≫ V'.ι) v ∈ Z) ∧ (∀ v : Vs, v ∈ SectionZeroSet t ↔ (jse ≫ V.ι) v ∈ Z) ∧
    ∀ z : Γs, q₁s z ∈ SectionZeroSet t' ↔ q₂s z ∈ SectionZeroSet t

def LocFin : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' → ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V')
  ⦃Xs Gs Γs : SmallScheme₂⦄ (is : Xs ⟶ L.X) (fs : Xs ⟶ Sp (ResidueField O))
  (_ : IsPullback is fs L.f (specMapOfRingHom₂ (residue O))) (ig : Gs ⟶ L.G) (p₂s : Gs ⟶ Xs) (_ : IsPullback ig p₂s L.p₂ is)
  (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] (iΓ : Γs ⟶ (γ.Γo V' V).toScheme) (_ : IsPullback iΓ jΓs L.jΓ ig)
  ⦃QΓ : D Λ Γs⦄, QΓ.IsLE 0 → VanOn QΓ (iΓ.base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z)))ᶜ →
  ∀ ⦃QG : D Λ Gs⦄ (eQ : DerivedArrowOver jΓs 0 QΓ QG), eQ.IsExt0 → QG.IsGE 0 → ∀ ⦃PZ : D Λ Xs⦄ (φZ : DerivedArrowOver p₂s 0 QG PZ), φZ.IsPush → PZ.IsLE 0

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Polynomial
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
namespace PrimitiveRootOfUnityExistence

theorem exists_prim (O : Type) [CommRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
    (hl : IsUnit (l : O)) (k : ℕ) : ∃ ζ : O, Prim (l ^ k) ζ := by
  have hl' : ((l : ℕ) : ResidueField O) ≠ 0 := by
    rw [← map_natCast (residue O)]
    exact (hl.map (residue O)).ne_zero
  obtain ⟨ζ₀, hζ₀⟩ := exists_prim_pow_of_isAlgClosed (l := l) (k := k) hl'
  obtain ⟨a₀, ha₀⟩ := residue_surjective ζ₀
  have hn : IsUnit ((l ^ k : ℕ) : O) := by rw [Nat.cast_pow]; exact hl.pow k
  have hpos : 0 < l ^ k := by
    rcases Nat.eq_zero_or_pos (l ^ k) with h | h
    · exfalso; rw [h, Nat.cast_zero] at hn; exact not_isUnit_zero hn
    · exact h
  have hmon : (X ^ (l ^ k) - 1 : O[X]).Monic := monic_X_pow_sub_C 1 hpos.ne'
  have h1 : (X ^ (l ^ k) - 1 : O[X]).eval a₀ ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff]
    simp only [eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, ha₀, hζ₀.1, sub_self]
  have ha0u : IsUnit a₀ := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, ha₀]
    intro h0
    have := hζ₀.1
    rw [h0, zero_pow hpos.ne'] at this
    exact zero_ne_one this
  have h2 : IsUnit ((X ^ (l ^ k) - 1 : O[X]).derivative.eval a₀) := by
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
    exact hn.mul (ha0u.pow _)
  obtain ⟨a, ha, hd⟩ := HenselianLocalRing.is_henselian _ hmon a₀ h1 h2
  have hra : residue O a = ζ₀ := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hd
  refine ⟨a, ?_, fun i hi hi' => ?_⟩
  · have := ha.eq_zero
    simp only [eval_sub, eval_pow, eval_X, eval_one] at this
    exact sub_eq_zero.1 this
  · rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sub, map_pow, map_one, hra]
    exact (hζ₀.2 i hi hi').ne_zero

end PrimitiveRootOfUnityExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def SpecialFibreEquation : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (Z : Set A.M) (V : A.M.Opens), IsClosed Z →
  Z ⊆ A.sp → HasTransversalEquationOn A Z V → ∀ ⦃Vs : SmallScheme₂⦄ (jse : Vs ⟶ V.toScheme) (g : Vs ⟶ Sp (ResidueField O)),
  IsPullback jse g (V.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) →
  ∃ t : Γ(Vs, ⊤), HasTransversalTangentAtZeros g t ∧ ∀ v : Vs, v ∈ SectionZeroSet t ↔ (jse ≫ V.ι) v ∈ Z

def RelAll : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z → ∀ w : γ.C.M, γ.c₁ w ∈ s.Y → γ.c₂ w ∈ s.Y →
    (γ.c₁ w ∈ Z ↔ γ.c₂ w ∈ Z)

namespace LocalEquationExistence

theorem mem_of_ι {X : SmallScheme₂} {U W : X.Opens} (h : U ≤ W) (u : U.toScheme) : U.ι u ∈ W := by
  have h0 : U.ι u ∈ Set.range U.ι := ⟨_, rfl⟩
  rw [Scheme.Opens.range_ι] at h0
  exact h h0

theorem locEqn_of (hS : SpecialFibreEquation l) (hR : RelAll Λ l) : LocEqn Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY V V' hV hV' eV eV' L Xs Vs Xs' Vs' Γs is fs sqs js jse specialOpenSquare is' fs'
    sqs' js' specialOpenToSecondOpen secondSpecialOpenSquare iΓ q₁s q₂s firstProjection_comm secondProjection_comm
  have pv : IsPullback jse (js ≫ fs) (V.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) := by
    have := specialOpenSquare.paste_vert sqs
    rwa [L.hj] at this
  have pv' : IsPullback specialOpenToSecondOpen (js' ≫ fs') (V'.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) := by
    have := secondSpecialOpenSquare.paste_vert sqs'
    rwa [L.hj'] at this
  obtain ⟨t, dt, zt⟩ := hS O K hl hL A Z V hY.cl hY.zs eV jse (js ≫ fs) pv
  obtain ⟨t', dt', zt'⟩ := hS O K hl hL A Z V' hY.cl hY.zs eV' specialOpenToSecondOpen (js' ≫ fs') pv'
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  refine ⟨PrimitiveRootOfUnityExistence.exists_prim l O hl k, t', t, dt', dt, zt', zt, fun z => ?_⟩
  rw [zt', zt]
  have e1 : q₁s ≫ specialOpenToSecondOpen ≫ V'.ι = iΓ ≫ (γ.Γo V' V).ι ≫ γ.c₁ := by
    rw [← Category.assoc, firstProjection_comm, Category.assoc, L.hq₁]
  have e2 : q₂s ≫ jse ≫ V.ι = iΓ ≫ (γ.Γo V' V).ι ≫ γ.c₂ := by
    rw [← Category.assoc, secondProjection_comm, Category.assoc, L.hq₂]
  have a1 := congrArg (fun f : Γs ⟶ A.M => f z) e1
  have a2 := congrArg (fun f : Γs ⟶ A.M => f z) e2
  simp only at a1 a2
  have m1 : γ.c₁ ((γ.Γo V' V).ι (iΓ z)) ∈ s.Y := by
    have := mem_of_ι hV' (specialOpenToSecondOpen (q₁s z))
    exact a1 ▸ this
  have m2 : γ.c₂ ((γ.Γo V' V).ι (iΓ z)) ∈ s.Y := by
    have := mem_of_ι hV (jse (q₂s z))
    exact a2 ▸ this
  have key := hR O K hl hL A γ n s Z hY ((γ.Γo V' V).ι (iΓ z)) m1 m2
  change (q₁s ≫ specialOpenToSecondOpen ≫ V'.ι) z ∈ Z ↔ (q₂s ≫ jse ≫ V.ι) z ∈ Z
  rw [a1, a2]
  exact key

end LocalEquationExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialFibreMaps
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem exists_special_fibre_pullback {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V') {Xs Xs' : SmallScheme₂}
    {is : Xs ⟶ L.X} {fs : Xs ⟶ Sp (ResidueField O)} (sqs : IsPullback is fs L.f (specMapOfRingHom₂ (residue O)))
    {is' : Xs' ⟶ L.X'} {fs' : Xs' ⟶ Sp (ResidueField O)} (sqs' : IsPullback is' fs' L.f' (specMapOfRingHom₂ (residue O))) :
    ∃ (Gs : SmallScheme₂) (ig : Gs ⟶ L.G) (p₁s : Gs ⟶ Xs') (p₂s : Gs ⟶ Xs),
      IsPullback ig p₁s L.p₁ is' ∧ IsPullback ig p₂s L.p₂ is := by
  have sq₂ := IsPullback.of_hasPullback L.p₂ is
  have w : (pullback.fst L.p₂ is ≫ L.p₁) ≫ L.f' = (pullback.snd L.p₂ is ≫ fs) ≫ specMapOfRingHom₂ (residue O) := by
    rw [Category.assoc, L.hp, ← Category.assoc, pullback.condition, Category.assoc, sqs.w, Category.assoc]
  refine ⟨pullback L.p₂ is, pullback.fst L.p₂ is, sqs'.lift _ _ w, pullback.snd L.p₂ is, ?_, sq₂⟩
  have big := sq₂.paste_vert sqs
  have e1 : sqs'.lift _ _ w ≫ fs' = pullback.snd L.p₂ is ≫ fs := sqs'.lift_snd _ _ w
  have e2 : L.p₁ ≫ L.f' = L.p₂ ≫ L.f := L.hp
  rw [← e1, ← e2] at big
  exact IsPullback.of_bot big (sqs'.lift_fst _ _ w).symm sqs'

omit [Trait O K] in
theorem exists_q {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V')
    {Xs' Vs' Gs Γs : SmallScheme₂} {is' : Xs' ⟶ L.X'} {js' : Vs' ⟶ Xs'} {specialOpenToSecondOpen : Vs' ⟶ V'.toScheme}
    (secondSpecialOpenSquare : IsPullback specialOpenToSecondOpen js' L.j' is') {ig : Gs ⟶ L.G} {p₁s : Gs ⟶ Xs'} (sq₁ : IsPullback ig p₁s L.p₁ is')
    {jΓs : Γs ⟶ Gs} {iΓ : Γs ⟶ (γ.Γo V' V).toScheme} (sqΓ : IsPullback iΓ jΓs L.jΓ ig) :
    ∃ q₁s : Γs ⟶ Vs', jΓs ≫ p₁s = q₁s ≫ js' ∧ q₁s ≫ specialOpenToSecondOpen = iΓ ≫ L.q₁ := by
  have w : (iΓ ≫ L.q₁) ≫ L.j' = (jΓs ≫ p₁s) ≫ is' := by
    rw [Category.assoc, ← L.h₁, ← Category.assoc, sqΓ.w, Category.assoc, sq₁.w, Category.assoc]
  exact ⟨secondSpecialOpenSquare.lift _ _ w, (secondSpecialOpenSquare.lift_snd _ _ w).symm, secondSpecialOpenSquare.lift_fst _ _ w⟩

omit [Trait O K] in
theorem exists_q₂ {A : IntegralModel₂ O K} {γ : WeightedCorrespondence A A} {V V' : A.M.Opens} (L : LocalCompactificationData (Λ := Λ) A γ V V')
    {Xs Vs Gs Γs : SmallScheme₂} {is : Xs ⟶ L.X} {js : Vs ⟶ Xs} {jse : Vs ⟶ V.toScheme}
    (specialOpenSquare : IsPullback jse js L.j is) {ig : Gs ⟶ L.G} {p₂s : Gs ⟶ Xs} (sq₂ : IsPullback ig p₂s L.p₂ is)
    {jΓs : Γs ⟶ Gs} {iΓ : Γs ⟶ (γ.Γo V' V).toScheme} (sqΓ : IsPullback iΓ jΓs L.jΓ ig) :
    ∃ q₂s : Γs ⟶ Vs, jΓs ≫ p₂s = q₂s ≫ js ∧ q₂s ≫ jse = iΓ ≫ L.q₂ := by
  have w : (iΓ ≫ L.q₂) ≫ L.j = (jΓs ≫ p₂s) ≫ is := by
    rw [Category.assoc, ← L.h₂, ← Category.assoc, sqΓ.w, Category.assoc, sq₂.w, Category.assoc]
  exact ⟨specialOpenSquare.lift _ _ w, (specialOpenSquare.lift_snd _ _ w).symm, specialOpenSquare.lift_fst _ _ w⟩

omit [Trait O K] in
theorem smooth_le {A : IntegralModel₂ O K} {n : ℕ} {Y V : A.M.Opens} [SmoothOfRelativeDimension n (Y.ι ≫ A.f)] (h : V ≤ Y) :
    SmoothOfRelativeDimension n (V.ι ≫ A.f) := by
  rw [← A.M.homOfLE_ι h, Category.assoc]
  have := smoothOfRelativeDimension_comp (n := 0) (m := n) (A.M.homOfLE h) (Y.ι ≫ A.f)
  rwa [zero_add] at this

end SpecialFibreMaps
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ThomClassExistence
variable {Λ : Type} [CommRing Λ]

theorem extensionByZero_baseChange {X U Xs Us : SmallScheme₂} {j : U ⟶ X} [IsOpenImmersion j] {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J}
    (he : e.IsExt0) {is : Xs ⟶ X} {js : Us ⟶ Xs} {jse : Us ⟶ U} (sq : IsPullback jse js j is) :
    ∃ es : DerivedArrowOver js 0 (done Λ Us) ((derivedEtalePullback Λ is).obj J), es.IsExt0 ∧
      es.comp (DerivedArrowOver.cartesianArrow is J) (js ≫ is) 0 = (DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [sq.w]) := by
  obtain ⟨es, hes⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree is J).bij js (js ≫ is) rfl 0 0 (add_zero 0) (done Λ Us)).2
    ((DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [sq.w]))
  simp only at hes
  have hc : ((DerivedArrowOver.u jse).comp e (js ≫ is) 0 (by rw [sq.w])).IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree _).comp he.1 _ _
  rw [← hes] at hc
  exact ⟨es, ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc (DerivedArrowOver.cart_isCartesianOfDegree _ _), vanOn_derivedEtalePullback sq.flip he.2⟩, hes⟩

variable {l k : ℕ} [Coef Λ l k]

theorem exists_thom {Γs Gs : SmallScheme₂} (jΓs : Γs ⟶ Gs) [IsOpenImmersion jΓs] {JGs : D Λ Gs}
    {eGs : DerivedArrowOver jΓs 0 (done Λ Γs) JGs} (special_isExtensionByZero : eGs.IsCartesianOfDegree) (t : Γ(Γs, ⊤)) {ζ : Γ(Γs, ⊤)} (hζ : Prim (l ^ k) ζ) :
    ∃ (QΓ : D Λ Γs) (ρΓ : DerivedArrowOver (𝟙 Γs) 0 QΓ (done Λ Γs)) (hρΓ : IsRes (SectionZeroSet t) ρΓ) (QG : D Λ Gs)
      (eQ : DerivedArrowOver jΓs 0 QΓ QG) (θG : DerivedArrowOver (𝟙 Gs) 2 JGs QG), QΓ.IsLE 0 ∧ QG.IsGE 0 ∧ eQ.IsExt0 ∧
      (kummerGysinArrow (l ^ k) hζ t hρΓ).comp eQ jΓs 2 = eGs.comp θG jΓs 2 := by
  have hT : IsClosed (SectionZeroSet t) := (Γs.basicOpen t).isOpen.isClosed_compl
  obtain ⟨J, QΓ, R, -, hR, hge, hle⟩ := exists_res_tri hT (done Λ Γs)
  have hQle : QΓ.IsLE 0 := (hle 0 inferInstance).2
  have hQge : QΓ.IsGE 0 := (hge 0 inferInstance).2
  obtain ⟨QG, eQ, heQ, hQGge, -⟩ := exists_isExt0 jΓs QΓ
  have sq : IsPullback jΓs (𝟙 Γs) (𝟙 Gs) jΓs := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  obtain ⟨θG, hθG, -⟩ := heQ.bij_c3 sq eGs special_isExtensionByZero 2 (kummerGysinArrow (l ^ k) hζ t hR) (Category.comp_id jΓs)
  refine ⟨QΓ, R.b, hR, QG, eQ, θG, hQle, hQGge 0 hQge, heQ, ?_⟩
  exact hθG.symm

end ThomClassExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
namespace LocalDataOfEquationAndFiniteness

theorem mem_sectionZeroSet_fn {X Y : SmallScheme₂} (g : X ⟶ Y) (t : Γ(Y, ⊤)) (x : X) : x ∈ SectionZeroSet (fn g t) ↔ g x ∈ SectionZeroSet t := by
  simp only [SectionZeroSet, fn, Set.mem_compl_iff, SetLike.mem_coe]
  change x ∉ X.basicOpen (g.app ⊤ t) ↔ g x ∉ Y.basicOpen t
  rw [← Scheme.preimage_basicOpen]
  rfl

theorem locDat_of (hE : LocEqn Λ l) (hF : LocFin Λ l) : LocDat Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY V V' hV hV' aV aV' eV eV' L
  have sqs := IsPullback.of_hasPullback L.f (specMapOfRingHom₂ (residue O))
  have sqs' := IsPullback.of_hasPullback L.f' (specMapOfRingHom₂ (residue O))
  have specialOpenSquare := IsPullback.of_hasPullback L.j (pullback.fst L.f (specMapOfRingHom₂ (residue O)))
  have secondSpecialOpenSquare := IsPullback.of_hasPullback L.j' (pullback.fst L.f' (specMapOfRingHom₂ (residue O)))
  obtain ⟨Gs, ig, p₁s, p₂s, sq₁, sq₂⟩ := SpecialFibreMaps.exists_special_fibre_pullback L sqs sqs'
  have sqΓ := IsPullback.of_hasPullback L.jΓ ig
  obtain ⟨q₁s, hq₁, firstProjection_comm⟩ := SpecialFibreMaps.exists_q L secondSpecialOpenSquare sq₁ sqΓ
  obtain ⟨q₂s, hq₂, secondProjection_comm⟩ := SpecialFibreMaps.exists_q₂ L specialOpenSquare sq₂ sqΓ
  obtain ⟨⟨ζ, hζ⟩, t', t, dt', dt, zt', zt, zΓ⟩ := hE k O K hl hL A γ n s Z hY V V' hV hV' eV eV' L _ _ sqs _ _ specialOpenSquare
    _ _ sqs' _ _ secondSpecialOpenSquare _ q₁s q₂s firstProjection_comm secondProjection_comm
  obtain ⟨es, hes, has⟩ := ThomClassExistence.extensionByZero_baseChange L.hV specialOpenSquare
  obtain ⟨es', hes', has'⟩ := ThomClassExistence.extensionByZero_baseChange L.hV' secondSpecialOpenSquare
  obtain ⟨eGs, special_isExtensionByZero, hag⟩ := ThomClassExistence.extensionByZero_baseChange L.hG sqΓ
  obtain ⟨φs, bc⟩ := exists_isBC sq₂ L.φ (DerivedArrowOver.cartesianArrow ig L.JG) (DerivedArrowOver.cartesianArrow _ L.P) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨φs', bc'⟩ := exists_isBC sq₁ L.φ' (DerivedArrowOver.cartesianArrow ig L.JG) (DerivedArrowOver.cartesianArrow _ L.P') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨us, hus⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst L.f (specMapOfRingHom₂ (residue O))) L.P).bij (𝟙 _) _
    (Category.id_comp (pullback.fst L.f (specMapOfRingHom₂ (residue O)))) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (pullback.fst L.f (specMapOfRingHom₂ (residue O))) L.JV).comp L.u (pullback.fst L.f (specMapOfRingHom₂ (residue O))) 0)
  obtain ⟨us', hus'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst L.f' (specMapOfRingHom₂ (residue O))) L.P').bij (𝟙 _) _
    (Category.id_comp (pullback.fst L.f' (specMapOfRingHom₂ (residue O)))) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (pullback.fst L.f' (specMapOfRingHom₂ (residue O))) L.JV').comp L.u' (pullback.fst L.f' (specMapOfRingHom₂ (residue O))) 0)
  have hζΓ : Prim (l ^ k) (cn (q₁s ≫ pullback.snd L.j' _ ≫ pullback.snd L.f' (specMapOfRingHom₂ (residue O))) (residue O ζ)) :=
    (hζ.map (residue O)).cn _
  obtain ⟨QΓ, ρΓ, hρΓ, QG, eQ, θG, hQle, hQGge, heQ, hθG⟩ :=
    ThomClassExistence.exists_thom (pullback.snd L.jΓ ig) special_isExtensionByZero.1 (fn q₁s t') hζΓ
  obtain ⟨PZ, φZ, -, hφZ⟩ := DerivedArrowOver.exists_push p₂s QG 0
  have hvan : VanOn QΓ ((pullback.fst L.jΓ ig).base ⁻¹' ((γ.Γo V' V).ι.base ⁻¹' (γ.c₁.base ⁻¹' Z)))ᶜ := by
    intro x hx
    apply hρΓ.1 x
    intro hz
    apply hx
    have h1 := (zt' (q₁s x.pt)).1 ((mem_sectionZeroSet_fn q₁s t' x.pt).1 hz)
    have e1 : q₁s ≫ pullback.fst L.j' _ ≫ V'.ι = pullback.fst L.jΓ ig ≫ (γ.Γo V' V).ι ≫ γ.c₁ := by
      rw [← Category.assoc, firstProjection_comm, Category.assoc, L.hq₁]
    have e2 := congrArg (fun f : pullback L.jΓ ig ⟶ A.M => f x.pt) e1
    have h2 : (q₁s ≫ pullback.fst L.j' _ ≫ V'.ι) x.pt ∈ Z := h1
    simp only at e2
    rw [e2] at h2
    exact h2
  have hPZ := hF O K hl hL A γ n s Z hY V V' hV hV' aV aV' L _ _ sqs ig p₂s sq₂ _ _ sqΓ hQle hvan eQ heQ hQGge φZ hφZ
  have qX : IsQuasiCompactSeparated L.X := by
    have := L.pf.isProper
    exact IsQuasiCompactSeparated.of_hom L.f
  have qXs : IsQuasiCompactSeparated (pullback L.f (specMapOfRingHom₂ (residue O))) := by
    have := (L.pf.bc (residue O) sqs).isProper
    exact IsQuasiCompactSeparated.of_hom (pullback.snd L.f (specMapOfRingHom₂ (residue O)))
  have hφs : φs.IsPush := L.pb₂.baseChangeAlong_of_properBaseChange _ φs L.φ _ _ bc (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hG) L.hφ
  obtain ⟨θ, hθ⟩ := (hφs.bij (𝟙 _) p₂s (Category.comp_id _) 2 2 (zero_add 2) PZ).2 (θG.comp φZ p₂s 2)
  exact ⟨⟨ζ, hζ, n, SpecialFibreMaps.smooth_le hV, SpecialFibreMaps.smooth_le hV', _, _, _, _, _, _, _, _, sqs, _, _, specialOpenSquare, inferInstance,
    _, _, sqs', _, _, secondSpecialOpenSquare, inferInstance, ig, p₁s, p₂s, sq₁, sq₂, _, inferInstance, _, sqΓ, q₁s, q₂s, hq₁, hq₂,
    firstProjection_comm, secondProjection_comm, t', t, dt', dt, zt', zt, zΓ, _, _, _, es, es', eGs, hes, hes', special_isExtensionByZero, _, _, _, has, has', hag, _, _,
    φs, φs', _, _, bc, bc', us, us', hus, hus', _, ρΓ, hρΓ, hζΓ, _, eQ, heQ, θG, hθG, _, φZ, hφZ, hPZ, θ, hθ⟩⟩

end LocalDataOfEquationAndFiniteness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictionVanishing

variable (Λ : Type) [CommRing Λ]

def ResVan : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃X V G Γ : SmallScheme₂⦄ (f : X ⟶ Sp κ) [IsProper f]
  (j : V ⟶ X) [IsOpenImmersion j] [IsAffine V] [LocallyOfFiniteType (j ≫ f)] (p : G ⟶ X) [IsProper p], UniversalPushforwardBaseChange Λ p →
  ∀ (jΓ : Γ ⟶ G) [IsOpenImmersion jΓ] (q : Γ ⟶ V), jΓ ≫ p = q ≫ j →
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → {a : Sp κ ⟶ Γ | a ≫ q = x}.Finite) →
  ∀ ⦃JV : D Λ X⦄ ⦃JG : D Λ G⦄ (eV : DerivedArrowOver j 0 (done Λ V) JV) (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG), eV.IsExt0 → eG.IsExt0 →
  ∀ ⦃P : D Λ X⦄ (φ : DerivedArrowOver p 0 JG P), φ.IsPush → ∀ (u : DerivedArrowOver (𝟙 X) 0 JV P) (t : Γ(V, ⊤)),
    (∀ x : Sp κ ⟶ V, x ≫ j ≫ f = 𝟙 _ → x (closedPoint κ) ∈ SectionZeroSet t →
      IsStalkWeight jΓ eG φ u (x ≫ j) ((DerivedArrowOver.u x).comp eV (x ≫ j) 0) fun _ => 0) →
  ∀ ⦃Q : D Λ X⦄ (ρ : DerivedArrowOver (𝟙 X) 0 Q JV), IsRes (j '' SectionZeroSet t) ρ → ρ.comp u (𝟙 X) 0 = 0

end RestrictionVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialFibreFiniteness
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem finite_closedPoints_over (hL : LiftP O K) {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (hQ : γ.flip.HasFiniteTargets s.Y s.Y)
    {V V' : A.M.Opens} (hV : V ≤ s.Y) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.Y) :
    {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ γ.Γo V' V ∧ z.map γ.c₁ γ.o₁ = x}.Finite := by
  refine Set.Finite.of_finite_image (f := fun z : γ.C.SpecialFibrePoints₂ => z.map γ.c₂ γ.o₂) ((hQ x hx).subset ?_) ?_
  · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    obtain ⟨w, hw, -⟩ := hL γ.C z ⊤ (by simp)
    refine ⟨hV ?_, w.map γ.c₂ γ.o₂, w.map γ.c₁ γ.o₁, ⟨w, rfl, rfl⟩, ?_, ?_⟩
    · have h2 : γ.c₂ z.pt ∈ V := hz.1
      exact h2
    · rw [RationalPointReduction.red_map, hw]
    · rw [RationalPointReduction.red_map, hw, hz1]
  · intro z₁ h₁ z₂ h₂ h
    exact RationalPointReduction.closedPoint_ext γ (h₁.2.trans h₂.2.symm) h

theorem mem_pt {X T : SmallScheme₂} (U : X.Opens) (x : T ⟶ U.toScheme) (t : T) : (x ≫ U.ι) t ∈ U := by
  have h : U.ι (x t) ∈ Set.range U.ι.base := ⟨_, rfl⟩
  rw [Scheme.Opens.range_ι] at h
  simpa using h

theorem finite_rationalPoints_over (hL : LiftP O K) {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A) (s : TruncationPiece A.M) (hQ : γ.flip.HasFiniteTargets s.Y s.Y)
    {V V' : A.M.Opens} (hV : V ≤ s.Y) (hV' : V' ≤ s.Y) (x' : Sp (ResidueField O) ⟶ V'.toScheme)
    (hx : x' ≫ V'.ι ≫ A.f = specMapOfRingHom₂ (residue O)) :
    {a : Sp (ResidueField O) ⟶ (γ.Γo V' V).toScheme | a ≫ (γ.Γo V' V).ι ≫ γ.c₁ = x' ≫ V'.ι}.Finite := by
  let X0 : A.SpecialFibrePoints₂ := ⟨x' ≫ V'.ι, by rw [Category.assoc]; exact hx⟩
  have hX0 : X0.pt ∈ s.Y := hV' (mem_pt V' x' _)
  have hF := finite_closedPoints_over hL γ s hQ (V' := V') hV X0 hX0
  refine Set.Finite.of_finite_image (f := fun a => a ≫ (γ.Γo V' V).ι) ((hF.image Subtype.val).subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    have hC : (a ≫ (γ.Γo V' V).ι) ≫ γ.C.f = specMapOfRingHom₂ (residue O) := by
      rw [← γ.o₁, Category.assoc, ← Category.assoc (γ.Γo V' V).ι, ← Category.assoc a, ha, Category.assoc]; exact hx
    refine ⟨⟨a ≫ (γ.Γo V' V).ι, hC⟩, ⟨?_, ?_⟩, rfl⟩
    · exact mem_pt _ a _
    · apply Subtype.ext
      show (a ≫ (γ.Γo V' V).ι) ≫ γ.c₁ = x' ≫ V'.ι
      rw [Category.assoc]; exact ha
  · intro a₁ _ a₂ _ h
    exact (cancel_mono (γ.Γo V' V).ι).1 h

theorem isWtS_congr {X G Γ : SmallScheme₂} {p : G ⟶ X} (jΓ : Γ ⟶ G) {Λ : Type} [CommRing Λ] {JG : D Λ G}
    (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {P K' : D Λ X} (φ : DerivedArrowOver p 0 JG P) (u : DerivedArrowOver (𝟙 X) 0 K' P) {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ X) (ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K') (m₁ m₂ : (Sp Ω ⟶ Γ) → Λ)
    (h : ∀ a : Sp Ω ⟶ Γ, a ≫ jΓ ≫ p = x → m₁ a = m₂ a) :
    IsStalkWeight jΓ eG φ u x ε m₁ → IsStalkWeight jΓ eG φ u x ε m₂ := by
  intro H G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  rw [H φ' ψ χ hbc τ' hτ w]
  refine finsum_congr fun a => ?_
  obtain ⟨a', h1, h2⟩ := a.2
  rw [h a.1 (by rw [← Category.assoc, ← h2, Category.assoc, hbc.sq.w, ← Category.assoc, h1, Category.id_comp])]

end SpecialFibreFiniteness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ZeroWeightVanishing
open IntegralModel₂ MiddleDegreeVanishing SpecialFibreFiniteness

theorem wt_zero {Λ : Type} [CommRing Λ] {l : ℕ} (hW : WtL Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hG : GcEx Λ l)
    (hD : OpDef Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hLP : LiftP O K) (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
    [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)] (hY : PieceStandingHypotheses Λ A γ s Z) {V V' : A.M.Opens} (hV : V ≤ s.Y)
    (hV' : V' ≤ s.Y) (L : LocalCompactificationData (Λ := Λ) A γ V V') (x' : Sp (ResidueField O) ⟶ V'.toScheme)
    (hx : x' ≫ V'.ι ≫ A.f = specMapOfRingHom₂ (residue O)) (hxZ : (x' ≫ V'.ι) (closedPoint _) ∈ Z) :
    IsStalkWeight L.jΓ L.eG L.φ' L.u' (x' ≫ L.j') ((DerivedArrowOver.u x').comp L.eV' (x' ≫ L.j') 0) fun _ => 0 := by
  have : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  have : SmoothOfRelativeDimension n (V'.ι ≫ A.f) := by
    have h : SmoothOfRelativeDimension (0 + n) (A.M.homOfLE hV' ≫ s.Y.ι ≫ A.f) := inferInstance
    rw [zero_add, ← Category.assoc, Scheme.homOfLE_ι] at h
    exact h
  have : Smooth (V'.ι ≫ A.f) := SmoothOfRelativeDimension.smooth n _
  obtain ⟨m, hmC, hmU⟩ := L.wt' (ResidueField O) x'
  let X0 : A.SpecialFibrePoints₂ := ⟨x' ≫ V'.ι, by rw [Category.assoc]; exact hx⟩
  obtain ⟨y, hy, -⟩ := hLP A X0 ⊤ (by simp)
  have hyV' : y.red.pt ∈ V' := by rw [hy]; exact mem_pt V' x' _
  have hfin := finite_closedPoints_over hLP γ s hY.qf' (V' := V') hV X0 (hV' (mem_pt V' x' _))
  have hWL := hW O K hl hLP A A γ.flip V' (γ.Γo V' V) hY.pb inf_le_right L.eC L.hC L.κC L.hκC y hyV'
    (by rw [hy]; exact hfin)
  rw [show y.red.1 = x' ≫ V'.ι from congrArg Subtype.val hy] at hWL
  have hPBC : UniversalPushforwardBaseChange Λ γ.c₁ := (hD O K hl hLP A A γ.flip hY.pb).1
  have hpush : (derivedPushArrow γ.c₁ L.JC).IsPush := derivedPushArrow_push γ.c₁ (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero L.hC)
  have hfinS := finite_rationalPoints_over hLP γ s hY.qf' hV hV' x' hx
  refine isWtS_congr _ _ _ _ _ _ m _ (fun a ha => ?_) hmU
  have haq : a ≫ L.q₁ = x' := by
    apply (cancel_mono L.j').1
    rw [Category.assoc, ← L.h₁, ← Category.assoc]; exact ha
  have ha1 : a ≫ (γ.Γo V' V).ι ≫ γ.c₁ = x' ≫ V'.ι := by rw [← L.hq₁, ← Category.assoc, haq]
  have e1 := hU γ.c₁ hPBC (γ.Γo V' V).ι L.eC L.hC (derivedPushArrow γ.c₁ L.JC) hpush _ (x' ≫ V'.ι) (A.frm Λ (x' ≫ V'.ι))
    hfinS m _ hmC hWL a ha1
  rw [e1]
  have hC : a ≫ (γ.Γo V' V).ι ≫ γ.flip.C.f = specMapOfRingHom₂ (residue O) := by
    show a ≫ (γ.Γo V' V).ι ≫ γ.C.f = _
    rw [← γ.o₁, ← Category.assoc (γ.Γo V' V).ι, ← Category.assoc a, ha1, Category.assoc]; exact hx
  have key : ∀ h : a ≫ (γ.Γo V' V).ι ≫ γ.flip.C.f = specMapOfRingHom₂ (residue O),
      ((∑ᶠ z : {z : γ.flip.C.Pt // z.map γ.flip.c₂ γ.flip.o₂ = y ∧ z.red = γ.flip.qt (γ.Γo V' V) a h},
        γ.flip.wt z.1 : ℤ) : Λ) = 0 := by
    intro h
    have hfinG : {z : γ.flip.C.Pt | z.map γ.flip.c₂ γ.flip.o₂ = y}.Finite :=
      ((hG O K hl hLP).2.2.2 A A γ.flip).1 y
    have h₂ : (γ.flip.qt (γ.Γo V' V) a h).map γ.flip.c₂ γ.flip.o₂ = y.red := by
      apply Subtype.ext
      rw [hy]
      show (a ≫ (γ.Γo V' V).ι) ≫ γ.c₁ = x' ≫ V'.ι
      rw [Category.assoc]; exact ha1
    have e := RationalPointReduction.count_eq γ.flip y hfinG _ h₂ _ rfl
    have hx₂ : ((γ.flip.qt (γ.Γo V' V) a h).map γ.flip.c₁ γ.flip.o₁).pt ∈ s.Y := by
      have h3 : γ.c₂ ((a ≫ (γ.Γo V' V).ι) (closedPoint _)) ∈ V := (mem_pt _ a _).1
      exact hV h3
    have k0 := hY.kh y (hV' hyV') (by rw [hy]; exact hxZ) _ hx₂
    rw [← e, show γ.flip.hk = γ.kh from rfl, k0, Int.cast_zero]
  exact (dif_pos hC).trans (key hC)

end ZeroWeightVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictionExistence

variable {Λ : Type} [CommRing Λ]

theorem res_ex {X V : SmallScheme₂} (j : V ⟶ X) [IsOpenImmersion j] (t : Γ(V, ⊤)) {JV : D Λ X}
    {eV : DerivedArrowOver j 0 (done Λ V) JV} (hV : eV.IsExt0) : ∃ (Q : D Λ X) (ρ : DerivedArrowOver (𝟙 X) 0 Q JV), IsRes (j '' SectionZeroSet t) ρ := by
  obtain ⟨J₀, P₀, R, -, hR, -, -⟩ := exists_res_tri (isClosed_sectionZeroSet t) (done Λ V)
  obtain ⟨Q, eQ, heQ, -, -⟩ := exists_isExt0 j P₀
  have sq : IsPullback j (𝟙 V) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, ha, -⟩ := hV.bij sq eQ heQ.1 0 R.b
  refine ⟨Q, a, cpt_isRes_push (i := j) ?_ hV.1 heQ.1 hV.2 heQ.2 (ρ' := R.b) ?_ ?_⟩
  · intro x hx
    refine ⟨IsOpenImmersion.lift j x.x ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨q, rfl⟩
    have : q = closedPoint x.Ω := Subsingleton.elim _ _
    subst this
    exact hx
  · have h := congrArg DerivedArrowOver.ce ha
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at h
    exact h
  · rw [Set.preimage_image_eq _ j.isOpenEmbedding.injective]
    exact hR

end RestrictionExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace SpecialFibreEquationProof

theorem mem_basicOpen_appLE {X Y : SmallScheme₂} (u : X ⟶ Y) {V : Y.Opens} (hu : ⊤ ≤ u ⁻¹ᵁ V) (h : Γ(Y, V)) (x : X) :
    x ∈ X.basicOpen (u.appLE V ⊤ hu h) ↔ u x ∈ Y.basicOpen h := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res]
  simp only [top_inf_eq]
  exact (SetLike.ext_iff.1 (Scheme.preimage_basicOpen u h) x).symm

theorem eq_of_closedPoints {X : Type} [TopologicalSpace X] [JacobsonSpace X] {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) (h : ∀ x ∈ closedPoints X, x ∈ S ↔ x ∈ T) : S = T := by
  rw [← closure_inter_closedPoints hS, ← closure_inter_closedPoints hT]
  congr 1
  ext x
  exact ⟨fun ⟨h1, h2⟩ => ⟨(h x h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h x h2).2 h1, h2⟩⟩

theorem spEqn (l : ℕ) : SpecialFibreEquation l := by
  intro O K _ _ _ _ _ hl hL A Z V hZ hZs eq Vs jse g pb
  obtain ⟨h, hZh, htan⟩ := eq
  have hu : ⊤ ≤ (jse ≫ V.ι) ⁻¹ᵁ V := fun v _ => LocalEquationExistence.mem_of_ι le_rfl (jse v)
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback pb inferInstance
  have : JacobsonSpace Vs := LocallyOfFiniteType.jacobsonSpace g
  have qt : ∀ x : Sp (ResidueField O) ⟶ Vs, x ≫ g = 𝟙 _ → (x ≫ jse ≫ V.ι) ≫ A.f = specMapOfRingHom₂ (residue O) := by
    intro x hx
    simp only [Category.assoc]
    rw [pb.w, ← Category.assoc, hx, Category.id_comp]
  have key : ∀ x : Sp (ResidueField O) ⟶ Vs, ∀ hx : x ≫ g = 𝟙 _,
      ((jse ≫ V.ι) (x (closedPoint _)) ∈ Z ↔ (jse ≫ V.ι) (x (closedPoint _)) ∉ A.M.basicOpen h) :=
    fun x hx => hZh ⟨x ≫ jse ≫ V.ι, qt x hx⟩ (LocalEquationExistence.mem_of_ι le_rfl _)
  let t := (jse ≫ V.ι).appLE V ⊤ hu h
  have ht : ∀ v : Vs, v ∈ SectionZeroSet t ↔ (jse ≫ V.ι) v ∈ Z := by
    have e := eq_of_closedPoints (S := SectionZeroSet t) (T := (jse ≫ V.ι).base ⁻¹' Z)
      (Vs.basicOpen t).isOpen.isClosed_compl (hZ.preimage (jse ≫ V.ι).base.hom.continuous) (fun q hq => by
        have hx := pointOfClosedPoint_comp g q hq
        have hxq := pointOfClosedPoint_apply g q hq (closedPoint _)
        have k1 := key _ hx
        rw [hxq] at k1
        show q ∉ Vs.basicOpen t ↔ (jse ≫ V.ι) q ∈ Z
        rw [mem_basicOpen_appLE, k1])
    intro v
    exact Set.ext_iff.1 e v
  refine ⟨t, ?_, ht⟩
  intro x hx hxt
  have hxZ : (jse ≫ V.ι) (x (closedPoint _)) ∈ Z := (ht _).1 hxt
  obtain ⟨ξ, hξ, hξf, hξx, hξh⟩ := htan ⟨x ≫ jse ≫ V.ι, qt x hx⟩ (LocalEquationExistence.mem_of_ι le_rfl _) hxZ
  have hrange : Set.range ξ.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨y, rfl⟩
    have : ξ.base y ∈ V := hξ (show y ∈ (⊤ : (Sp (DualNumber (ResidueField O))).Opens) from trivial)
    rw [Scheme.Opens.range_ι]
    exact this
  let ξV := IsOpenImmersion.lift V.ι ξ hrange
  have hξV : ξV ≫ V.ι = ξ := IsOpenImmersion.lift_fac _ _ _
  have w : ξV ≫ V.ι ≫ A.f = specMapOfRingHom₂ (algebraMap (ResidueField O) (DualNumber (ResidueField O))) ≫
      specMapOfRingHom₂ (residue O) := by
    rw [← Category.assoc, hξV, hξf, specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let ξs := pb.lift ξV _ w
  refine ⟨ξs, pb.lift_snd _ _ w, ?_, ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst]
      apply (cancel_mono V.ι).1
      rw [Category.assoc, hξV, Category.assoc]
      exact hξx
    · rw [Category.assoc, pb.lift_snd, hx, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have e0 : (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom.comp
          (algebraMap (ResidueField O) (DualNumber (ResidueField O))) = RingHom.id _ := by
        ext a; simp
      rw [e0, CommRingCat.ofHom_id, Spec.map_id]
  · have e : ξs ≫ jse ≫ V.ι = ξ := by rw [← Category.assoc, pb.lift_fst, hξV]
    have k2 : ∀ (f : Sp (DualNumber (ResidueField O)) ⟶ A.M) (_ : f = ξ) (hh : ⊤ ≤ f ⁻¹ᵁ V),
        f.appLE V ⊤ hh h = ξ.appLE V ⊤ hξ h := by
      rintro f rfl hh; rfl
    have k3 : fn ξs t = (ξs ≫ jse ≫ V.ι).appLE V ⊤ (by rw [e]; exact hξ) h := by
      have h4 := congrArg (fun φ => φ h) (Scheme.Hom.appLE_comp_appLE ξs (jse ≫ V.ι) V ⊤ ⊤ hu le_top)
      simp only [CommRingCat.comp_apply] at h4
      rw [← h4]
      show ξs.app ⊤ ((jse ≫ V.ι).appLE V ⊤ hu h) = _
      simp [Scheme.Hom.appLE]
      rfl
    rw [k3, k2 _ e]
    exact hξh

end SpecialFibreEquationProof
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
namespace LocalRelationsAssembly

theorem relAll_of (hM : ModelProperties Λ l) : RelAll Λ l := by
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hY w h1 h2
  obtain ⟨hA, -, -, hmap, -⟩ := hM O K hl hLP
  obtain ⟨-, -, -, -, -, -, -, -, hlcC⟩ := hA γ.C
  have hsp : γ.c₁.base ⁻¹' A.sp = γ.C.sp := ((hmap γ.C A γ.c₁ γ.d₁ γ.w₁).2 γ.o₁).2
  have hsp2 : γ.c₂.base ⁻¹' A.sp = γ.C.sp := ((hmap γ.C A γ.c₂ γ.d₂ γ.w₂).2 γ.o₂).2
  have key : ∀ (a b : γ.C.M ⟶ A.M), a.base ⁻¹' A.sp = γ.C.sp →
      (∀ y : γ.C.Pt, a y.red.pt ∈ s.Y → b y.red.pt ∈ s.Y → (a y.red.pt ∈ Z ↔ b y.red.pt ∈ Z)) →
      a w ∈ s.Y → b w ∈ s.Y → a w ∈ Z → b w ∈ Z := by
    intro a b hsa hrel ha1 hb1 haZ
    by_contra hbZ
    let U : Set γ.C.M := (a.base ⁻¹' (s.Y : Set A.M) ∩ b.base ⁻¹' (s.Y : Set A.M)) ∩ (b.base ⁻¹' Z)ᶜ
    have hU : IsOpen U := ((s.Y.isOpen.preimage a.base.hom.continuous).inter
      (s.Y.isOpen.preimage b.base.hom.continuous)).inter (hY.cl.preimage b.base.hom.continuous).isOpen_compl
    have hW : IsLocallyClosed (U ∩ a.base ⁻¹' Z) := ⟨_, _, hU, hY.cl.preimage a.base.hom.continuous, rfl⟩
    have hWsp : U ∩ a.base ⁻¹' Z ⊆ γ.C.sp := fun q hq => by rw [← hsa]; exact hY.zs hq.2
    obtain ⟨y, hy⟩ := hlcC _ hW hWsp ⟨w, ⟨⟨ha1, hb1⟩, hbZ⟩, haZ⟩
    exact hy.1.2 ((hrel y hy.1.1.1 hy.1.1.2).1 hy.2)
  constructor
  · exact key γ.c₁ γ.c₂ hsp (fun y k1 k2 => hY.rel (y.map γ.c₁ γ.o₁) (y.map γ.c₂ γ.o₂) ⟨y, rfl, rfl⟩ k1 k2) h1 h2
  · exact key γ.c₂ γ.c₁ hsp2
      (fun y k1 k2 => (hY.rel (y.map γ.c₁ γ.o₁) (y.map γ.c₂ γ.o₂) ⟨y, rfl, rfl⟩ k2 k1).symm) h2 h1

end LocalRelationsAssembly
end NearbyCycles
end
end

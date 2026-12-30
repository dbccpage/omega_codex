import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.QuotientExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeCompositionPoints
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem geo {X : SmallScheme₄} (f : X ⟶ Sp R) (y : X) (h : (f.base y).asIdeal = ⊥) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (s : R →+* Ω) (w : Sp Ω ⟶ X) (t : Sp Ω),
      Function.Injective s ∧ w ≫ f = spm s ∧ w.base t = y := by
  let w : Sp (AlgebraicClosure (X.residueField y)) ⟶ X :=
    spm (algebraMap (X.residueField y) (AlgebraicClosure (X.residueField y))) ≫ X.fromSpecResidueField y
  let t : Sp (AlgebraicClosure (X.residueField y)) := default
  have hw : w.base t = y := by
    simp only [w, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply y _
  let s : R →+* AlgebraicClosure (X.residueField y) := (Spec.preimage (w ≫ f)).hom
  have hs : w ≫ f = spm s := (Spec.map_preimage (w ≫ f)).symm
  refine ⟨_, inferInstance, inferInstance, s, w, t, ?_, hs, hw⟩
  refine (injective_iff_map_eq_zero s).2 fun r hr => ?_
  have h1 : (f.base (w.base t)).asIdeal = ((spm s).base t).asIdeal := by
    rw [← Scheme.Hom.comp_apply, hs]
  have h2 : r ∈ ((spm s).base t).asIdeal := by
    show s r ∈ t.asIdeal
    rw [hr]; exact Ideal.zero_mem _
  rw [← h1, hw, h] at h2
  exact h2

theorem pt_eq (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {i₁ i₂ i₃ : Lev D} {S₁ : Sh i₁ s₀} {S₂ : Sh i₂ s₀}
    {S₃ : Sh i₃ s₀} {δ δ' δ'' : D.G} {a : S₁.X ⟶ S₂.X} {b : S₂.X ⟶ S₃.X} {c : S₁.X ⟶ S₃.X} (o₁ : i₁.Ok s₀)
    (ha : HeckePointDescription S₂ S₁ δ a) (hb : HeckePointDescription S₃ S₂ δ' b) (hc : HeckePointDescription S₃ S₁ δ'' c) (hK : δ''⁻¹ * (δ * δ') ∈ i₃.K)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (hs : Function.Injective s)
    (x : Sp Ω ⟶ S₁.X) (hx : x ≫ S₁.f = spm s) : x ≫ a ≫ b = x ≫ c := by
  have hd : IsUnit ((s.comp s₀) D.dis) := o₁.2.2.map s
  obtain ⟨u, hu⟩ := S₁.pt_surj s (x ≫ S₁.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) i₁ hd).1 u).1 ((S₁.adm s u hs).1 ⟨x, hu.symm⟩)
  obtain ⟨p₂, r₂⟩ := action_holds k D Ω (s.comp s₀) p δ hd
  obtain ⟨p₃, r₃⟩ := action_holds k D Ω (s.comp s₀) p₂ δ' hd
  obtain ⟨q, r⟩ := action_holds k D Ω (s.comp s₀) p δ'' hd
  obtain ⟨u₂, l₂⟩ := en k D Ω (s.comp s₀) i₂ p₂
  obtain ⟨u₃, l₃⟩ := en k D Ω (s.comp s₀) i₃ p₃
  obtain ⟨v, lv⟩ := en k D Ω (s.comp s₀) i₃ q
  have e₁ := ha.2 Ω s p p₂ u u₂ x hs r₂ hp l₂ hu.symm
  have e₂ := hb.2 Ω s p₂ p₃ u₂ u₃ (x ≫ a) hs r₃ l₂ l₃ (by rw [Category.assoc]; exact e₁)
  have e₃ := hc.2 Ω s p q u v x hs r hp lv hu.symm
  have rr := rc k D Ω (s.comp s₀)
  have hr : Rel (δ''⁻¹ * (δ * δ')) q p₃ := rr.2.1 _ _ _ _ _ (rr.2.2.1 _ _ _ r) (rr.2.1 _ _ _ _ _ r₂ r₃)
  have e₄ := (S₃.pt_iff s v u₃).2 (((lc k D Ω (s.comp s₀) i₃ hd).2.2 q p₃ v u₃ lv l₃).2 ⟨_, hK, hr⟩)
  have := S₃.cl
  rw [← cancel_mono S₃.c]
  simp only [Category.assoc] at e₂ e₃ ⊢
  rw [e₂, e₃, e₄]

end HeckeCompositionPoints

open HeckeCompositionPoints in
theorem heckeMap_comp_dedekindDomain (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : HeckeCompR := by
  intro k _ _ D R _ _ _ s₀ i₁ i₂ i₃ S₁ S₂ S₃ δ δ' δ'' a b c h₀ o₁ o₂ o₃ ha hb hc hK
  have := S₁.red
  have := S₃.cl
  have : Flat S₁.f := S₁.flat
  have : IsSeparated S₃.f := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (_root_.UnitaryShimuraModels.ShimuraModelExistence.qproj_closedImmersion_comp S₃.c S₃.π S₃.qp)).2
  have dn := ((cl R (FractionRing R)).2 S₁.X _ S₁.f _ _
    (IsPullback.of_hasPullback S₁.f (spm (algebraMap R (FractionRing R))))).2.1
  have e : (a ≫ b) ≫ S₃.f = c ≫ S₃.f := by rw [Category.assoc, hb.1, ha.1, hc.1]
  suffices IsDominant (equalizer.ι (a ≫ b) c) from
    ext_of_isDominant_of_isSeparated S₃.f e (equalizer.ι _ _) (equalizer.condition _ _)
  refine ⟨fun z => ?_⟩
  obtain ⟨y, hy, hy₀⟩ := dn z
  refine closure_mono (Set.singleton_subset_iff.2 ?_) (specializes_iff_mem_closure.1 hy)
  obtain ⟨Ω, _, _, s, w, t, hs, hw, ht⟩ := geo S₁.f y hy₀
  have : CharZero Ω := charZero_of_injective_ringHom hs
  exact ⟨(equalizer.lift w (pt_eq lc en rc o₁ ha hb hc hK s hs w hw)).base t, by
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]; exact ht⟩

theorem heckeCompR_of_level_rel_calculus (cl : _root_.UnitaryShimuraModels.FlatClosureGenericFibre) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : HeckeCompR :=
  heckeMap_comp_dedekindDomain cl lc en rc

end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.ModuliPoints.BasicOpenSectionEquality
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {R : Type} [CommRing R]

theorem not_mem_basicOpen {X : SmallScheme₄} {T : Type} [CommRing T] (w : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ w ⁻¹ᵁ U)
    (d : Γ(X, U)) (e : evalAt w U h d = 0) (t : Sp T) : w.base t ∉ X.basicOpen d := by
  intro hm
  have h0 : w.appLE U ⊤ h d = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of T)).hom).1
    rw [map_zero]; exact e
  have h1 : t ∈ (Sp T).basicOpen (w.appLE U ⊤ h d) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res]
    refine ⟨trivial, ?_⟩
    rw [← Scheme.preimage_basicOpen]
    exact hm
  rw [h0, Scheme.basicOpen_zero] at h1
  exact h1

theorem sec_eq {X : SmallScheme₄} [IsReduced X] (f : X ⟶ Sp R)
    (dn : ∀ x : X, ∃ y : X, y ⤳ x ∧ (f.base y).asIdeal = ⊥) (U : X.Opens) (a b : Γ(X, U))
    (H : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : R →+* Ω) (w : Sp Ω ⟶ X) (h : ⊤ ≤ w ⁻¹ᵁ U),
      Function.Injective s → w ≫ f = spm s → evalAt w U h a = evalAt w U h b) : a = b := by
  rw [← sub_eq_zero, ← AlgebraicGeometry.basicOpen_eq_bot_iff]
  by_contra hne
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne
  obtain ⟨y, hy, hy₀⟩ := dn z
  have hyo : y ∈ X.basicOpen (a - b) := hy.mem_open (X.basicOpen (a - b)).isOpen hz
  obtain ⟨Ω, _, _, s, w, t, hs, hw, ht⟩ := IwahoriModel.SG.HeckeCompositionPoints.geo f y hy₀
  have hU : ⊤ ≤ w ⁻¹ᵁ U := fun t' _ => by
    have : t' = t := Subsingleton.elim _ _
    subst this
    show w.base t' ∈ U
    rw [ht]; exact X.basicOpen_le _ hyo
  refine not_mem_basicOpen w U hU (a - b) ?_ t (ht ▸ hyo)
  have := H Ω s w hU hs hw
  simp only [evalAt, map_sub] at this ⊢
  exact sub_eq_zero.2 this

end IwahoriModel.ModuliPoints.BasicOpenSectionEquality
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem sections_eq_of_geometric_points : SecPts := by
  intro k _ _ D i R _ _ _ s₀ S _ _ _ V s t H
  have := S.red
  have : Flat S.f := S.flat
  have dn := ((clos_holds R (FractionRing R)).2 S.X _ S.f _ _
    (IsPullback.of_hasPullback S.f (spm (algebraMap R (FractionRing R))))).2.1
  refine IwahoriModel.ModuliPoints.BasicOpenSectionEquality.sec_eq S.f dn V s t fun Ω _ _ σ w h hσ hw => ?_
  have : CharZero Ω := charZero_of_injective_ringHom hσ
  exact H Ω σ w h hσ hw

theorem hom_determined_on_marked_points : RigidRel := by
  intro k _ _ D i Ω _ _ _ s δ p v₁ v₂ t₁ φ φ' hl H
  have := hl.1
  have e : Hom.comp φ t₁ = Hom.comp φ' t₁ := HeckeRelationCalculus.ptDet rigid_holds₂ _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    have := H (δ⁻¹ • y)
    rwa [smul_inv_smul, ← Hom.comp_app, ← Hom.comp_app] at this
  exact Hom.ext' ((cancel_epi (Hom.m t₁)).1 (by rw [← Hom.comp_m, ← Hom.comp_m, e]))

end IwahoriModel.SG
end
end

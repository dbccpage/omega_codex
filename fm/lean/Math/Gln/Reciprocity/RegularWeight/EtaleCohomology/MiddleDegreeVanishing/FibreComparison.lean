import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalisationRestriction
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietoris
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IsolatedPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SectionsOverField
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.OperatorCalculus
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.Composition
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.OpenSubmodels
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightedFibreSums
section
noncomputable section
namespace NearbyCycles
theorem fibreFrameComparison_of_W (Λ : Type) [CommRing Λ] (l : ℕ) (hW : FibreTransportAtPoint.SheafCutArrowComparison Λ l) (hN : FibreTransportAtPoint.TrNat Λ) : FibreFrameComparison Λ l :=
  fibreFrameComparison_of Λ l (FibreTransportAtPoint.frameCutArrowComparison_of Λ l hW hN (FibreTransportAtPoint.trEx Λ))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RestrictionZeroCriterion
variable {Λ : Type} [CommRing Λ]

theorem res_zero_iff {X T T' : SmallScheme₂} {K : D Λ X} (a : T ⟶ X) (b : T' ⟶ T) (c : PullbackHypercohomologyAlong K a 0) :
    PullbackHypercohomologyAlong.res c b (b ≫ a) rfl = 0 ↔ (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)).act c 0 = 0 := by
  obtain ⟨e, he⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b ((derivedEtalePullback Λ a).obj K)).bij (𝟙 T') b (Category.id_comp _) 0 0 (by simp)
    ((derivedEtalePullback Λ (b ≫ a)).obj K)).2 (DerivedArrowOver.tr K b a (b ≫ a) rfl)
  have he' : e.comp (DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)) b 0 = DerivedArrowOver.tr K b a (b ≫ a) rfl := he
  have hec : e.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (he' ▸ DerivedArrowOver.tr_isCartesianOfDegree K b a (b ≫ a) rfl) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have key : PullbackHypercohomologyAlong.res c b (b ≫ a) rfl = e.act ((DerivedArrowOver.cartesianArrow b ((derivedEtalePullback Λ a).obj K)).act c 0) 0 := by
    rw [DerivedArrowOver.act_act e (DerivedArrowOver.cartesianArrow b _) c (Category.id_comp _) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp), he']
    rfl
  rw [key]
  constructor
  · intro h
    apply (bijective_act_of_isCartesianOfDegree hec 0).1
    simp only
    rw [h, AffineLineCharts.act_zero]
  · intro h
    rw [h, AffineLineCharts.act_zero]

theorem det_zero {X T : SmallScheme₂} [CompactSpace T] (t : T ⟶ X) {K : D Λ X} (hK : Bdd K) (F : Set T) (hF : F.Finite)
    (hFo : ∀ z ∈ F, IsOpen ({z} : Set T)) (hFc : ∀ z ∈ F, IsClosed ({z} : Set T)) (c : PullbackHypercohomologyAlong K t 0)
    (h0 : ∀ U : T.Opens, Disjoint (U : Set T) F → PullbackHypercohomologyAlong.res c U.ι (U.ι ≫ t) rfl = 0)
    (h1 : ∀ z ∈ F, ∀ U : T.Opens, (U : Set T) = {z} → PullbackHypercohomologyAlong.res c U.ι (U.ι ≫ t) rfl = 0) : c = 0 := by
  have hFC : IsClosed F := by
    rw [← F.biUnion_of_singleton]
    exact hF.isClosed_biUnion hFc
  have hFO : IsOpen F := by
    rw [← F.biUnion_of_singleton]
    exact isOpen_biUnion hFo
  refine compact_zero4h t K hK c fun z => ?_
  by_cases hz : z ∈ F
  · refine ⟨⟨{z}, hFo z hz⟩, ⟨hFc z hz, hFo z hz⟩, rfl, h1 z hz _ rfl⟩
  · refine ⟨⟨Fᶜ, hFC.isOpen_compl⟩, ⟨hFO.isClosed_compl, hFC.isOpen_compl⟩, hz, h0 _ ?_⟩
    exact disjoint_compl_left
end RestrictionZeroCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace VanishingOnOpenSet
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}

theorem mem_F (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂) {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    (hsq : IsPullback g' p' κ.c₂ x.1) (z : Sp (ResidueField O) ⟶ G') (hz : z ≫ p' = 𝟙 _)
    (hL : κ.c₁ ((z ≫ g') (closedPoint (ResidueField O))) ∈ s'.L) : ∃ a : κ.LiftableFibrePoints x g' p', a.up = z := by
  let a : κ.LiftableFibrePoints x g' p' := ⟨z ≫ g', by rw [Category.assoc, hsq.w, ← Category.assoc, hz, Category.id_comp], hL, z, hz, rfl⟩
  refine ⟨a, hsq.hom_ext ?_ ?_⟩
  · rw [a.up_spec.2]
  · rw [a.up_spec.1, hz]

theorem up_eq (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂) {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    (hsq : IsPullback g' p' κ.c₂ x.1) (z z' : Sp (ResidueField O) ⟶ G') (hz : z ≫ p' = 𝟙 _) (hz' : z' ≫ p' = 𝟙 _)
    (h : z ≫ g' = z' ≫ g') : z = z' := hsq.hom_ext h (by rw [hz, hz'])

theorem frame_act_congr_proof {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G}
    {J' : D Λ G'} (ψ : DerivedArrowOver g' 0 J' JG) (a : W ⟶ Γ) (a₁ a₂ : W ⟶ G') (e : a₁ = a₂) (h₁ : a₁ ≫ g' = a ≫ jΓ)
    (h₂ : a₂ ≫ g' = a ≫ jΓ) (c : EtaleHypercohomology J' 0) :
    (frS eG ψ a a₁ h₁).act c 0 = (frS eG ψ a a₂ h₂).act c 0 := by
  subst e; rfl

theorem zero_open {k : Type} [Field k] [IsAlgClosed k] {G' X : SmallScheme₂} (p' : G' ⟶ Sp k) [LocallyOfFiniteType p']
    (U : G'.Opens) (t : G' ⟶ X) {L : D Λ X} (T : Set X) (hT : VanOn L T)
    (hU : ∀ y : Sp k ⟶ U.toScheme, y ≫ U.ι ≫ p' = 𝟙 _ → t ((y ≫ U.ι) (closedPoint k)) ∈ T) :
    IsZero ((derivedEtalePullback Λ (U.ι ≫ t)).obj L) := by
  refine isZero_of_closed (U.ι ≫ p') _ fun y hy => ?_
  refine Loc.isZero_pb' (U.ι ≫ t) y (y ≫ U.ι ≫ t) rfl ?_
  refine hT.res_isZero _ fun q => ?_
  rw [CutPointWeightSupport.pt_eq q]
  exact hU y hy

theorem zero_open' {k : Type} [Field k] [IsAlgClosed k] {G' : SmallScheme₂} (p' : G' ⟶ Sp k) [LocallyOfFiniteType p']
    (U : G'.Opens) {L : D Λ G'} (T : Set G') (hT : VanOn L T)
    (hU : ∀ y : Sp k ⟶ U.toScheme, y ≫ U.ι ≫ p' = 𝟙 _ → (y ≫ U.ι) (closedPoint k) ∈ T) :
    IsZero ((derivedEtalePullback Λ U.ι).obj L) := by
  refine isZero_of_closed (U.ι ≫ p') _ fun y hy => ?_
  refine Loc.isZero_pb' U.ι y (y ≫ U.ι) rfl ?_
  refine hT.res_isZero _ fun q => ?_
  rw [CutPointWeightSupport.pt_eq q]
  exact hU y hy
end VanishingOnOpenSet

open CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow OpenCorrespondenceFiniteness in
theorem cmpWc_of (Λ : Type) [CommRing Λ] (l : ℕ) (hC : PointwisePullbackFormula.CutEtaC Λ l) (hJ : PointwisePullbackFormula.PullbackFormulaAtPoint Λ l) :
    WeightComparisonStatements.ClassesAgreeOnCutFibre Λ l := by
  intro hP hM O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V _ JC eC heC κC hκC x hx hxV
    G' g' p' J' P' φ' ψ χ hbc G'' g'' p'' J'' P'' φ'' ψ'' χ'' hbc'' JΨ PΨ φΨ ψΨ χΨ hbcΨ i hi hp θC hθC θS hθS
    ρ' hρ' α' hα' w v hval
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hsq : IsPullback g' p' (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₂ x.1 := hbc.sq
  have : IsProper p' := MorphismProperty.of_isPullback (P := @IsProper) hbc.sq inferInstance
  have : CompactSpace G' := QuasiCompact.compactSpace_of_compactSpace p'
  have hΨC : Bdd (γ.C.Ψ Λ) := ⟨0, ((hM O K hl hLift).1 γ.C).2.2.1⟩
  have hJΨ : Bdd JΨ := hbcΨ.c₁.bdd hΨC
  have hxY : x.pt ∈ (s.Y : Set A.M) := hx.1
  obtain ⟨-, -, -, hfin, -⟩ := rlStk Λ l hP hM (rlShf hP hM) O K hl hLift A' A s' s (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) hT' hT x hxY φ' ψ χ hbc
  obtain ⟨-, -, hzero, -⟩ := rlShf hP hM O K hl hLift A' A s' s (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) hT' hT
  have hc2 : ∀ z : Sp (ResidueField O) ⟶ G', z ≫ p' = 𝟙 _ →
      γ.c₂ (cι γ s (g' (z (closedPoint (ResidueField O))))) = x.pt := fun z hz =>
    CutPointsEquivalence.pt_x x (z ≫ g' ≫ cι γ s) γ.c₂ (by
      rw [Category.assoc, Category.assoc, hbc.sq.w, ← Category.assoc, hz, Category.id_comp])
  have hGL : ∀ z : Sp (ResidueField O) ⟶ G', z ≫ p' = 𝟙 _ →
      cι γ s (g' (z (closedPoint (ResidueField O)))) ∈ gO γ s' V →
      (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₁ ((z ≫ g') (closedPoint (ResidueField O))) ∈ s'.L := fun z hz hm =>
    tgt_L hA _ hm (show γ.c₂ (cι γ s (g' (z (closedPoint (ResidueField O))))) ∈ s.L by rw [hc2 z hz]; exact hx)
  let F : Set G' := Set.range fun a : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p' => (a.up : Sp (ResidueField O) ⟶ G') (closedPoint (ResidueField O))
  have hF : F.Finite := Set.finite_range _
  have hmem : ∀ z : Sp (ResidueField O) ⟶ G', z ≫ p' = 𝟙 _ →
      (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₁ ((z ≫ g') (closedPoint (ResidueField O))) ∈ s'.L → z (closedPoint (ResidueField O)) ∈ F :=
    fun z hz hLz => by
      obtain ⟨a, ha⟩ := VanishingOnOpenSet.mem_F (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) x hsq z hz hLz
      exact ⟨a, by dsimp only; rw [ha]⟩
  have hFoc : ∀ z ∈ F, IsOpen ({z} : Set G') ∧ IsClosed ({z} : Set G') := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨h1, h2, -⟩ := a.2
    have hOg : IsOpen ((g' ≫ cι γ s).base ⁻¹' (gO γ s' V : Set γ.C.M)) :=
      (gO γ s' V).isOpen.preimage (g' ≫ cι γ s).base.hom.continuous
    have : Finite ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p') := hfin
    refine IsolatedRationalPoint.isOpen_and_isClosed_singleton_rationalPoint p' _ hOg ?_ a.up a.up_spec.1 ?_
    · refine (Set.finite_range fun b : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p' => (b.up : Sp (ResidueField O) ⟶ G')).subset ?_
      rintro z ⟨hz1, hz2⟩
      obtain ⟨b, hb⟩ := VanishingOnOpenSet.mem_F (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) x hsq z hz1 (hGL z hz1 hz2)
      exact ⟨b, hb⟩
    · have hr := CutPointsEquivalence.fwd_mem γ s' s V x hxV a.1 h1 h2
      have hm : (a.1 ≫ cι γ s) (closedPoint (ResidueField O)) ∈ Set.range (gO γ s' V).ι.base := hr ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at hm
      have e : g' ((a.up : Sp (ResidueField O) ⟶ G') (closedPoint (ResidueField O))) = a.1 (closedPoint (ResidueField O)) := 
        congrArg (fun f => f.base (closedPoint (ResidueField O))) a.up_spec.2
      show cι γ s (g' ((a.up : Sp (ResidueField O) ⟶ G') (closedPoint (ResidueField O)))) ∈ (gO γ s' V : Set γ.C.M)
      rw [e]
      exact hm
  suffices hd : ((DerivedArrowOver.cartesianArrow i JΨ).act (α'.act (φ''.act v 0) 0) 0 - ρ'.act (φ'.act w 0) 0 : PullbackHypercohomologyAlong JΨ i 0) = 0 from
    sub_eq_zero.mp hd
  refine RestrictionZeroCriterion.det_zero i hJΨ F hF (fun z hz => (hFoc z hz).1) (fun z hz => (hFoc z hz).2) _ ?_ ?_
  · intro U hU
    have hUF : ∀ y : Sp (ResidueField O) ⟶ U.toScheme, y ≫ U.ι ≫ p' = 𝟙 _ →
        (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₁ (((y ≫ U.ι) ≫ g') (closedPoint (ResidueField O))) ∉ s'.L := fun y hy hLy => by
      have hyU : (y ≫ U.ι) (closedPoint (ResidueField O)) ∈ Set.range U.ι.base := ⟨y (closedPoint _), rfl⟩
      rw [Scheme.Opens.range_ι] at hyU
      exact Set.disjoint_left.1 hU hyU (hmem (y ≫ U.ι) (by rw [Category.assoc]; exact hy) hLy)
    have hv1 : VanOn J' (g'.base ⁻¹' {z | (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₂ z ∈ (s.Y : Set A.M) ∧ (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).c₁ z ∉ s'.L}) :=
      res_vanOn_pull hbc.c₁ fun z hz => hzero z hz.1 hz.2
    have hZ1 : IsZero ((derivedEtalePullback Λ U.ι).obj J') := VanishingOnOpenSet.zero_open' p' U _ hv1 fun y hy => by
      refine ⟨?_, hUF y hy⟩
      show γ.c₂ (cι γ s (g' ((y ≫ U.ι) (closedPoint (ResidueField O))))) ∈ (s.Y : Set A.M)
      rw [hc2 (y ≫ U.ι) (by rw [Category.assoc]; exact hy)]
      exact hxY
    have hv2 : VanOn J'' (g''.base ⁻¹' (Set.range (gO γ s' V).ι.base)ᶜ) := res_vanOn_pull hbc''.c₁ heC.2
    have hZ2 : IsZero ((derivedEtalePullback Λ (U.ι ≫ i)).obj J'') := VanishingOnOpenSet.zero_open p' U i _ hv2 fun y hy hm => by
      have hy' : (y ≫ U.ι) ≫ p' = 𝟙 _ := by rw [Category.assoc]; exact hy
      have e : g'' (i ((y ≫ U.ι) (closedPoint (ResidueField O)))) =
          cι γ s (g' ((y ≫ U.ι) (closedPoint (ResidueField O)))) :=
        congrArg (fun f => f.base ((y ≫ U.ι) (closedPoint (ResidueField O)))) hi
      rw [e, Scheme.Opens.range_ι] at hm
      exact hUF y hy (hGL (y ≫ U.ι) hy' hm)
    show (DerivedArrowOver.tr JΨ U.ι i (U.ι ≫ i) rfl).act (_ - _) 0 = 0
    rw [AffineLineCharts.act_sub, sub_eq_zero]
    have e2 : (DerivedArrowOver.tr JΨ U.ι i (U.ι ≫ i) rfl).act (ρ'.act (φ'.act w 0) 0) 0 = 0 := by
      rw [DerivedArrowOver.act_act _ ρ' _ (Category.comp_id U.ι) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp)]
      have h0 := hZ1.eq_of_src ((DerivedArrowOver.tr JΨ U.ι i (U.ι ≫ i) rfl).comp ρ' U.ι 0) 0
      rw [h0]
      exact DerivedArrowOver.zero_act_c3 _ _
    have e1 : (DerivedArrowOver.tr JΨ U.ι i (U.ι ≫ i) rfl).act ((DerivedArrowOver.cartesianArrow i JΨ).act (α'.act (φ''.act v 0) 0) 0) 0 = 0 := by
      rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow i JΨ) α' _ (Category.comp_id i) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp),
        DerivedArrowOver.act_act _ _ _ (rfl : U.ι ≫ i = U.ι ≫ i) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp)]
      have h0 := hZ2.eq_of_src ((DerivedArrowOver.tr JΨ U.ι i (U.ι ≫ i) rfl).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp α' i 0) (U.ι ≫ i) 0) 0
      rw [h0]
      exact DerivedArrowOver.zero_act_c3 _ _
    rw [e1, e2]
  · rintro _ ⟨a, rfl⟩ U hUa
    obtain ⟨h1, h2, -⟩ := a.2
    have hsub : Set.range (a.up : Sp (ResidueField O) ⟶ G').base ⊆ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι, hUa, CutPointsEquivalence.range_pt]
    let a' := IsOpenImmersion.lift U.ι a.up hsub
    have ha' : a' ≫ U.ι = a.up := IsOpenImmersion.lift_fac _ _ _
    have hU' : (U : Set G') ⊆ {(a.up : Sp (ResidueField O) ⟶ G').base (closedPoint (ResidueField O))} := by
      rw [hUa]
    rw [RestrictionZeroCriterion.res_zero_iff]
    apply OpenRationalPointLift.pt_inj p' a.up a.up_spec.1 U hU' a' ha' ((derivedEtalePullback Λ i).obj JΨ)
    rw [AffineLineCharts.act_sub, sub_eq_zero]
    let η := (DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).act (((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0).act
      ((γ.C.eta Λ).act (DerivedArrowOver.id (done Λ γ.C.M)) 0) 0) 0
    have hη : η.comp (DerivedArrowOver.u (a.up ≫ i ≫ g'')) (a.up ≫ i ≫ g'') 0 =
        ((DerivedArrowOver.cartesianArrow a.up ((derivedEtalePullback Λ i).obj JΨ)).comp ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) (a.up ≫ i ≫ g'') 0).comp
          (γ.C.eta Λ) (a.up ≫ i ≫ g'') 0 :=
      ExtensionUnitAtPoint.unit_u ((DerivedArrowOver.cartesianArrow i JΨ).comp ψΨ (i ≫ g'') 0) (γ.C.eta Λ) (a.up ≫ i ≫ g'') rfl
    have eC' := hC hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC heC κC hκC x hx hxV φ' ψ χ hbc
      φ'' ψ'' χ'' hbc'' φΨ ψΨ χΨ hbcΨ i hi hp θC hθC θS hθS ρ' hρ' a η hη
    obtain ⟨e, he⟩ := CutPointsEquivalence.pts_equiv (γ := γ) (s' := s') (s := s) hA V x hx hxV
    have hbb : (e ⟨a.1, h1, h2⟩).1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s := he _
    have hab : (a.up ≫ i) ≫ g'' = (e ⟨a.1, h1, h2⟩).1 ≫ (gO γ s' V).ι := by
      have hu : (a.up : Sp (ResidueField O) ⟶ G') ≫ g' = (a.1 : Sp (ResidueField O) ⟶ cS γ s) := a.up_spec.2
      rw [Category.assoc, hi, ← Category.assoc, hu, hbb]
      rfl
    have eJ := hJ hP hM O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT V eC heC κC hκC x hx hxV φ' ψ χ hbc
      φ'' ψ'' χ'' hbc'' φΨ ψΨ χΨ hbcΨ i hi hp θC hθC θS hθS ρ' hρ' α' hα' (e ⟨a.1, h1, h2⟩).1 a.up hab η hη
    have hp1 : (a.up ≫ i) ≫ p'' = 𝟙 _ := by rw [Category.assoc, hp, a.up_spec.1]
    have hv := hval a ⟨(e ⟨a.1, h1, h2⟩).1, a.up ≫ i, hp1, hab⟩ hbb
    have hch : Classical.choose (⟨a.up ≫ i, hp1, hab⟩ : ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
        a' ≫ g'' = (e ⟨a.1, h1, h2⟩).1 ≫ (gO γ s' V).ι) = a.up ≫ i := by
      have hs := Classical.choose_spec (⟨a.up ≫ i, hp1, hab⟩ : ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧
        a' ≫ g'' = (e ⟨a.1, h1, h2⟩).1 ≫ (gO γ s' V).ι)
      exact hbc''.sq.hom_ext (by rw [hs.2, hab]) (by rw [hs.1, hp1])
    rw [VanishingOnOpenSet.frame_act_congr_proof eC ψ'' _ _ _ hch _ hab] at hv
    rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow i JΨ) α' _ (Category.comp_id i) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp),
      DerivedArrowOver.act_act _ _ _ (rfl : a.up ≫ i = a.up ≫ i) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp), eJ,
      ← DerivedArrowOver.act_act η _ _ (Category.id_comp (a.up ≫ i)) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp),
      DerivedArrowOver.act_act _ ρ' _ (Category.comp_id a.up) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp), eC',
      ← DerivedArrowOver.act_act η _ _ (Category.id_comp a.up) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp), hv]
end NearbyCycles
end
end
section
namespace NearbyCycles
namespace SheafWeightComparison
theorem cmpWc (Λ : Type) [CommRing Λ] (l : ℕ) : WeightComparisonStatements.ClassesAgreeOnCutFibre Λ l :=
  cmpWc_of Λ l (FibreTransportCut.cutEta Λ l) (ExtensionUnitAtPoint.pullbackEqFrobeniusAtPoint_holds Λ l)
theorem fibreTrace_comparison_holds (Λ : Type) [CommRing Λ] (l : ℕ) : FibreTransportAtPoint.SheafCutArrowComparison Λ l :=
  FibreTransportAtPoint.sheafCutArrowComparison_of Λ l (cmpWc Λ l) (CutFibreSurjection.cmpWd Λ l) (FibreTransportAtPoint.trNat Λ) (FibreTransportAtPoint.trEx Λ)
end SheafWeightComparison
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k]
include k
theorem weights_eq_lift_counts : WtL Λ l :=
  wtL_of_genericFibreWeightsAgree Λ l k (pcApi Λ) (mdApi Λ l) (opDefM Λ l) (genericFibreWeightsAgree_of_modelProperties Λ l (mdApi Λ l) (opDefM Λ l))
theorem limitOperatorReducedCountTwo_of_classesAgree (hW : WeightComparisonStatements.ClassesAgreeOnCutFibre Λ l) : LimitOperatorReducedCountVariant Λ l :=
  have hS : PushforwardFibreFunctions Λ l := rlStk Λ l (pcApi Λ) (mdApi Λ l) (rlShf (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l))
  have hFr : LimitPieceFrameCartesian Λ l := limitPieceFrameCartesian_of_modelProperties (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l)
  limitOperatorReducedCountVariant_of (Λ := Λ) (l := l)
    (rlGcr_of_fibreFrameComparison (Λ := Λ) (l := l)
      (fibreFrameComparison_of_W Λ l (FibreTransportAtPoint.sheafCutArrowComparison_of Λ l hW (CutFibreSurjection.cmpWd Λ l) (FibreTransportAtPoint.trNat Λ) (FibreTransportAtPoint.trEx Λ)) (FibreTransportAtPoint.trNat Λ))
      (weights_eq_lift_counts Λ l k) (gcExM Λ l) hS (opDefM Λ l) (mdApi Λ l) (pcApi Λ))
    (rlComp_of_compWt (Λ := Λ) (l := l) (k := k) (pcApi Λ) (mdApi Λ l) (CompositeWeightCoherence.compWt_of_modelProperties (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l)))
    (rlLin Λ l (mdApi Λ l) (pcApi Λ))
    (realisationZeroWeights_main (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l) hS (pointwiseVanishingCriterion_of Λ l (pcApi Λ) hFr hS))
    (rlInv_of_leaves (Λ := Λ) (l := l) (pcApi Λ) (opLinM Λ l) (opZeroM Λ l) (mdApi Λ l) (opDefM Λ l) hFr
      (PiecePullbackPushforward.restrictedPullbackIsPush_proof Λ l) (extY_holds Λ l))
end NearbyCycles
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
theorem limit_piece_operator_reduced_count (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : LimitOperatorReducedCountVariant Λ l := limitOperatorReducedCountTwo_of_classesAgree Λ l k (SheafWeightComparison.cmpWc Λ l)
end NearbyCycles
end

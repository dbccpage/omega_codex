import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.WeightsUnderBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.ProjectiveCompactification
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ExtensionByZeroSections
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem exists_extensionByZero_triangle {j : X ⟶ Y} [IsOpenImmersion j] {J : D Λ Y} {e : DerivedArrowOver j 0 (done Λ X) J} (he : e.IsExt0) :
    ∃ (R : D Λ Y) (T : Tri J (done Λ Y) R), VanOn R (Set.range j) ∧
      (DerivedArrowOver.u j).comp T.a (j ≫ 𝟙 Y) 0 rfl = (DerivedArrowOver.id (done Λ X)).comp e (j ≫ 𝟙 Y) 0 (by simp) := by
  have sq : IsPullback j (𝟙 X) (𝟙 Y) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have hc : (DerivedArrowOver.u (Λ := Λ) j).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨a, ha, -⟩ := he.bij sq (DerivedArrowOver.u j) hc 0 (DerivedArrowOver.id (done Λ X))
  have ha0 := ha
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j (done Λ Y)).bij (𝟙 X) j (by simp) 0 0 (by simp) (done Λ X)).2 (DerivedArrowOver.u j)
  have hγ' : γ.comp (DerivedArrowOver.cartesianArrow j (done Λ Y)) j 0 = DerivedArrowOver.u j := hγ
  have hγc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := j) (k := 0) (by simp) (by simp) (by rw [hγ']; exact hc)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← hγ', DerivedArrowOver.comp_assoc (ef := j) (fg := j) (efg := j ≫ 𝟙 Y) (a := 0) (b := 0) (c := 0) _ _ _
    (by simp) (by simp) rfl (by simp) (by simp) (by simp)] at ha
  have h1 : (γ.comp ((DerivedArrowOver.cartesianArrow j (done Λ Y)).comp a j 0) (j ≫ 𝟙 Y) 0).IsCartesianOfDegree := by
    rw [ha]; exact (DerivedArrowOver.id_isCartesianOfDegree _).comp he.1 _ _
  have ha' : ((DerivedArrowOver.cartesianArrow j (done Λ Y)).comp a j 0).IsCartesianOfDegree := hγc.of_comp_left' (by simp) h1
  obtain ⟨R, T, hT⟩ := Tri.exists_cone a
  refine ⟨R, T, ?_, by rw [hT]; exact ha0⟩
  obtain ⟨T', hA⟩ := Tri.exists_pull (T' := T) j (DerivedArrowOver.cartesianArrow j J) (DerivedArrowOver.cartesianArrow j (done Λ Y)) (DerivedArrowOver.cartesianArrow j R)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h2 : (T'.a.comp (DerivedArrowOver.cartesianArrow j J) j 0).IsCartesianOfDegree := by rw [hA.a, hT]; exact ha'
  have h3 : T'.a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := j) (k := 0) (by simp) (by simp) h2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact vanOn_of_open ((Tri.isCartesianOfDegree_a_iff T').1 h3)

theorem a_inj {J R : D Λ Y} (T : Tri J (done Λ Y) R) [R.IsGE 0] (c : EtaleHypercohomology J 0) (h : T.a.act c 0 = 0) : c = 0 := by
  rw [DerivedArrowOver.act_id_map _ _ (by simp)] at h
  obtain ⟨y, hy⟩ := T.ex₁ (-1) 0 (by omega) _ c h
  rw [← hy, cohomology_eq_zero_of_isGE R 0 (-1) (by omega) y]
  simp

theorem lc_van {J R : D Λ Y} (T : Tri J (done Λ Y) R) {S : Set Y} (hJ : VanOn J Sᶜ) (c : EtaleHypercohomology J 0) (y : Y)
    (hy : y ∉ S) : lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) y = 0 := by
  obtain ⟨x, rfl, -⟩ := exists_small y
  have h1 := lcEquiv_act x.x (ModuleCat.of Λ Λ) (T.a.act c 0) (IsLocalRing.closedPoint x.Ω)
  rw [DerivedArrowOver.act_act (ef := x.x) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp)] at h1
  have h2 : (DerivedArrowOver.cst x.x (ModuleCat.of Λ Λ)).comp T.a x.x 0 = 0 := (hJ x hy).eq_of_src _ _
  rw [h2, DerivedArrowOver.zero_act _ (by simp), map_zero] at h1
  exact h1.symm

theorem lc_at {V : SmallScheme₂} (ι : V ⟶ Y) {J R : D Λ Y} (T : Tri J (done Λ Y) R)
    (β : DerivedArrowOver (𝟙 V) 0 (done Λ V) ((derivedEtalePullback Λ ι).obj J))
    (hβ : β.comp (DerivedArrowOver.cartesianArrow ι J) ι 0 = (DerivedArrowOver.u ι).comp T.a ι 0) (c : EtaleHypercohomology J 0) (v : V) :
    lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) (ι v) =
      lcEquiv V (ModuleCat.of Λ Λ) (β.act ((DerivedArrowOver.cartesianArrow ι J).act c 0) 0) v := by
  rw [← lcEquiv_act ι (ModuleCat.of Λ Λ) (T.a.act c 0) v]
  congr 1
  rw [DerivedArrowOver.act_act (ef := ι) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp),
    DerivedArrowOver.act_act (ef := ι) (d := 0) β (DerivedArrowOver.cartesianArrow ι J) c (by simp) (by simp) (by simp) (by simp), hβ]

end ExtensionByZeroSections
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace LocallyConstantUnit
open ExtensionByZeroSections
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}

theorem exists_beta {V : SmallScheme₂} (ι : V ⟶ Y) {J R : D Λ Y} (T : Tri J (done Λ Y) R) :
    ∃ β : DerivedArrowOver (𝟙 V) 0 (done Λ V) ((derivedEtalePullback Λ ι).obj J), β.comp (DerivedArrowOver.cartesianArrow ι J) ι 0 = (DerivedArrowOver.u ι).comp T.a ι 0 :=
  ((DerivedArrowOver.cart_isCartesianOfDegree ι J).bij (𝟙 V) ι (by simp) 0 0 (by simp) (done Λ V)).2 _

theorem lc_one {J R : D Λ Y} (T : Tri J (done Λ Y) R) {S : Set Y} (hR : VanOn R S) (U : Set Y) (hU : IsClopen U)
    (hUS : U ⊆ S) : ∃ c : EtaleHypercohomology J 0, (∀ y ∈ U, lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) y = 1) ∧
      ∀ y, y ∉ U → lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) y = 0 := by
  classical
  let O : Bool → Y.Opens := fun b => if b then ⟨U, hU.isOpen⟩ else ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  have hO : ∀ b, Set.range (O b).ι = if b then U else Uᶜ := fun b => by
    rw [Scheme.Opens.range_ι]; cases b <;> rfl
  have cov : ∀ y, ∃! b, y ∈ Set.range (O b).ι := fun y => by
    by_cases hy : y ∈ U
    · refine ⟨true, by show y ∈ Set.range (O true).ι; rw [hO]; exact hy, fun b hb => ?_⟩
      cases b
      · rw [hO] at hb; exact absurd hy hb
      · rfl
    · refine ⟨false, by show y ∈ Set.range (O false).ι; rw [hO]; exact hy, fun b hb => ?_⟩
      cases b
      · rfl
      · rw [hO] at hb; exact absurd hb hy
  obtain ⟨T', hA⟩ := Tri.exists_pull (T' := T) (O true).ι (DerivedArrowOver.cartesianArrow (O true).ι J) (DerivedArrowOver.u (O true).ι)
    (DerivedArrowOver.cartesianArrow (O true).ι R) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hz : IsZero ((derivedEtalePullback Λ (O true).ι).obj R) := by
    refine isZero_of_small _ fun x _ => VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (O true).ι R) hR x ?_
    show (O true).ι x.pt ∈ S
    apply hUS
    have : (O true).ι x.pt ∈ Set.range (O true).ι := ⟨_, rfl⟩
    rw [hO] at this; exact this
  have hac : T'.a.IsCartesianOfDegree := (Tri.isCartesianOfDegree_a_iff T').2 hz
  obtain ⟨cU, hcU⟩ := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 hac).acyc 0 0 (by simp)).2 (DerivedArrowOver.id (done Λ (O true).toScheme))
  let F : ∀ b, EtaleHypercohomology ((derivedEtalePullback Λ (O b).ι).obj J) 0 := fun b => match b with
    | true => cU
    | false => 0
  obtain ⟨c, hc⟩ := (HH_disjoint_union_bijective (fun b => (O b).ι) cov J 0).2 F
  refine ⟨c, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨v, rfl⟩ : y ∈ Set.range (O true).ι := by rw [hO]; exact hy
    have hcb := congrFun hc true
    rw [lc_at _ T T'.a hA.a c v]
    simp only at hcb
    rw [hcb]
    show lcEquiv _ _ (T'.a.act cU 0) v = 1
    simp only at hcU
    rw [hcU, lcEquiv_id]
  · obtain ⟨v, rfl⟩ : y ∈ Set.range (O false).ι := by rw [hO]; exact hy
    have hcb := congrFun hc false
    obtain ⟨β, hβ⟩ := exists_beta (O false).ι T
    rw [lc_at _ T β hβ c v]
    simp only at hcb
    rw [hcb]
    show lcEquiv _ _ ((DerivedArrowOver.actLinearMap β 0 0) 0) v = 0
    rw [map_zero, map_zero]; rfl

end LocallyConstantUnit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FibreValueBasis
open ExtensionByZeroSections LocallyConstantUnit
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}

def fv {J R : D Λ Y} (T : Tri J (done Λ Y) R) (y : Y) : EtaleHypercohomology J 0 →ₗ[Λ] Λ :=
  (LocallyConstant.evalₗ Λ y) ∘ₗ (lcEquiv Y (ModuleCat.of Λ Λ)).toLinearMap ∘ₗ (DerivedArrowOver.actLinearMap T.a 0 0)

theorem sectionValueAtPoint_apply {J R : D Λ Y} (T : Tri J (done Λ Y) R) (y : Y) (c : EtaleHypercohomology J 0) :
    fv T y c = lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) y := rfl

theorem sep {ι : Type} (pt : ι → Y) (s : Finset ι) (i : ι) (U0 : Set Y) (h0 : IsClopen U0) (hi : pt i ∈ U0)
    (h : ∀ i' ∈ s, ∃ W : Set Y, IsClopen W ∧ pt i ∈ W ∧ pt i' ∉ W) :
    ∃ U : Set Y, IsClopen U ∧ U ⊆ U0 ∧ pt i ∈ U ∧ ∀ i' ∈ s, pt i' ∉ U := by
  choose! W hW1 hW2 hW3 using h
  refine ⟨U0 ∩ ⋂ i' ∈ s, W i', h0.inter (isClopen_biInter_finset hW1), Set.inter_subset_left,
    ⟨hi, Set.mem_iInter₂.2 fun i' hi' => hW2 i' hi'⟩, fun i' hi' hU => hW3 i' hi' ?_⟩
  exact Set.mem_iInter₂.1 hU.2 i' hi'

theorem basis {J R : D Λ Y} (T : Tri J (done Λ Y) R) [R.IsGE 0] {S : Set Y} (hR : VanOn R S) (hJ : VanOn J Sᶜ)
    {ι : Type} [Finite ι] [DecidableEq ι] (pt : ι → Y) (hpt : ∀ y, ∃ i, ∀ U : Set Y, IsClopen U → (y ∈ U ↔ pt i ∈ U)) :
    ∃ (s : Finset ι) (c : ι → EtaleHypercohomology J 0), (∀ i ∈ s, ∀ i' ∈ s, fv T (pt i') (c i) = if i' = i then 1 else 0) ∧
      (∀ i ∈ s, pt i ∈ S) ∧ (∀ i ∈ s, ∀ i' ∈ s, pt i = pt i' → i = i') ∧
      ∀ d : EtaleHypercohomology J 0, d = ∑ i ∈ s, fv T (pt i) d • c i := by
  classical
  have := Fintype.ofFinite ι
  let E : Setoid ι := ⟨fun i i' => ∀ U : Set Y, IsClopen U → (pt i ∈ U ↔ pt i' ∈ U),
    ⟨fun _ _ _ => Iff.rfl, fun h U hU => (h U hU).symm, fun h h' U hU => (h U hU).trans (h' U hU)⟩⟩
  let good : ι → Prop := fun i => ∃ U : Set Y, IsClopen U ∧ U ⊆ S ∧ pt i ∈ U
  let s : Finset ι := Finset.univ.filter fun i => good i ∧ (Quotient.mk E i).out = i
  have hsE : ∀ i ∈ s, ∀ i' ∈ s, E.r i i' → i = i' := by
    intro i hi i' hi' h
    have e : Quotient.mk E i = Quotient.mk E i' := Quotient.sound h
    rw [← (Finset.mem_filter.1 hi).2.2, ← (Finset.mem_filter.1 hi').2.2, e]
  have hU : ∀ i ∈ s, ∃ U : Set Y, IsClopen U ∧ U ⊆ S ∧ pt i ∈ U ∧ ∀ i' ∈ s.erase i, pt i' ∉ U := by
    intro i hi
    obtain ⟨U0, h0, h0S, hi0⟩ := (Finset.mem_filter.1 hi).2.1
    obtain ⟨U, hU1, hU2, hU3, hU4⟩ := sep pt (s.erase i) i U0 h0 hi0 (fun i' hi' => by
      obtain ⟨hne, hi's⟩ := Finset.mem_erase.1 hi'
      have hn : ¬ E.r i i' := fun h => hne (hsE i hi i' hi's h).symm
      have hn' : ¬ ∀ U : Set Y, IsClopen U → (pt i ∈ U ↔ pt i' ∈ U) := hn
      push Not at hn'
      obtain ⟨V, hV, hV'⟩ := hn'
      rcases hV' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨V, hV, h1, h2⟩
      · exact ⟨Vᶜ, hV.compl, h1, fun h => h h2⟩)
    exact ⟨U, hU1, hU2.trans h0S, hU3, hU4⟩
  choose! Ui hUi1 hUi2 hUi3 hUi4 using hU
  have hc : ∀ i, ∃ c : EtaleHypercohomology J 0, i ∈ s → (∀ y ∈ Ui i, fv T y c = 1) ∧ ∀ y, y ∉ Ui i → fv T y c = 0 := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨c, h1, h2⟩ := lc_one T hR (Ui i) (hUi1 i h) (hUi2 i h)
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hδ : ∀ i ∈ s, ∀ i' ∈ s, fv T (pt i') (c i) = if i' = i then 1 else 0 := by
    intro i hi i' hi'
    split_ifs with h
    · rw [h]; exact (hc i hi).1 _ (hUi3 i hi)
    · exact (hc i hi).2 _ (hUi4 i hi i' (Finset.mem_erase.2 ⟨h, hi'⟩))
  refine ⟨s, c, hδ, fun i hi => hUi2 i hi (hUi3 i hi), fun i hi i' hi' h => hsE i hi i' hi' (fun U _ => by rw [h]), ?_⟩
  intro d
  set d' := d - ∑ i ∈ s, fv T (pt i) d • c i with hd'
  suffices h : d' = 0 from sub_eq_zero.1 h
  have hs0 : ∀ i ∈ s, fv T (pt i) d' = 0 := by
    intro i hi
    rw [hd', map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i, hδ i hi i hi, if_pos rfl, mul_one, sub_self]
    · intro i' hi' hne
      rw [hδ i' hi' i hi, if_neg (Ne.symm hne), mul_zero]
    · intro h; exact absurd hi h
  have hloc : IsLocallyConstant (fun y => fv T y d') := (lcEquiv Y _ (T.a.act d' 0)).isLocallyConstant
  have hall : ∀ y, fv T y d' = 0 := by
    intro y
    obtain ⟨i, hi⟩ := hpt y
    have e1 : fv T y d' = fv T (pt i) d' := ((hi _ (hloc.isClopen_fiber (fv T y d'))).1 rfl).symm
    rw [e1]
    by_contra hne
    have hgood : good i := ⟨{y | fv T y d' = 0}ᶜ, (hloc.isClopen_fiber 0).compl,
      fun y hy => by_contra fun hyS => hy (lc_van T hJ d' y hyS), hne⟩
    let r := (Quotient.mk E i).out
    have hr : E.r r i := Quotient.mk_out i
    have hrs : r ∈ s := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · obtain ⟨U, h1, h2, h3⟩ := hgood
        exact ⟨U, h1, h2, (hr U h1).2 h3⟩
      · show (Quotient.mk E r).out = r
        rw [Quotient.sound hr]
    have e2 : fv T (pt r) d' = fv T (pt i) d' := (hr _ (hloc.isClopen_fiber (fv T (pt i) d'))).2 rfl
    exact hne (e2 ▸ hs0 r hrs)
  apply a_inj T
  apply (lcEquiv Y (ModuleCat.of Λ Λ)).injective
  rw [map_zero]
  ext y
  exact hall y

end FibreValueBasis
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FrameEvaluationEquality
open ExtensionByZeroSections FibreValueBasis
variable {Λ : Type} [CommRing Λ]

theorem pt_eq {Ω : Type} [Field Ω] (c : EtaleHypercohomology (done Λ (Sp Ω)) 0) :
    c = lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) c (IsLocalRing.closedPoint Ω) • DerivedArrowOver.id (done Λ (Sp Ω)) := by
  apply (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ)).injective
  rw [map_smul]
  ext y
  have hy : y = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  rw [LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id, hy, smul_eq_mul, mul_one]

theorem frS_eq_u_comp {G Γ G1 W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {R : D Λ G}
    (T : Tri JG (done Λ G) R)
    (hTe : (DerivedArrowOver.u jΓ).comp T.a (jΓ ≫ 𝟙 G) 0 rfl = (DerivedArrowOver.id (done Λ Γ)).comp eG (jΓ ≫ 𝟙 G) 0 (by simp))
    {g1 : G1 ⟶ G} {J1 R1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) (T1 : Tri J1 (done Λ G1) R1)
    (hA : T1.a.comp ψ1 g1 0 (by simp) = (DerivedArrowOver.u g1).comp T.a g1 0 (by simp))
    (a : W ⟶ Γ) (z : W ⟶ G1) (h : z ≫ g1 = a ≫ jΓ) :
    frS eG ψ1 a z h = (DerivedArrowOver.u z).comp T1.a z 0 (by simp) := by
  refine (ExtensionByZeroFrames.extensionFrame_unique eG hψ1 a z h _ ?_).symm
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u z) T1.a ψ1 (ef := z) (fg := g1) (efg := a ≫ jΓ) (a := 0) (b := 0) (c := 0) (by simp)
    (by simp) h (by simp) (by simp) (by simp), hA,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u z) (DerivedArrowOver.u g1) T.a (ef := a ≫ jΓ) (fg := g1) (efg := a ≫ jΓ) (a := 0) (b := 0) (c := 0) h
    (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.cst_comp _ h,
    ← DerivedArrowOver.cst_comp (f := a) (g := jΓ) _ rfl,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (DerivedArrowOver.u jΓ) T.a (ef := a ≫ jΓ) (fg := jΓ ≫ 𝟙 G) (efg := a ≫ jΓ) (a := 0) (b := 0) (c := 0)
    rfl rfl (by simp) (by simp) (by simp) (by simp), hTe,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (DerivedArrowOver.id (done Λ Γ)) eG (ef := a) (fg := jΓ ≫ 𝟙 G) (efg := a ≫ jΓ) (a := 0) (b := 0)
    (c := 0) (by simp) (by simp) rfl (by simp) (by simp) (by simp), DerivedArrowOver.comp_id]

theorem ev_eq {G Γ G1 : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {R : D Λ G}
    (T : Tri JG (done Λ G) R)
    (hTe : (DerivedArrowOver.u jΓ).comp T.a (jΓ ≫ 𝟙 G) 0 rfl = (DerivedArrowOver.id (done Λ Γ)).comp eG (jΓ ≫ 𝟙 G) 0 (by simp))
    {g1 : G1 ⟶ G} {J1 R1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) (T1 : Tri J1 (done Λ G1) R1)
    (hA : T1.a.comp ψ1 g1 0 (by simp) = (DerivedArrowOver.u g1).comp T.a g1 0 (by simp)) {Ω : Type} [Field Ω]
    (a : Sp Ω ⟶ Γ) (z : Sp Ω ⟶ G1) (h : z ≫ g1 = a ≫ jΓ) (v : EtaleHypercohomology J1 0) :
    (frS eG ψ1 a z h).act v 0 = fv T1 (z (IsLocalRing.closedPoint Ω)) v • DerivedArrowOver.id (done Λ (Sp Ω)) := by
  rw [frS_eq_u_comp eG T hTe hψ1 T1 hA a z h,
    ← DerivedArrowOver.act_act (DerivedArrowOver.u z) T1.a v (ef := z) (a := 0) (b := 0) (d := 0) (by simp) (by simp) (by simp) (by simp),
    pt_eq ((DerivedArrowOver.u z).act (T1.a.act v 0) 0)]
  congr 1
  exact lcEquiv_act z (ModuleCat.of Λ Λ) (T1.a.act v 0) (IsLocalRing.closedPoint Ω)

end FrameEvaluationEquality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open ExtensionByZeroSections FibreValueBasis FrameEvaluationEquality

theorem wtEx_holds (Λ : Type) [CommRing Λ] : WtEx Λ := by
  intro S G Γ _ p _ pb jΓ _ JG eG hG P φ hφ K u Ω _ _ x ε
  classical
  obtain ⟨R, T, hR, hTe⟩ := exists_extensionByZero_triangle hG
  have : R.IsGE 0 := T.triangle_third_isGE_zero_of_vanOn _ hG.2 hR
  have sq := IsPullback.of_hasPullback p x
  obtain ⟨φ1, hb1⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) (DerivedArrowOver.cartesianArrow x P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have sq0 : IsPullback (𝟙 G) p p (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hφ1 : φ1.IsPush := pb p (𝟙 G) (𝟙 S) sq0 x φ1 φ _ _ hb1 (ProperBaseChangeSpecialization.bounded_of_isExtensionByZero hG) hφ
  obtain ⟨τ1, hτ1⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x P).bij (𝟙 _) x (by simp) 0 0 (by simp) (done Λ (Sp Ω))).2 (ε.comp u x 0)
  obtain ⟨T1, hA1⟩ := Tri.exists_pull (T' := T) (pullback.fst p x) (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG)
    (DerivedArrowOver.u (pullback.fst p x)) (DerivedArrowOver.cartesianArrow (pullback.fst p x) R) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have : ((derivedEtalePullback Λ (pullback.fst p x)).obj R).IsGE 0 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree _ R) 0 0 (add_zero _)
  have hR1 : VanOn ((derivedEtalePullback Λ (pullback.fst p x)).obj R) (pullback.fst p x ⁻¹' Set.range jΓ) :=
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) hR
  have hJ1 : VanOn ((derivedEtalePullback Λ (pullback.fst p x)).obj JG) (pullback.fst p x ⁻¹' Set.range jΓ)ᶜ :=
    VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree _ _) hG.2
  have : TopologicalSpace.NoetherianSpace ↥(show SmallScheme₂ from pullback p x) := by
    have : IsLocallyNoetherian (pullback p x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p x)
    have : CompactSpace ↥(show SmallScheme₂ from pullback p x) := (IsQuasiCompactSeparated.of_hom (pullback.snd p x)).qc
    have : IsNoetherian (pullback p x) := {}
    infer_instance
  obtain ⟨ι, _, z, hz, hcl⟩ := ClopenClassRepresentatives.fin_pts (pullback.snd p x)
  obtain ⟨s, c, hδ, hS, hinj, hdec⟩ := basis T1 hR1 hJ1 (fun i => z i (IsLocalRing.closedPoint Ω)) hcl
  have hsub : ∀ i : s, Set.range (z i ≫ pullback.fst p x) ⊆ Set.range jΓ := by
    rintro i _ ⟨y, rfl⟩
    have hy : y = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    subst hy
    exact hS i i.2
  let a : s → (Sp Ω ⟶ Γ) := fun i => IsOpenImmersion.lift jΓ (z i ≫ pullback.fst p x) (hsub i)
  have ha : ∀ i : s, a i ≫ jΓ = z i ≫ pullback.fst p x := fun i => IsOpenImmersion.lift_fac _ _ _
  have hsurj : ∀ i, ∃ w' : EtaleHypercohomology ((derivedEtalePullback Λ x).obj P) 0, φ1.act w' 0 = c i := fun i => (hφ1.acyc 0 0 (by simp)).2 (c i)
  choose wt hwt using hsurj
  let M : s → Λ := fun i => lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (τ1.act (wt i) 0) (IsLocalRing.closedPoint Ω)
  let m : (Sp Ω ⟶ Γ) → Λ := fun b => ∑ i : s, if b = a i then M i else 0
  have ainj : ∀ i i' : s, a i = a i' → i = i' := by
    intro i i' h
    have e : z i = z i' := ExtensionByZeroFrames.sec_unique sq (z i) (z i') (by rw [hz, hz]) (by rw [← ha, ← ha, h])
    exact Subtype.ext (hinj i i.2 i' i'.2 (by rw [e]))
  have hm : ∀ i : s, m (a i) = M i := by
    intro i
    simp only [m]
    rw [Finset.sum_eq_single i (fun i' _ hne => if_neg (fun h => hne (ainj _ _ h).symm)) (by simp), if_pos rfl]
  refine ⟨m, ExtensionByZeroFrames.isWeight_of_one_baseChange hb1 hτ1 fun w => ?_⟩
  have hw : w = ∑ i : s, fv T1 (z i (IsLocalRing.closedPoint Ω)) (φ1.act w 0) • wt i := by
    apply (hφ1.acyc 0 0 (by simp)).1
    change φ1.act w 0 = DerivedArrowOver.actLinearMap φ1 0 0 (add_zero 0) (∑ i : s, fv T1 (z i (IsLocalRing.closedPoint Ω)) (φ1.act w 0) • wt i)
    rw [map_sum]
    simp only [map_smul]
    change φ1.act w 0 = ∑ i : s, fv T1 (z i (IsLocalRing.closedPoint Ω)) (φ1.act w 0) • φ1.act (wt i) 0
    simp only [hwt]
    conv_lhs => rw [hdec (φ1.act w 0)]
    exact (Finset.sum_coe_sort s (fun i => fv T1 (z i (IsLocalRing.closedPoint Ω)) (φ1.act w 0) • c i)).symm
  have lhs : τ1.act w 0 = ∑ i : s, fv T1 (z i (IsLocalRing.closedPoint Ω)) (φ1.act w 0) •
      (M i • DerivedArrowOver.id (done Λ (Sp Ω))) := by
    conv_lhs => rw [hw]
    change DerivedArrowOver.actLinearMap τ1 0 0 (add_zero 0) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    exact pt_eq _
  rw [lhs]
  let e : s → {b : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ pullback p x, a' ≫ pullback.snd p x = 𝟙 _ ∧
      a' ≫ pullback.fst p x = b ≫ jΓ} := fun i => ⟨a i, z i, hz i, (ha i).symm⟩
  have einj : Function.Injective e := fun i i' h => ainj i i' (congrArg Subtype.val h)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image e) ?_]
  · rw [Finset.sum_image (fun i _ i' _ h => einj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := Classical.choose_spec (e i).2
    show _ = m (a i) • (frS eG (DerivedArrowOver.cartesianArrow (pullback.fst p x) JG) (a i) (Classical.choose (e i).2) hc.2).act
      (φ1.act w 0) 0
    rw [hm i, ExtensionByZeroFrames.extensionFrame_act_congr eG _ (a i) (ExtensionByZeroFrames.sec_unique sq _ (z i) (by rw [hc.1, hz]) (by rw [hc.2, ha]))
      hc.2 (ha i).symm, ev_eq eG T hTe (DerivedArrowOver.cart_isCartesianOfDegree _ _) T1 hA1.a (a i) (z i) (ha i).symm, smul_smul, smul_smul,
      mul_comm]
  · intro b hb
    rw [Function.mem_support] at hb
    by_contra hn
    apply hb
    have h0 : m b.1 = 0 := Finset.sum_eq_zero fun i _ =>
      if_neg fun h => hn (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext h.symm⟩))
    show m b.1 • _ = 0
    rw [h0, zero_smul]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ArrowsOffRange

variable {Λ : Type} [CommRing Λ]

theorem range_out {κ : Type} [Field κ] {E E₂ Eb₂ : SmallScheme₂} (o : E ⟶ E₂) [IsOpenImmersion o] (i₂ : E₂ ⟶ Eb₂)
    [IsOpenImmersion i₂] (y : Sp κ ⟶ E₂) (hne : ∀ e : Sp κ ⟶ E, e ≫ o ≠ y) :
    Set.range (y ≫ i₂) ⊆ (Set.range (o ≫ i₂))ᶜ := by
  rintro _ ⟨t, rfl⟩ ht
  have H : Set.range (y ≫ i₂).base ⊆ Set.range (o ≫ i₂).base := by
    rintro _ ⟨t', rfl⟩
    rw [Subsingleton.elim t' t]
    exact ht
  refine hne (IsOpenImmersion.lift (o ≫ i₂) (y ≫ i₂) H) ?_
  refine (cancel_mono i₂).1 ?_
  rw [Category.assoc]
  exact IsOpenImmersion.lift_fac _ _ _

theorem eq_zero_of_point_outside {κ : Type} [Field κ] {E E₂ Eb₂ : SmallScheme₂} (o : E ⟶ E₂) [IsOpenImmersion o] (i₂ : E₂ ⟶ Eb₂)
    [IsOpenImmersion i₂] {jE : E ⟶ Eb₂} (hm : jE = o ≫ i₂) {JE' : D Λ Eb₂} (e' : DerivedArrowOver jE 0 (done Λ E) JE')
    (he' : e'.IsExt0) (y : Sp κ ⟶ E₂) (hne : ∀ e : Sp κ ⟶ E, e ≫ o ≠ y) {m : ℤ} {K : D Λ (Sp κ)}
    (a : DerivedArrowOver (y ≫ i₂) m K JE') : a = 0 := by
  refine PushforwardActionBijective.hom_eq_zero_of_vanishes_on_range a fun z hz => he'.2 z ?_
  rw [hm]
  exact range_out o i₂ y hne hz

end ArrowsOffRange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightedTraceVanishing

variable {Λ : Type} [CommRing Λ]

theorem wt_h0 {κ : Type} [Field κ] {X V E E₂ Eb₂ : SmallScheme₂} {j : V ⟶ X} {r : E₂ ⟶ V} (o : E ⟶ E₂)
    [IsOpenImmersion o] (i₂ : E₂ ⟶ Eb₂) [IsOpenImmersion i₂] {pb₂ : Eb₂ ⟶ X} (hw₂ : i₂ ≫ pb₂ = r ≫ j)
    {jE : E ⟶ Eb₂} (hm : jE = o ≫ i₂) {J₂ JE' : D Λ Eb₂} {JU P : D Λ X} {P₀ : D Λ V}
    (e₂ : DerivedArrowOver i₂ 0 (done Λ E₂) J₂) (e' : DerivedArrowOver jE 0 (done Λ E) JE') (he' : e'.IsExt0) (φ₂ : DerivedArrowOver pb₂ 0 J₂ JU)
    (φ₀ : DerivedArrowOver r 0 (done Λ E₂) P₀) (β : DerivedArrowOver j 0 P₀ JU)
    (hc₁ : e₂.comp φ₂ (i₂ ≫ pb₂) 0 = φ₀.comp β (i₂ ≫ pb₂) 0 (by rw [hw₂]))
    (κ₂ : DerivedArrowOver (𝟙 Eb₂) 0 J₂ JE') (M : DerivedArrowOver pb₂ 0 JE' P) (ν : DerivedArrowOver (𝟙 X) 0 JU P)
    (hν : φ₂.comp ν pb₂ 0 = κ₂.comp M pb₂ 0) (x : Sp κ ⟶ V) (y : Sp κ ⟶ E₂) (hy : y ≫ r = x)
    (hne : ∀ e : Sp κ ⟶ E, e ≫ o ≠ y) :
    (DerivedArrowOver.u y).comp ((φ₀.comp β (r ≫ j) 0).comp ν (r ≫ j) 0) (x ≫ j) 0 (by rw [← Category.assoc, hy]) = 0 := by
  have hyx : y ≫ i₂ ≫ pb₂ = x ≫ j := by rw [hw₂, ← Category.assoc, hy]
  rw [← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u y) (φ₀.comp β (r ≫ j) 0) ν (ef := x ≫ j) (by rw [← Category.assoc, hy])
      (Category.comp_id _) (Category.comp_id _) (by rw [← Category.assoc, hy]),
    ← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u y) φ₀ β (ef := x) hy rfl rfl (by rw [← Category.assoc, hy]),
    PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u y) φ₀ β (fg := i₂ ≫ pb₂) hy (by rw [hw₂]) rfl hyx, ← hc₁,
    ← PushforwardActionBijective.comp_assoc_degree_zero (DerivedArrowOver.u y) e₂ φ₂ (ef := y ≫ i₂) rfl rfl (by simp only [Category.assoc, hyx]) hyx,
    PushforwardActionBijective.comp_assoc_degree_zero ((DerivedArrowOver.u y).comp e₂ (y ≫ i₂) 0) φ₂ ν (fg := pb₂) (by simp only [Category.assoc, hyx]) (Category.comp_id _)
      (Category.comp_id _) (by simp only [Category.assoc, hyx]), hν,
    ← PushforwardActionBijective.comp_assoc_degree_zero ((DerivedArrowOver.u y).comp e₂ (y ≫ i₂) 0) κ₂ M (ef := y ≫ i₂) (Category.comp_id _) (Category.id_comp _)
      (by simp only [Category.assoc, hyx]) (by simp only [Category.assoc, hyx]),
    ArrowsOffRange.eq_zero_of_point_outside o i₂ hm e' he' y hne (((DerivedArrowOver.u y).comp e₂ (y ≫ i₂) 0).comp κ₂ (y ≫ i₂) 0), DerivedArrowOver.zero_comp]

end WeightedTraceVanishing
end NearbyCycles
end
end

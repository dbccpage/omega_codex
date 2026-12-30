import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.LevelHeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.FieldExtensionPoints
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open IwahoriModel.SG (InfiniteLevelPoint Rel)
open UnitaryVanishing (AllPlacesAboveLSetting ModuliLinkedSystem)

theorem specMap_geometric_generic_eq (c : IsogenyCorrespondence.Cy) : specMapOfRingHom₂ c.sΩ = specMapOfRingHom₂ (algebraMap c.𝒪 c.Ω) ≫ specMapOfRingHom₂ c.r := by
  simp only [specMapOfRingHom₂, IsogenyCorrespondence.Cy.sΩ, CommRingCat.ofHom_comp, Spec.map_comp]; rfl

theorem sΩ_inj (c : IsogenyCorrespondence.Cy) : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj

section pts
variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (W : ModuliLinkedSystem c ν)

def genPt (z : Sp c.Ω ⟶ W.X.C) (hz : z ≫ W.X.toXL₀.f = specMapOfRingHom₂ c.sΩ) : Sp c.Ω ⟶ W.G.X.G :=
  W.G.X.sq.lift (W.sq.lift z (specMapOfRingHom₂ (algebraMap c.𝒪 c.Ω)) (by rw [hz, specMap_geometric_generic_eq])) (𝟙 _)
    (by rw [W.sq.lift_snd, Category.id_comp])

theorem genPt_comp_structureMap (z : Sp c.Ω ⟶ W.X.C) (hz) : genPt W z hz ≫ W.G.X.fG = 𝟙 _ := by
  unfold genPt; exact W.G.X.sq.lift_snd _ _ _

theorem genPt_comp_eq (z : Sp c.Ω ⟶ W.X.C) (hz) : genPt W z hz ≫ W.G.X.g ≫ W.b = z := by
  rw [← Category.assoc, genPt, IsPullback.lift_fst, IsPullback.lift_fst]

theorem f_of (x : Sp c.Ω ⟶ W.G.X.G) (hx : x ≫ W.G.X.fG = 𝟙 _) :
    (x ≫ W.G.X.g ≫ W.b) ≫ W.X.toXL₀.f = specMapOfRingHom₂ c.sΩ := by
  rw [Category.assoc, Category.assoc, W.sq.w, ← Category.assoc W.G.X.g, W.G.X.sq.w, ← Category.assoc,
    ← Category.assoc, hx, Category.id_comp, specMap_geometric_generic_eq]

theorem genPt_eta (x : Sp c.Ω ⟶ W.G.X.G) (hx : x ≫ W.G.X.fG = 𝟙 _) : genPt W (x ≫ W.G.X.g ≫ W.b) (f_of W x hx) = x := by
  apply W.G.X.sq.hom_ext
  · rw [genPt, IsPullback.lift_fst]
    apply W.sq.hom_ext
    · rw [IsPullback.lift_fst, Category.assoc]
    · rw [IsPullback.lift_snd, Category.assoc, W.G.X.sq.w, ← Category.assoc, hx, Category.id_comp]
  · rw [genPt_comp_structureMap, hx]

end pts

theorem a_ext {c : IsogenyCorrespondence.Cy} {x x' : Sp c.Ω ⟶ c.A.Xe} (h1 : x ≫ c.A.fe = x' ≫ c.A.fe)
    (h2 : x ≫ c.A.g ≫ c.a = x' ≫ c.A.g ≫ c.a) : x = x' := by
  apply c.A.sqe.hom_ext _ h1
  apply c.sq.hom_ext
  · simpa only [Category.assoc] using h2
  · rw [Category.assoc, Category.assoc, c.A.sqe.w, ← Category.assoc, h1, Category.assoc]

theorem ambient_generic_point_over_base {c : IsogenyCorrespondence.Cy} (x : Sp c.Ω ⟶ c.A.Xe) (hx : x ≫ c.A.fe = 𝟙 _) : (x ≫ c.A.g ≫ c.a) ≫ c.S.f = specMapOfRingHom₂ c.sΩ := by
  rw [Category.assoc, Category.assoc, c.sq.w, ← Category.assoc c.A.g, c.A.sqe.w, ← Category.assoc,
    ← Category.assoc, hx, Category.id_comp, specMap_geometric_generic_eq]

theorem inc_mem_iwahori_level (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {k : UnitaryVanishing.GG c.v} (hk : k ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) :
    c.inc k ∈ c.SchemeLevelSubgroup (UnitaryVanishing.sJ fun _ => UnitaryVanishing.jA) := by
  have hk' : ∀ a, k a ∈ UnitaryVanishing.ParahoricSubgroup (c.v a) c.L.l c.lne UnitaryVanishing.sAll := fun a => hk a (Set.mem_univ a)
  refine ⟨((hg c).2.2.1 k).2 fun a => (Subgroup.mem_inf.1 (hk' a)).1, ?_⟩
  have e : (fun a => (c.lw a).cw (c.inc k)) = k := funext fun a => (hg c).2.1 k a
  rw [e]
  refine Subgroup.mem_inf.2 ⟨fun a _ => (Subgroup.mem_inf.1 (hk' a)).1,
    Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun hx => ?_⟩
  have := (Subgroup.mem_inf.1 (hk' x.1)).2
  exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 this x.2) ⟨hx.1, hx.2.1⟩

theorem inc_mem_level_of_maximalCompact (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {k : UnitaryVanishing.GG c.v} (hk : k ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅) : c.inc k ∈ c.SchemeLevelSubgroup ∅ := by
  have hk' : ∀ a, k a ∈ UnitaryVanishing.ParahoricSubgroup (c.v a) c.L.l c.lne ∅ := fun a => hk a (Set.mem_univ a)
  refine ⟨((hg c).2.2.1 k).2 fun a => (Subgroup.mem_inf.1 (hk' a)).1, ?_⟩
  have e : (fun a => (c.lw a).cw (c.inc k)) = k := funext fun a => (hg c).2.1 k a
  rw [e]
  exact Subgroup.mem_inf.2 ⟨fun a _ => (Subgroup.mem_inf.1 (hk' a)).1,
    Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun hx => absurd hx (Set.notMem_empty _)⟩

theorem gen_any {O Ω : Type} [CommRing O] [Field Ω] (s : O →+* Ω) (hs : Function.Injective s) (t : Sp Ω) :
    ((specMapOfRingHom₂ s).base t).asIdeal = ⊥ := by
  change Ideal.comap s t.asIdeal = ⊥
  rw [@Ideal.eq_bot_of_prime Ω _ _ t.isPrime]
  exact Ideal.comap_bot_of_injective _ hs

theorem stdAt_baseChange (h : UnitaryVanishing.ModuliProblemHypotheses) (h3 : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {S₀ : Set (c.ι × ℕ)} (hS : S₀ ⊆ UnitaryVanishing.SIw c.ι) {Ω Ω' : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : c.O₀ →+* Ω) (s' : c.O₀ →+* Ω')
    (hs : Function.Injective s) (hs' : Function.Injective s') (y : Sp Ω ⟶ c.cx.S.X)
    (z : ∀ x ∈ S₀, Sp Ω ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (t : Sp Ω' ⟶ Sp Ω) (e : t ≫ specMapOfRingHom₂ s = specMapOfRingHom₂ s')
    (hp : UnitaryVanishing.StdAt c S₀ s y z p) : ∃ p', UnitaryVanishing.StdAt c S₀ s' (t ≫ y) (fun x hx => t ≫ z x hx) p' :=
  UnitaryVanishing.CorrespondenceClosureExistence.exists_stdAt_baseChange h h3 hS s s' hs hs' y z p t e hp

theorem ptX (h : UnitaryVanishing.ModuliProblemHypotheses) (h3 : UnitaryVanishing.LocalGroupProperties) (h6 : UnitaryVanishing.LevelModelGeometricPoints) {c : AllPlacesAboveLSetting} {S₀ : Set (c.ι × ℕ)} (X₀ : UnitaryVanishing.FlagLevelScheme c S₀)
    (hS : S₀ ⊆ UnitaryVanishing.SIw c.ι) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω)
    (hs : Function.Injective s) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) : ∃ x : Sp Ω ⟶ X₀.C, X₀.toXL₀.IsLevelPointOf s x p := by
  obtain ⟨y, z, hst⟩ := (h6 c S₀ hS Ω s hs).1 p
  have ey : y ≫ c.cx.S.f = specMapOfRingHom₂ s := by
    obtain ⟨u, -, hu⟩ := hst.1
    exact (h.objAt c.cx).2.1 Ω s y u hu
  have ez : ∀ x hx, z x hx ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂ = y := by
    intro x hx
    obtain ⟨p', hp'⟩ := hst.2 x hx
    have hx' := hS hx
    have hlt : x.2 < 2 * Rank.r := hx'.2
    have hb : x.2 ≤ 2 * Rank.r := le_of_lt hlt
    have P := h.cjPts c.cx (c.w x.1) _ (c.SubgroupSchemeAtPlace x.1 x.2) c.E (c.v x.1) (c.lw x.1) Ω s (by omega) (Nat.sub_le _ _) hs
      (c.dl x.1 x.2) ((h3 c).1 x.1 x.2 hb).1
    exact LevelSchemeHeckePoints.of_uniq h6 s hs h.relCalc (P.2.1 _ p p' hp').1 hst.1
  obtain ⟨m, hm1, hm2⟩ := X₀.lift (Sp Ω) y z inferInstance
    (fun t => ⟨t, specializes_refl t, by rw [ey]; exact gen_any s hs t⟩) ez
    (fun Ω' _ _ _ s' t hs' e => stdAt_baseChange h h3 hS s s' hs hs' y z p t (by rw [← ey]; exact e) hst)
  refine ⟨m, ?_⟩
  have hz : (fun x hx => m ≫ X₀.pr x hx) = z := funext fun x => funext fun hx => hm2 x hx
  show UnitaryVanishing.StdAt c S₀ s (m ≫ X₀.π) (fun x hx => m ≫ X₀.pr x hx) p
  rw [hm1, hz]
  exact hst

end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open IwahoriModel.SG (InfiniteLevelPoint Rel)
open UnitaryVanishing (AllPlacesAboveLSetting ModuliLinkedSystem)

abbrev TPΩ (c : AllPlacesAboveLSetting) : Type 1 := InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)

theorem sJ_subset_iwahori (c : AllPlacesAboveLSetting) : UnitaryVanishing.sJ (fun _ : c.ι => UnitaryVanishing.jA) ⊆ UnitaryVanishing.SIw c.ι := fun _ hx => ⟨hx.1, hx.2.1⟩

def qAct (h : UnitaryVanishing.ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : TPΩ c :=
  Classical.choose (h.act c.k c.D c.Ω (c.sΩ.comp c.s₀) p (c.inc g) (LevelSchemeHeckePoints.isUnit_dis_field c c.sΩ))

theorem rel_qAct (h : UnitaryVanishing.ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : Rel (c.inc g) p (qAct h p g) :=
  Classical.choose_spec (h.act c.k c.D c.Ω (c.sΩ.comp c.s₀) p (c.inc g) (LevelSchemeHeckePoints.isUnit_dis_field c c.sΩ))

theorem comp_structureMap_of_isL (h : UnitaryVanishing.ModuliProblemHypotheses) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} {X : UnitaryVanishing.FlagLevelScheme c S} {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω}
    {z : Sp Ω ⟶ X.C} {p : InfiniteLevelPoint c.D (s.comp c.s₀)} (hz : X.toXL₀.IsLevelPointOf s z p) : z ≫ X.toXL₀.f = specMapOfRingHom₂ s := by
  obtain ⟨u, -, hu⟩ := hz.1
  have := (h.objAt c.cx).2.1 Ω s _ u hu
  rw [Category.assoc] at this
  exact this

theorem pt_eq (hm : UnitaryVanishing.ModelSchemeHypotheses) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (X : UnitaryVanishing.FlagLevelScheme c S) (hS : S ⊆ UnitaryVanishing.SIw c.ι) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω} (hs : Function.Injective s) {z z' : Sp Ω ⟶ X.C}
    {p p' : InfiniteLevelPoint c.D (s.comp c.s₀)} (hz : X.toXL₀.IsLevelPointOf s z p) (hz' : X.toXL₀.IsLevelPointOf s z' p') {k : c.D.G} (hk : k ∈ c.SchemeLevelSubgroup S)
    (hr : Rel k p p') : z = z' := by
  have := ((hm.levelModelPoints c S hS Ω s hs).2 _ _ p _ _ p' hz hz').2 ⟨k, hk, hr⟩
  exact X.ext _ _ _ this.1 fun x hx => congr_fun (congr_fun this.2 x) hx

theorem one_mem_levelSubgroup {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} : (1 : c.D.G) ∈ c.SchemeLevelSubgroup S := by
  refine ⟨one_mem _, ?_⟩
  have : (fun b => (c.lw b).cw (1 : c.D.G)) = 1 := funext fun b => map_one _
  rw [this]; exact one_mem _

theorem inv_mem_levelSubgroup {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} {y : c.D.G} (hy : y ∈ c.SchemeLevelSubgroup S) : y⁻¹ ∈ c.SchemeLevelSubgroup S := by
  refine ⟨inv_mem hy.1, ?_⟩
  have : (fun b => (c.lw b).cw y⁻¹) = (fun b => (c.lw b).cw y)⁻¹ := funext fun b => map_inv _ _
  rw [this]; exact inv_mem hy.2

section pts
variable (h : UnitaryVanishing.ModuliProblemHypotheses) (hm : UnitaryVanishing.ModelSchemeHypotheses) {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (W : ModuliLinkedSystem c ν)

def zPt (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : Sp c.Ω ⟶ W.X.C :=
  Classical.choose (ptX h hm.grpM hm.levelModelPoints W.X (sJ_subset_iwahori c) c.Ω c.sΩ (sΩ_inj _) (qAct h p g))

theorem isL_zPt (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : W.X.toXL₀.IsLevelPointOf c.sΩ (zPt h hm W p g) (qAct h p g) :=
  Classical.choose_spec (ptX h hm.grpM hm.levelModelPoints W.X (sJ_subset_iwahori c) c.Ω c.sΩ (sΩ_inj _) (qAct h p g))

def ptGen (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : UnitaryVanishing.GroundFieldPoint W.G.X.fG :=
  ⟨genPt W (zPt h hm W p g) (comp_structureMap_of_isL h (isL_zPt h hm W p g)), genPt_comp_structureMap W _ _⟩

theorem genPt_congr {z z' : Sp c.Ω ⟶ W.X.C} (e : z = z') (hz hz') : genPt W z hz = genPt W z' hz' := by
  subst e; rfl

theorem ptGen_eq_of_zPt_eq {p p' : TPΩ c} {g g' : UnitaryVanishing.GG c.v} (e : zPt h hm W p g = zPt h hm W p' g') :
    ptGen h hm W p g = ptGen h hm W p' g' :=
  Subtype.ext (genPt_congr W e (comp_structureMap_of_isL h (isL_zPt h hm W p g)) (comp_structureMap_of_isL h (isL_zPt h hm W p' g')))

theorem ptGen_surjective (x : UnitaryVanishing.GroundFieldPoint W.G.X.fG) : ∃ p, ptGen h hm W p 1 = x := by
  obtain ⟨p, hp⟩ := W.X.surj c.Ω c.sΩ _ (sΩ_inj _) (f_of W x.1 x.2)
  refine ⟨p, Subtype.ext ?_⟩
  have hr : Rel 1 p (qAct h p 1) := by simpa only [map_one] using rel_qAct h p 1
  have e : zPt h hm W p 1 = x.1 ≫ W.G.X.g ≫ W.b :=
    (pt_eq hm W.X (sJ_subset_iwahori c) (sΩ_inj _) hp (isL_zPt h hm W p 1) one_mem_levelSubgroup hr).symm
  show genPt W _ (comp_structureMap_of_isL h (isL_zPt h hm W p 1)) = x.1
  rw [genPt_congr W e (comp_structureMap_of_isL h (isL_zPt h hm W p 1)) (f_of W x.1 x.2), genPt_eta W x.1 x.2]

theorem rel_step {c : AllPlacesAboveLSetting} (p : TPΩ c) (g k : UnitaryVanishing.GG c.v) :
    Rel (c.inc k) (qAct h p g) (qAct h p (g * k)) := by
  have := (h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.1 _ _ _ _ _
    ((h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ (rel_qAct h p g)) (rel_qAct h p (g * k))
  rwa [map_mul, inv_mul_cancel_left] at this

theorem ptGen_mul_invariant (p : TPΩ c) (g k : UnitaryVanishing.GG c.v) (hk : k ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) :
    ptGen h hm W p (g * k) = ptGen h hm W p g :=
  ptGen_eq_of_zPt_eq h hm W (pt_eq hm W.X (sJ_subset_iwahori c) (sΩ_inj _) (isL_zPt h hm W p (g * k)) (isL_zPt h hm W p g)
    (inv_mem_levelSubgroup (inc_mem_iwahori_level hm.grpM hk)) ((h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)).2.2.1 _ _ _ (rel_step h p g k)))

variable (π : W.G.X.G ⟶ c.A.Xe) (hπ1 : π ≫ c.A.g ≫ c.a = W.G.X.g ≫ W.b ≫ W.X.π) (hπ2 : π ≫ c.A.fe = W.G.X.fG)
include hπ1 hπ2

theorem ptGen_comp_ambient_structureMap (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : (ptGen h hm W p g).1 ≫ π ≫ c.A.fe = 𝟙 _ := by
  rw [hπ2]; exact (ptGen h hm W p g).2

theorem ptGen_comp_ambient_eq_zPt (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : (ptGen h hm W p g).1 ≫ π ≫ c.A.g ≫ c.a = zPt h hm W p g ≫ W.X.π := by
  rw [hπ1, ← Category.assoc, ← Category.assoc, Category.assoc _ W.G.X.g, ptGen, genPt_comp_eq]

theorem ptGen_proj_mul_invariant (p : TPΩ c) (g k : UnitaryVanishing.GG c.v) (hk : k ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅) :
    (ptGen h hm W p (g * k)).1 ≫ π = (ptGen h hm W p g).1 ≫ π := by
  apply a_ext
  · rw [Category.assoc, Category.assoc, ptGen_comp_ambient_structureMap h hm W π hπ1 hπ2, ptGen_comp_ambient_structureMap h hm W π hπ1 hπ2]
  · rw [Category.assoc, Category.assoc, ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2, ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2]
    have h1 := (isL_zPt h hm W p g).1
    have h2 := LevelSchemeHeckePoints.of_move hm.levelModelPoints c.sΩ (sΩ_inj _) h1 (inc_mem_level_of_maximalCompact hm.grpM hk) (rel_step h p g k)
    exact LevelSchemeHeckePoints.of_uniq hm.levelModelPoints c.sΩ (sΩ_inj _) h.relCalc (isL_zPt h hm W p (g * k)).1 h2

theorem exists_ptGen_comp_eq (x : UnitaryVanishing.GroundFieldPoint c.A.fe) : ∃ p, (ptGen h hm W p 1).1 ≫ π = x.1 := by
  obtain ⟨p, hp⟩ := LevelSchemeHeckePoints.pt_ex c h c.sΩ (sΩ_inj _) _ (ambient_generic_point_over_base x.1 x.2)
  refine ⟨p, a_ext ?_ ?_⟩
  · rw [Category.assoc, ptGen_comp_ambient_structureMap h hm W π hπ1 hπ2, x.2]
  · rw [Category.assoc, ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2]
    have hr : Rel 1 p (qAct h p 1) := by simpa only [map_one] using rel_qAct h p 1
    have h2 := LevelSchemeHeckePoints.of_move hm.levelModelPoints c.sΩ (sΩ_inj _) hp one_mem_levelSubgroup hr
    exact LevelSchemeHeckePoints.of_uniq hm.levelModelPoints c.sΩ (sΩ_inj _) h.relCalc (isL_zPt h hm W p 1).1 h2

end pts
end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open IwahoriModel.SG (InfiniteLevelPoint Rel)
open UnitaryVanishing (AllPlacesAboveLSetting ModuliLinkedSystem)

theorem parahoricSubgroup_le₂ {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) {k : LocalGL₃ u}
    (hk : k ∈ UnitaryVanishing.ParahoricSubgroup u l hl UnitaryVanishing.sAll) : k ∈ UnitaryVanishing.ParahoricSubgroup u l hl ∅ :=
  Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hk).1,
    Subgroup.mem_iInf.2 fun _ => Subgroup.mem_iInf.2 fun hb => absurd hb (Set.notMem_empty _)⟩

theorem mem_parahoric_empty_of_mem_KLf {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) {k : LocalGL₃ u}
    (hk : k ∈ KLf u) : k ∈ UnitaryVanishing.ParahoricSubgroup u l hl ∅ :=
  Subgroup.mem_inf.2 ⟨hk, Subgroup.mem_iInf.2 fun _ => Subgroup.mem_iInf.2 fun hb => absurd hb (Set.notMem_empty _)⟩

theorem mem_prL_of_mem_JL {c : AllPlacesAboveLSetting} {k : UnitaryVanishing.GG c.v} (hk : k ∈ c.LocalLevelStabiliser (UnitaryVanishing.sJ fun _ => UnitaryVanishing.jA)) : k ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll := by
  intro a _
  refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hk).1 a (Set.mem_univ a),
    Subgroup.mem_iInf.2 fun b => Subgroup.mem_iInf.2 fun hb => ?_⟩
  have := (Subgroup.mem_inf.1 hk).2
  exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 this (a, b)) ⟨hb.1, hb.2, Finset.mem_range.2 (by have := hb.2; omega)⟩

section cnt
variable (h : UnitaryVanishing.ModuliProblemHypotheses) (hm : UnitaryVanishing.ModelSchemeHypotheses) {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (W : ModuliLinkedSystem c ν)

theorem out_mem (x : MulAction.orbit (UnitaryVanishing.prL c.v c.L.l c.lne ∅)
    ((1 : UnitaryVanishing.GG c.v) : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll)) : x.1.out ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅ := by
  obtain ⟨k, hk⟩ := x.2
  have e : ((k : UnitaryVanishing.GG c.v) : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) = ((x.1.out : UnitaryVanishing.GG c.v) : _) := by
    rw [QuotientGroup.out_eq', ← hk]
    exact congrArg (QuotientGroup.mk (s := UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll)) (mul_one (k : UnitaryVanishing.GG c.v)).symm
  have := QuotientGroup.eq.1 e
  have h2 : (k : UnitaryVanishing.GG c.v) * ((k : UnitaryVanishing.GG c.v)⁻¹ * x.1.out) ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅ :=
    mul_mem k.2 fun a _ => parahoricSubgroup_le₂ _ _ _ (this a (Set.mem_univ a))
  rwa [mul_inv_cancel_left] at h2

theorem ptGen_comp_eq_zPt (p : TPΩ c) (g : UnitaryVanishing.GG c.v) : (ptGen h hm W p g).1 ≫ W.G.X.g ≫ W.b = zPt h hm W p g := by
  exact genPt_comp_eq W _ (comp_structureMap_of_isL h (isL_zPt h hm W p g))

theorem inv_mul_mem_of_zPt_eq {p : TPΩ c} {g₀ o o' : UnitaryVanishing.GG c.v} (ho : o ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅)
    (ho' : o' ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅) (e : zPt h hm W p (g₀ * o) = zPt h hm W p (g₀ * o')) :
    o⁻¹ * o' ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll := by
  have rc := h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have hL := isL_zPt h hm W p (g₀ * o')
  rw [← e] at hL
  obtain ⟨κ, hκ, hA⟩ := ((hm.levelModelPoints c _ (sJ_subset_iwahori c) c.Ω c.sΩ (sΩ_inj _)).2 _ _ _ _ _ _ (isL_zPt h hm W p (g₀ * o)) hL).1
    ⟨rfl, rfl⟩
  have hB := rel_step h p (g₀ * o) (o⁻¹ * o')
  rw [show g₀ * o * (o⁻¹ * o') = g₀ * o' by group] at hB
  have hoo : o⁻¹ * o' ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅ := mul_mem (inv_mem ho) ho'
  have hK : c.inc (o⁻¹ * o') ∈ c.i.K := ((hm.grpM c).2.2.1 _).2 fun a => (Subgroup.mem_inf.1 (hoo a (Set.mem_univ a))).1
  have h1 := rc.2.2.2.2.2 c.i _ _ (mul_mem hK (inv_mem hκ.1)) (rc.2.1 _ _ _ _ _ hB (rc.2.2.1 _ _ _ hA))
  have h2 : c.inc (o⁻¹ * o') = κ := mul_inv_eq_one.1 h1
  have h3 := hκ.2
  rw [← h2, show (fun a => (c.lw a).cw (c.inc (o⁻¹ * o'))) = o⁻¹ * o' from
    funext fun a => (hm.grpM c).2.1 _ a] at h3
  exact mem_prL_of_mem_JL h3

variable (π : W.G.X.G ⟶ c.A.Xe) (hπ1 : π ≫ c.A.g ≫ c.a = W.G.X.g ≫ W.b ≫ W.X.π) (hπ2 : π ≫ c.A.fe = W.G.X.fG)
include hπ1 hπ2

theorem exists_ptGen_eq_of_proj_eq (p : TPΩ c) (g₀ : UnitaryVanishing.GG c.v) (t : Sp c.Ω ⟶ W.G.X.G) (ht : t ≫ π = (ptGen h hm W p g₀).1 ≫ π) :
    ∃ k ∈ UnitaryVanishing.prL c.v c.L.l c.lne ∅, (ptGen h hm W p (g₀ * k)).1 = t := by
  have rc := h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have htf : t ≫ W.G.X.fG = 𝟙 _ := by
    rw [← hπ2, ← Category.assoc, ht, Category.assoc, hπ2]; exact (ptGen h hm W p g₀).2
  obtain ⟨q, hq⟩ := W.X.surj c.Ω c.sΩ _ (sΩ_inj _) (f_of W t htf)
  have hy : (t ≫ W.G.X.g ≫ W.b) ≫ W.X.π = zPt h hm W p g₀ ≫ W.X.π := by
    have := congrArg (· ≫ c.A.g ≫ c.a) ht
    simp only [Category.assoc] at this ⊢
    rw [← ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2, ← this, hπ1]
  have hq1 := hq.1
  rw [hy] at hq1
  obtain ⟨κ, hκ, hr⟩ := LevelSchemeHeckePoints.of_cmp hm.levelModelPoints c.sΩ (sΩ_inj _) (isL_zPt h hm W p g₀).1 hq1
  have hkK : ∀ a, (c.lw a).cw κ ∈ KLf (c.v a) := ((hm.grpM c).2.2.2.1 κ hκ).1
  refine ⟨fun a => (c.lw a).cw κ, fun a _ => mem_parahoric_empty_of_mem_KLf _ _ _ (hkK a), ?_⟩
  have hinc : c.inc (fun a => (c.lw a).cw κ) ∈ c.i.K := ((hm.grpM c).2.2.1 _).2 hkK
  have hKS : (c.inc (fun a => (c.lw a).cw κ))⁻¹ * κ ∈ c.SchemeLevelSubgroup (UnitaryVanishing.sJ fun _ => UnitaryVanishing.jA) := by
    refine ⟨mul_mem (inv_mem hinc) hκ, ?_⟩
    have : (fun b => (c.lw b).cw ((c.inc (fun a => (c.lw a).cw κ))⁻¹ * κ)) = 1 := by
      funext b
      rw [map_mul, map_inv, (hm.grpM c).2.1, inv_mul_cancel]; rfl
    rw [this]; exact one_mem _
  have e := pt_eq hm W.X (sJ_subset_iwahori c) (sΩ_inj _) (isL_zPt h hm W p (g₀ * fun a => (c.lw a).cw κ)) hq hKS
    (rc.2.1 _ _ _ _ _ (rc.2.2.1 _ _ _ (rel_step h p g₀ _)) hr)
  show genPt W _ (comp_structureMap_of_isL h (isL_zPt h hm W p _)) = t
  rw [genPt_congr W e _ (f_of W t htf), genPt_eta W t htf]

theorem fibre_points_projection (p : TPΩ c) (g₀ : UnitaryVanishing.GG c.v) :
    UnitaryVanishing.IsFiberIndexing (𝟙 W.G.X.G) π ((ptGen h hm W p g₀).1 ≫ π)
      fun x : MulAction.orbit (UnitaryVanishing.prL c.v c.L.l c.lne ∅)
          ((1 : UnitaryVanishing.GG c.v) : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) =>
        (ptGen h hm W p (g₀ * x.1.out)).1 := by
  let F : MulAction.orbit (UnitaryVanishing.prL c.v c.L.l c.lne ∅) ((1 : UnitaryVanishing.GG c.v) : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) →
      {t : Sp c.Ω ⟶ W.G.X.G // t ≫ π = (ptGen h hm W p g₀).1 ≫ π} :=
    fun x => ⟨(ptGen h hm W p (g₀ * x.1.out)).1, ptGen_proj_mul_invariant h hm W π hπ1 hπ2 p g₀ _ (out_mem x)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x x' e
      have e1 : zPt h hm W p (g₀ * x.1.out) = zPt h hm W p (g₀ * x'.1.out) := by
        have e2 : (ptGen h hm W p (g₀ * x.1.out)).1 = (ptGen h hm W p (g₀ * x'.1.out)).1 := by
          have e3 := congrArg (fun s : {t : Sp c.Ω ⟶ W.G.X.G // t ≫ π = (ptGen h hm W p g₀).1 ≫ π} => s.1) e
          exact e3
        rw [← ptGen_comp_eq_zPt, ← ptGen_comp_eq_zPt, e2]
      have := inv_mul_mem_of_zPt_eq h hm W (out_mem x) (out_mem x') e1
      apply Subtype.ext
      rw [← QuotientGroup.out_eq' x.1, ← QuotientGroup.out_eq' x'.1]
      exact QuotientGroup.eq.2 this
    · intro t
      obtain ⟨k, hk, e⟩ := exists_ptGen_eq_of_proj_eq h hm W π hπ1 hπ2 p g₀ t.1 t.2
      let o : MulAction.orbit (UnitaryVanishing.prL c.v c.L.l c.lne ∅)
          ((1 : UnitaryVanishing.GG c.v) : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll) :=
        ⟨(k : UnitaryVanishing.GG c.v ⧸ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll), ⟨⟨k, hk⟩,
          congrArg (QuotientGroup.mk (s := UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll)) (mul_one k)⟩⟩
      refine ⟨o, Subtype.ext ?_⟩
      show (ptGen h hm W p (g₀ * o.1.out)).1 = t.1
      have hq : k⁻¹ * o.1.out ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' o.1).symm
      rw [show g₀ * o.1.out = g₀ * k * (k⁻¹ * o.1.out) by group, ptGen_mul_invariant h hm W p _ _ hq, ← e]
  exact ⟨(Equiv.ofBijective F hF).symm, fun t => by
    rw [Category.comp_id]; exact (congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply F hF t)).symm⟩

end cnt
end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open IwahoriModel.SG (InfiniteLevelPoint Rel)
open UnitaryVanishing (AllPlacesAboveLSetting ModuliLinkedSystem)

theorem lam_zero {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) : UnitaryVanishing.lam u l hl 0 = 1 := by
  ext i j
  simp [UnitaryVanishing.lam, UnitaryVanishing.diagonalPrimePowers, Matrix.one_apply, Matrix.diagonal_apply]

theorem single_mem {c : AllPlacesAboveLSetting} (a : c.ι) {k : LocalGL₃ (c.v a)} (hk : k ∈ UnitaryVanishing.IwH (c.v a) c.L.l c.lne) :
    Pi.mulSingle a k ∈ UnitaryVanishing.prL c.v c.L.l c.lne UnitaryVanishing.sAll := by
  intro b _
  by_cases hb : b = a
  · subst hb; rw [Pi.mulSingle_eq_same]; exact hk
  · rw [Pi.mulSingle_eq_of_ne hb]; exact (UnitaryVanishing.ParahoricSubgroup (c.v b) c.L.l c.lne UnitaryVanishing.sAll).one_mem

theorem level_eq_iwahori (c : AllPlacesAboveLSetting) (a : c.ι) : c.lv (UnitaryVanishing.sJ fun _ => UnitaryVanishing.jA) a = UnitaryVanishing.IwH (c.v a) c.L.l c.lne := by
  show UnitaryVanishing.ParahoricSubgroup _ _ _ _ = UnitaryVanishing.ParahoricSubgroup _ _ _ _
  congr 1
  ext b
  simp only [UnitaryVanishing.sJ, UnitaryVanishing.sAll, Set.mem_ofPred_eq, Finset.mem_range]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · exact fun h => ⟨h.1, h.2, by omega⟩

section cnt
variable {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (W : ModuliLinkedSystem c ν)

theorem generic_point_ext {x x' : Sp c.Ω ⟶ W.G.X.G} (hx : x ≫ W.G.X.fG = 𝟙 _) (hx' : x' ≫ W.G.X.fG = 𝟙 _)
    (e : x ≫ W.G.X.g ≫ W.b = x' ≫ W.G.X.g ≫ W.b) : x = x' := by
  rw [← genPt_eta W x hx, ← genPt_eta W x' hx']; exact genPt_congr W e _ _

theorem correspondence_snd_comp_generic (Γ : NearbyCycles.ModelCorrespondence W.G.X W.G.X) : Γ.d₂ ≫ W.G.X.fG = Γ.C.fG := by
  have := mono_specMap_trait (O := c.𝒪) (K := c.Ω)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap c.𝒪 c.Ω)), Category.assoc, ← W.G.X.sq.w, ← Category.assoc, Γ.w₂,
    Category.assoc, Γ.o₂, Γ.C.sq.w]

theorem fib_equiv (Γ : NearbyCycles.ModelCorrespondence W.G.X W.G.X) {C' : SmallScheme₂} {bb : Γ.C.M ⟶ C'} {c₂' : C' ⟶ W.X.C}
    (P2 : IsPullback bb Γ.c₂ c₂' W.b) (x : Sp c.Ω ⟶ W.G.X.G) (hx : x ≫ W.G.X.fG = 𝟙 _) :
    ∃ e : {t : Sp c.Ω ⟶ Γ.C.G // t ≫ Γ.d₂ = x} ≃ {u : Sp c.Ω ⟶ C' // u ≫ c₂' = x ≫ W.G.X.g ≫ W.b},
      ∀ t, (e t).1 = t.1 ≫ Γ.C.g ≫ bb := by
  have hφ : ∀ t : {t : Sp c.Ω ⟶ Γ.C.G // t ≫ Γ.d₂ = x}, (t.1 ≫ Γ.C.g ≫ bb) ≫ c₂' = x ≫ W.G.X.g ≫ W.b := fun t => by
    rw [Category.assoc, Category.assoc, P2.w, ← Category.assoc Γ.C.g, ← Γ.w₂]
    simp only [← Category.assoc]; rw [t.2]
  have hl : ∀ u : {u : Sp c.Ω ⟶ C' // u ≫ c₂' = x ≫ W.G.X.g ≫ W.b},
      P2.lift u.1 (x ≫ W.G.X.g) (by rw [u.2, Category.assoc]) ≫ Γ.C.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap c.𝒪 c.Ω) := fun u => by
    rw [← Γ.o₂, ← Category.assoc, P2.lift_snd, Category.assoc, W.G.X.sq.w, ← Category.assoc, hx]
  have hψ : ∀ u, Γ.C.sq.lift _ _ (hl u) ≫ Γ.d₂ = x := fun u => by
    apply W.G.X.sq.hom_ext
    · rw [Category.assoc, Γ.w₂, ← Category.assoc, IsPullback.lift_fst, P2.lift_snd]
    · rw [Category.assoc, correspondence_snd_comp_generic, IsPullback.lift_snd, hx]
  refine ⟨{ toFun := fun t => ⟨t.1 ≫ Γ.C.g ≫ bb, hφ t⟩
            invFun := fun u => ⟨Γ.C.sq.lift _ _ (hl u), hψ u⟩
            left_inv := fun t => Subtype.ext ?_
            right_inv := fun u => Subtype.ext ?_ }, fun t => rfl⟩
  · have hC : t.1 ≫ Γ.C.fG = 𝟙 _ := by rw [← correspondence_snd_comp_generic, ← Category.assoc, t.2, hx]
    apply Γ.C.sq.hom_ext
    · rw [IsPullback.lift_fst]
      apply P2.hom_ext
      · rw [P2.lift_fst, Category.assoc]
      · rw [P2.lift_snd, Category.assoc, ← Γ.w₂, ← Category.assoc, t.2]
    · rw [IsPullback.lift_snd, hC]
  · show Γ.C.sq.lift _ _ (hl u) ≫ Γ.C.g ≫ bb = u.1
    rw [← Category.assoc, IsPullback.lift_fst, P2.lift_fst]

variable (h : UnitaryVanishing.ModuliProblemHypotheses) (hm : UnitaryVanishing.ModelSchemeHypotheses)

theorem fibre_points_U_operator (hp : UnitaryVanishing.PointHypotheses₃) (p : TPΩ c) (g₀ : UnitaryVanishing.GG c.v) (g : UnitaryVanishing.UOperatorIndex c.ι) :
    UnitaryVanishing.IsFiberIndexing (W.G.U g).d₁ (W.G.U g).d₂ (ptGen h hm W p g₀).1
      fun x : MulAction.orbit (UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne)
          ((UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val : IwahoriModel.LocalGL₃ (c.v g.1)) : IwahoriModel.LocalGL₃ (c.v g.1) ⧸ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne) =>
        (ptGen h hm W p (g₀ * Pi.mulSingle g.1 x.1.out)).1 := by
  have hfx : (ptGen h hm W p g₀).1 ≫ W.G.X.fG = 𝟙 _ := (ptGen h hm W p g₀).2
  by_cases h0 : g.2.val = 0
  · obtain ⟨hi, hd⟩ := W.hU₀ g h0
    have hl : UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val = 1 := by rw [h0]; exact lam_zero _ _ _
    have ho : ∀ o : MulAction.orbit (UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne)
        ((UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val : IwahoriModel.LocalGL₃ (c.v g.1)) : IwahoriModel.LocalGL₃ (c.v g.1) ⧸ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne),
        o.1.out ∈ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne := by
      intro o
      obtain ⟨k, hk⟩ := o.2
      have e : (((k : IwahoriModel.LocalGL₃ (c.v g.1)) * UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val : IwahoriModel.LocalGL₃ (c.v g.1)) :
          IwahoriModel.LocalGL₃ (c.v g.1) ⧸ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne) = (o.1.out : _) := by
        rw [QuotientGroup.out_eq', ← hk]; rfl
      have h1 := QuotientGroup.eq.1 e
      have key : ∀ y : IwahoriModel.LocalGL₃ (c.v g.1), ((k : IwahoriModel.LocalGL₃ (c.v g.1)) * y)⁻¹ * o.1.out ∈ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne →
          y = 1 → o.1.out ∈ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne := by
        intro y hy ey
        subst ey
        have h2 := mul_mem k.2 hy
        rwa [mul_one, mul_inv_cancel_left] at h2
      exact key _ h1 hl
    have hpt : ∀ o : MulAction.orbit (UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne)
        ((UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val : IwahoriModel.LocalGL₃ (c.v g.1)) : IwahoriModel.LocalGL₃ (c.v g.1) ⧸ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne),
        ptGen h hm W p (g₀ * Pi.mulSingle g.1 o.1.out) = ptGen h hm W p g₀ :=
      fun o => ptGen_mul_invariant h hm W p g₀ _ (single_mem _ (ho o))
    have hsub : ∀ o o' : MulAction.orbit (UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne)
        ((UnitaryVanishing.lam (c.v g.1) c.L.l c.lne g.2.val : IwahoriModel.LocalGL₃ (c.v g.1)) : IwahoriModel.LocalGL₃ (c.v g.1) ⧸ UnitaryVanishing.IwH (c.v g.1) c.L.l c.lne),
        o = o' := by
      intro o o'
      apply Subtype.ext
      rw [← QuotientGroup.out_eq' o.1, ← QuotientGroup.out_eq' o'.1]
      exact QuotientGroup.eq.2 (mul_mem (inv_mem (ho o)) (ho o'))
    have := hi
    refine ⟨{ toFun := fun _ => ⟨_, MulAction.mem_orbit_self _⟩
              invFun := fun _ => ⟨(ptGen h hm W p g₀).1 ≫ inv (W.G.U g).d₂, by simp⟩
              left_inv := fun t => Subtype.ext ?_
              right_inv := fun o => hsub _ _ }, fun t => ?_⟩
    · show _ ≫ inv _ = t.1
      rw [IsIso.comp_inv_eq]; exact t.2.symm
    · rw [hd, t.2]; exact (congrArg Subtype.val (hpt _)).symm
  · have hj1 : 1 ≤ g.2.val := by omega
    have hjle : g.2.val ≤ 2 * Rank.r := by have := g.2.2; omega
    obtain ⟨bb, P2, P1⟩ := W.hγ g hj1
    obtain ⟨e1, he1⟩ := fib_equiv W (W.G.U g) P2 (ptGen h hm W p g₀).1 hfx
    have hrel : ∀ k, Rel ((c.lw g.1).inc k) (qAct h p (g₀ * Pi.mulSingle g.1 1))
        (qAct h p (g₀ * Pi.mulSingle g.1 k)) := fun k => by
      have := rel_step h p (g₀ * Pi.mulSingle g.1 1) (Pi.mulSingle g.1 k)
      rwa [c.inc_one, show g₀ * Pi.mulSingle g.1 1 * Pi.mulSingle g.1 k = g₀ * Pi.mulSingle g.1 k by
        rw [Pi.mulSingle_one, mul_one]] at this
    have H0 := hp.cntG c (UnitaryVanishing.sJ fun _ => UnitaryVanishing.jA) W.X g.1 g.2.val hjle (c.lm g.1 g.2.val) (W.γ g hj1) c.Ω c.sΩ
      (fun k => qAct h p (g₀ * Pi.mulSingle g.1 k)) (fun k => zPt h hm W p (g₀ * Pi.mulSingle g.1 k))
    have hT : c.lm g.1 g.2.val ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v g.1) (2 * Rank.r) g.2.val := ((hm.grpM c).1 g.1 g.2.val hjle).2
    have H := (H0 (sJ_subset_iwahori c) hj1 hT (sΩ_inj _) hrel (fun k => isL_zPt h hm W p _)).1
    rw! [level_eq_iwahori] at H
    obtain ⟨e2, he2⟩ := H
    have ez : (ptGen h hm W p g₀).1 ≫ W.G.X.g ≫ W.b = zPt h hm W p (g₀ * Pi.mulSingle g.1 1) := by
      rw [ptGen_comp_eq_zPt, Pi.mulSingle_one, mul_one]
    let e3 := Equiv.subtypeEquivRight (p := fun u => u ≫ (W.γ g hj1).c₂ = (ptGen h hm W p g₀).1 ≫ W.G.X.g ≫ W.b)
      (q := fun u => u ≫ (W.γ g hj1).c₂ = zPt h hm W p (g₀ * Pi.mulSingle g.1 1)) (fun u => by rw [ez])
    refine ⟨(e1.trans e3).trans e2, fun t => ?_⟩
    apply generic_point_ext W
    · rw [Category.assoc, modelCorrespondence_legs_comp_fG, ← Category.assoc, t.2, hfx]
    · exact (ptGen h hm W p _).2
    · rw [ptGen_comp_eq_zPt]
      have k1 := he2 (e3 (e1 t))
      have k2 : (e3 (e1 t)).1 = t.1 ≫ (W.G.U g).C.g ≫ bb := he1 t
      rw [k2] at k1
      refine Eq.trans ?_ k1
      simp only [Category.assoc]
      rw [P1.w, ← Category.assoc (W.G.U g).C.g, ← (W.G.U g).w₁, Category.assoc]

end cnt
end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel
namespace IwahoriGenericPoints
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitaryVanishing (AllPlacesAboveLSetting ModuliLinkedSystem)

def pullbackPointEquiv₂ {C : Type*} [Category C] {P X Y Z Q : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : IsPullback fst snd f g) (y : Q ⟶ Y) : {t : Q ⟶ P // t ≫ snd = y} ≃ {u : Q ⟶ X // u ≫ f = y ≫ g} where
  toFun t := ⟨t.1 ≫ fst, by rw [Category.assoc, hP.w, ← Category.assoc, t.2]⟩
  invFun u := ⟨hP.lift u.1 y u.2, hP.lift_snd _ _ _⟩
  left_inv t := Subtype.ext (hP.hom_ext (by rw [hP.lift_fst]) (by rw [hP.lift_snd, t.2]))
  right_inv u := Subtype.ext (hP.lift_fst _ _ _)

theorem inc_K' (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : k ∈ KLf (c.v a)) : (c.lw a).inc k ∈ c.i.K := by
  rw [← c.inc_one]
  refine ((hg c).2.2.1 _).2 fun b => ?_
  by_cases hb : b = a
  · subst hb; simpa using hk
  · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _

theorem K_inc' (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {a : c.ι} {k : LocalGL₃ (c.v a)} (hk : (c.lw a).inc k ∈ c.i.K) : k ∈ KLf (c.v a) := by
  rw [← c.inc_one] at hk
  simpa using ((hg c).2.2.1 _).1 hk a

theorem mem_doubleCoset_of_mem_tset (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {a : c.ι} {j : ℕ} (hj : j ≤ 2 * Rank.r) {δ : LocalGL₃ (c.v a)}
    (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) : ∃ k ∈ KLf (c.v a), ∃ m ∈ KLf (c.v a), δ = k * c.lm a j * m :=
  UnitarySimilitudeShimura.LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset hδ ((hg c).1 a j hj).2

theorem mem_tset_of_mem_doubleCoset (hg : UnitaryVanishing.LocalGroupProperties) {c : AllPlacesAboveLSetting} {a : c.ι} {j : ℕ} (hj : j ≤ 2 * Rank.r) {k m : LocalGL₃ (c.v a)}
    (hk : k ∈ KLf (c.v a)) (hm : m ∈ KLf (c.v a)) : k * c.lm a j * m ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j :=
  UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hm (UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left hk ((hg c).1 a j hj).2)

section cnt
variable (h : UnitaryVanishing.ModuliProblemHypotheses) (hm : UnitaryVanishing.ModelSchemeHypotheses) {c : AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (W : ModuliLinkedSystem c ν)

theorem fibre_points_heckeCorrespondence (p : TPΩ c) (g₀ : UnitaryVanishing.GG c.v) (a : c.ι) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) :
    ∃ e : {u : Sp c.Ω ⟶ (c.J a j h2).C // u ≫ (c.J a j h2).c₂ = zPt h hm W p g₀ ≫ W.X.π} ≃
        MulAction.orbit (UnitaryVanishing.MxH (c.v a) c.L.l c.lne)
          ((UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne),
      ∀ u, u.1 ≫ (c.J a j h2).c₁ = zPt h hm W p (g₀ * Pi.mulSingle a (e u).1.out) ≫ W.X.π := by
  have rc := h.relCalc c.k c.D c.Ω (c.sΩ.comp c.s₀)
  have hg := hm.grpM
  have hq₀ := (isL_zPt h hm W p g₀).1
  have P := fun δ hδ => h.cjPts c.cx (c.w a) j (c.J a j h2) c.E (c.v a) (c.lw a) c.Ω c.sΩ h1 h2 (sΩ_inj _) δ hδ
  have hT : ∀ o : MulAction.orbit (UnitaryVanishing.MxH (c.v a) c.L.l c.lne)
      ((UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne),
      o.1.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j := by
    intro o
    obtain ⟨k, hk⟩ := o.2
    have e : (((k : IwahoriModel.LocalGL₃ (c.v a)) * UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) :
        IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne) = (o.1.out : _) := by
      rw [QuotientGroup.out_eq', ← hk]; rfl
    have h3 := QuotientGroup.eq.1 e
    have h4 := mem_tset_of_mem_doubleCoset hg h2 (Subgroup.mem_inf.1 k.2).1 (Subgroup.mem_inf.1 h3).1
    rwa [mul_inv_cancel_left] at h4
  have ex : ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j, ∃ z p', IsogenyCorrespondence.IsPt (c.J a j h2) c.sΩ ((c.lw a).inc δ) z (qAct h p g₀) p' :=
    fun δ hδ => by
      obtain ⟨p', hr⟩ := h.act c.k c.D c.Ω (c.sΩ.comp c.s₀) (qAct h p g₀) ((c.lw a).inc δ) (LevelSchemeHeckePoints.isUnit_dis_field c c.sΩ)
      obtain ⟨z, hz, -⟩ := (P δ hδ).1 _ _ hr
      exact ⟨z, p', hz⟩
  let F0 := fun o : MulAction.orbit (UnitaryVanishing.MxH (c.v a) c.L.l c.lne)
      ((UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne) =>
    Classical.choose (ex _ (hT o))
  have hF0 := fun o => Classical.choose_spec (ex _ (hT o))
  have hF2 : ∀ o, F0 o ≫ (c.J a j h2).c₂ = zPt h hm W p g₀ ≫ W.X.π := fun o => by
    obtain ⟨p', hp'⟩ := hF0 o
    exact LevelSchemeHeckePoints.of_uniq hm.levelModelPoints c.sΩ (sΩ_inj _) h.relCalc ((P _ (hT o)).2.1 _ _ _ hp').1 hq₀
  have hF1 : ∀ o, F0 o ≫ (c.J a j h2).c₁ = zPt h hm W p (g₀ * Pi.mulSingle a o.1.out) ≫ W.X.π := fun o => by
    obtain ⟨p', hp'⟩ := hF0 o
    have hs := rel_step h p g₀ (Pi.mulSingle a o.1.out)
    rw [c.inc_one] at hs
    have h5 := rc.2.1 _ _ _ _ _ (rc.2.2.1 _ _ _ hp'.1) hs
    rw [inv_mul_cancel] at h5
    have h6 := LevelSchemeHeckePoints.of_move hm.levelModelPoints c.sΩ (sΩ_inj _) ((P _ (hT o)).2.1 _ _ _ hp').2 one_mem_levelSubgroup h5
    exact LevelSchemeHeckePoints.of_uniq hm.levelModelPoints c.sΩ (sΩ_inj _) h.relCalc h6 (isL_zPt h hm W p _).1
  let F := fun o => (⟨F0 o, hF2 o⟩ : {u : Sp c.Ω ⟶ (c.J a j h2).C // u ≫ (c.J a j h2).c₂ = zPt h hm W p g₀ ≫ W.X.π})
  have hF : Function.Bijective F := by
    constructor
    · intro o o' e
      have e' : F0 o = F0 o' := congrArg Subtype.val e
      obtain ⟨p', hp'⟩ := hF0 o
      obtain ⟨p'', hp''⟩ := hF0 o'
      obtain ⟨κ, hκ, hr, hk⟩ := ((P _ (hT o)).2.2.2.2 _ (hT o') _ _ _ _ _ _ hp' hp'').1 e'
      have h7 := rc.2.2.2.2.2 c.i _ _ hκ hr
      subst h7
      rw [mul_one, ← map_inv, ← map_mul] at hk
      have h8 := K_inc' hg hk
      apply Subtype.ext
      rw [← QuotientGroup.out_eq' o.1, ← QuotientGroup.out_eq' o'.1]
      exact QuotientGroup.eq.2 (mem_parahoric_empty_of_mem_KLf _ _ _ h8)
    · intro u
      have hu : c.cx.IsPointOfTowerPoint c.sΩ (qAct h p g₀) (u.1 ≫ (c.J a j h2).c₂) := by rw [u.2]; exact hq₀
      obtain ⟨δ, hδ, p', hp'⟩ := (P _ (c.lm a j ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j |> fun _ => ((hg c).1 a j h2).2)).2.2.2.1 _ _ hu
      obtain ⟨k, hk, m, hm', rfl⟩ := mem_doubleCoset_of_mem_tset hg h2 hδ
      let o : MulAction.orbit (UnitaryVanishing.MxH (c.v a) c.L.l c.lne)
          ((UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne) :=
        ⟨((k * c.lm a j * m : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne),
          ⟨⟨k, mem_parahoric_empty_of_mem_KLf _ _ _ hk⟩, (show ((k * UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) :
              IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne) = ((k * c.lm a j * m : IwahoriModel.LocalGL₃ (c.v a)) : _) from
            QuotientGroup.eq.2 (by
              rw [show (k * UnitaryVanishing.lam (c.v a) c.L.l c.lne j)⁻¹ * (k * c.lm a j * m) = m by group]
              exact mem_parahoric_empty_of_mem_KLf _ _ _ hm'))⟩⟩
      refine ⟨o, Subtype.ext ?_⟩
      obtain ⟨q', hq'⟩ := hF0 o
      refine ((P _ (hT o)).2.2.2.2 _ hδ _ _ _ _ _ _ hq' hp').2 ⟨1, one_mem _, rc.1 _, ?_⟩
      rw [mul_one, ← map_inv, ← map_mul]
      apply inc_K' hg
      have h9 := QuotientGroup.eq.1 (QuotientGroup.out_eq' o.1)
      exact (Subgroup.mem_inf.1 h9).1
  exact ⟨(Equiv.ofBijective F hF).symm, fun u => by
    have := congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply F hF u)
    rw [← this]; exact hF1 _⟩

theorem cntT (p : TPΩ c) (g₀ : UnitaryVanishing.GG c.v) (π : W.G.X.G ⟶ c.A.Xe) (hπ1 : π ≫ c.A.g ≫ c.a = W.G.X.g ≫ W.b ≫ W.X.π)
    (hπ2 : π ≫ c.A.fe = W.G.X.fG) (a : c.ι) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 2 * Rank.r) (T : MiddleDegreeVanishing.GenericallyEtaleCorrespondence c.A)
    (hB : IsogenyCorrespondence.IsBaseChangeHeckeCorr (c.J a j h2) T) :
    UnitaryVanishing.IsFiberIndexing T.d₁ T.d₂ ((ptGen h hm W p g₀).1 ≫ π)
      fun x : MulAction.orbit (UnitaryVanishing.MxH (c.v a) c.L.l c.lne)
          ((UnitaryVanishing.lam (c.v a) c.L.l c.lne j : IwahoriModel.LocalGL₃ (c.v a)) : IwahoriModel.LocalGL₃ (c.v a) ⧸ UnitaryVanishing.MxH (c.v a) c.L.l c.lne) =>
        (ptGen h hm W p (g₀ * Pi.mulSingle a x.1.out)).1 ≫ π := by
  obtain ⟨b, hb, e1⟩ := hB
  have hx₀ : (((ptGen h hm W p g₀).1 ≫ π) ≫ c.A.g) ≫ c.a = zPt h hm W p g₀ ≫ W.X.π := by
    rw [← ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2]; simp only [Category.assoc]
  obtain ⟨E4, hE4⟩ := fibre_points_heckeCorrespondence h hm W p g₀ a j h1 h2
  let E1 := pullbackPointEquiv₂ T.sq₂ ((ptGen h hm W p g₀).1 ≫ π)
  let E2 := pullbackPointEquiv₂ hb (((ptGen h hm W p g₀).1 ≫ π) ≫ c.A.g)
  let E3 := Equiv.subtypeEquivRight
    (p := fun u : Sp c.Ω ⟶ (c.J a j h2).C => u ≫ (c.J a j h2).c₂ = (((ptGen h hm W p g₀).1 ≫ π) ≫ c.A.g) ≫ c.a)
    (q := fun u => u ≫ (c.J a j h2).c₂ = zPt h hm W p g₀ ≫ W.X.π) (fun u => by rw [hx₀])
  refine ⟨E1.trans (E2.trans (E3.trans E4)), fun t => ?_⟩
  have kf : t.1 ≫ T.d₂ ≫ c.A.fe = 𝟙 _ := by
    rw [← Category.assoc, t.2, Category.assoc, ptGen_comp_ambient_structureMap h hm W π hπ1 hπ2]
  have k4 : t.1 ≫ T.d₁ ≫ c.A.g ≫ c.a = (E3 (E2 (E1 t))).1 ≫ (c.J a j h2).c₁ := by
    show t.1 ≫ T.d₁ ≫ c.A.g ≫ c.a = ((t.1 ≫ T.gC) ≫ b) ≫ (c.J a j h2).c₁
    rw [← Category.assoc T.d₁, T.w₁, Category.assoc, e1]
    simp only [Category.assoc]
  have k1 := hE4 (E3 (E2 (E1 t)))
  apply a_ext
  · rw [Category.assoc, ambientCorrespondence_legs_comp_fe, kf, Category.assoc, ptGen_comp_ambient_structureMap h hm W π hπ1 hπ2]
  · rw [Category.assoc, k4, k1]
    exact (ptGen_comp_ambient_eq_zPt h hm W π hπ1 hπ2 p _).symm.trans (Category.assoc _ _ _).symm

end cnt
end IwahoriGenericPoints
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel.IwahoriGenericPoints

theorem iwahori_generic_points (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) (hp : PointHypotheses₃) (hh : LocalHeckeResults) : GenericFibrePointsExist := by
  intro c ν W T π hT hπ1 hπ2
  refine ⟨fun g => modelCorrespondence_legs_comp_fG (W.G.U g), fun a j => ambientCorrespondence_legs_comp_fe (T a j), ⟨{
    Q := TPΩ c × GG c.v
    act := fun q g => (q.1, q.2 * g)
    act_one := fun q => Prod.ext rfl (mul_one _)
    act_mul := fun q g g' => Prod.ext rfl (mul_assoc _ _ _).symm
    pt := fun q => ptGen h hm W q.1 q.2
    surj := fun x => let ⟨p, hp⟩ := ptGen_surjective h hm W x; ⟨(p, 1), hp⟩
    surjOnBasePoints := fun x => let ⟨p, hp⟩ := exists_ptGen_comp_eq h hm W π hπ1 hπ2 x; ⟨(p, 1), hp⟩
    inv := fun q k hk => ptGen_mul_invariant h hm W q.1 q.2 k hk
    inv₀ := fun q k hk => ptGen_proj_mul_invariant h hm W π hπ1 hπ2 q.1 q.2 k hk
    cntU := ?_
    cntT := ?_
    cntP := ?_ }⟩, fun a => ?_⟩
  · exact fun g q => fibre_points_U_operator W h hm hp q.1 q.2 g
  · exact fun a j q h1 h2 => cntT h hm W q.1 q.2 π hπ1 hπ2 a j h1 h2 (T a j) (hT a j h2 h1)
  · exact fun q => fibre_points_projection h hm W π hπ1 hπ2 q.1 q.2
  · obtain ⟨b₁, b₂⟩ := h.cjFour c.cx (c.w a) (c.J a (2 * Rank.r) le_rfl) c.E (c.v a) (c.lw a)
    exact iso_four _ _ b₁ b₂ (hT a _ le_rfl (by have := Rank.pos; omega))
end UnitaryVanishing
end
end

import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.BlowupBaseChangeExcision
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.MixedExtensions
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.HenselianLifting
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupGenericClosure
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree TraitGenericPointRange EqualityOnDenseOpen
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) (π : O)

abbrev BlowUpGenericLocus : W.Opens := W.basicOpen (fn (p ≫ U.f) (gf π))
abbrev bι : (BlowUpGenericLocus U p π).ι.image ⟶ W := (BlowUpGenericLocus U p π).ι.imageι
abbrev bf : (BlowUpGenericLocus U p π).ι.image ⟶ Sp O := bι U p π ≫ p ≫ U.f

theorem sepOf {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

instance qsB [QuasiCompact p] [IsSeparated p] : IsQuasiCompactSeparated (BlowUpGenericLocus U p π).ι.image :=
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace p
  have : W.IsSeparated := sepOf p
  ⟨QuasiCompact.compactSpace_of_compactSpace (bι U p π), sepOf (bι U p π)⟩

omit [Trait O K] in
theorem mem_blowUpGenericLocus (x : W) : x ∈ BlowUpGenericLocus U p π ↔ (p ≫ U.f) x ∈ (Sp O).basicOpen (gf π) := by
  rw [BlowUpGenericLocus, basicOpen_fn]; rfl

theorem dense_B {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    Dense (Set.range (pullback.fst (bf U p π) (specMapOfRingHom₂ (algebraMap O K)))) := by
  have := (inferInstance : Trait O K).op
  rw [IsOpenImmersion.range_pullbackFst]
  refine Dense.mono ?_ (BlowUpGenericLocus U p π).ι.toImage.denseRange
  rintro _ ⟨v, rfl⟩
  show bf U p π ((BlowUpGenericLocus U p π).ι.toImage v) ∈ ((specMapOfRingHom₂ (algebraMap O K)).opensRange : Set _)
  rw [Scheme.Hom.coe_opensRange, range_genericPoint_eq_basicOpen hπ hu]
  have e : bf U p π ((BlowUpGenericLocus U p π).ι.toImage v) = (p ≫ U.f) v.1 := by
    show ((BlowUpGenericLocus U p π).ι.toImage ≫ bι U p π ≫ p ≫ U.f) v = _
    rw [Scheme.Hom.toImage_imageι_assoc]; rfl
  rw [SetLike.mem_coe, e, ← mem_blowUpGenericLocus]
  exact v.2

abbrev GenericFibreClosureModel₂ [QuasiCompact p] [IsSeparated p] [LocallyOfFiniteType p] {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    IntegralModel₂ O K where
  M := (BlowUpGenericLocus U p π).ι.image
  f := bf U p π
  G := pullback (bf U p π) (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := dense_B U p hπ hu
end BlowupGenericClosure
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupModification
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree TraitGenericPointRange EqualityOnDenseOpen BlowupGenericClosure
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) (Zc : U.M.Opens) [IsIso (p ∣_ Zc)] (hZ : ∀ w, U.g w ∈ Zc)

def iG : U.G ⟶ W :=
  IsOpenImmersion.lift Zc.ι U.g (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact hZ w) ≫
    inv (p ∣_ Zc) ≫ (p ⁻¹ᵁ Zc).ι

theorem iG_comp_p : iG U p Zc hZ ≫ p = U.g := by
  rw [iG, Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

theorem genericIncl_mem_blowUpGenericLocus {π : O} (hπ : π ≠ 0) (w : U.G) : iG U p Zc hZ w ∈ BlowUpGenericLocus U p π := by
  rw [mem_blowUpGenericLocus]
  have e : (p ≫ U.f) (iG U p Zc hZ w) = specMapOfRingHom₂ (algebraMap O K) (U.fG w) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, reassoc_of% (iG_comp_p U p Zc hZ), U.sq.w]
  rw [e]; exact genericPoint_mem_basicOpen π hπ _

def qm {π : O} (hπ : π ≠ 0) : U.G ⟶ (BlowUpGenericLocus U p π).ι.image :=
  IsOpenImmersion.lift (BlowUpGenericLocus U p π).ι (iG U p Zc hZ)
    (by rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; exact genericIncl_mem_blowUpGenericLocus U p Zc hZ hπ w) ≫ (BlowUpGenericLocus U p π).ι.toImage

theorem blowUp_genericLift_comp_incl {π : O} (hπ : π ≠ 0) : qm U p Zc hZ hπ ≫ bι U p π = iG U p Zc hZ := by
  rw [qm, Category.assoc, Scheme.Hom.toImage_imageι]
  exact IsOpenImmersion.lift_fac _ _ _

variable [QuasiCompact p] [IsSeparated p] [LocallyOfFiniteType p]

theorem cnd {π : O} (hπ : π ≠ 0) : qm U p Zc hZ hπ ≫ bf U p π = U.fG ≫ specMapOfRingHom₂ (algebraMap O K) := by
  rw [bf, reassoc_of% (blowUp_genericLift_comp_incl U p Zc hZ hπ), reassoc_of% (iG_comp_p U p Zc hZ), U.sq.w]

def uu {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) : U.G ⟶ (GenericFibreClosureModel₂ U p hπ hu).G :=
  pullback.lift (qm U p Zc hZ hπ) U.fG (cnd U p Zc hZ hπ)

def ee {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) : (GenericFibreClosureModel₂ U p hπ hu).G ⟶ U.G :=
  U.sq.lift (pullback.fst (bf U p π) (specMapOfRingHom₂ (algebraMap O K)) ≫ bι U p π ≫ p)
    (pullback.snd (bf U p π) (specMapOfRingHom₂ (algebraMap O K))) (by
    simp only [Category.assoc]; exact pullback.condition)

theorem blowUp_genericFibreMap_comp_g {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    ee U p hπ hu ≫ U.g = (GenericFibreClosureModel₂ U p hπ hu).g ≫ bι U p π ≫ p := IsPullback.lift_fst _ _ _ _

theorem blowUp_genericFibreMap_comp_structure {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) : ee U p hπ hu ≫ U.fG = (GenericFibreClosureModel₂ U p hπ hu).fG :=
  IsPullback.lift_snd _ _ _ _

include hZ in
theorem isIso_comparisonMap {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) : IsIso (ee U p hπ hu) := by
  refine ⟨⟨uu U p Zc hZ hπ hu, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · erw [Category.assoc, uu, pullback.lift_fst, Category.id_comp]
      rw [← cancel_mono (bι U p π), Category.assoc, blowUp_genericLift_comp_incl]
      refine eq_over p Zc _ _ ?_ fun y ↦ ?_
      · rw [Category.assoc, iG_comp_p, blowUp_genericFibreMap_comp_g]; rfl
      · show p (iG U p Zc hZ (ee U p hπ hu y)) ∈ Zc
        rw [← Scheme.Hom.comp_apply, iG_comp_p]; exact hZ _
    · erw [Category.assoc, uu, pullback.lift_snd, blowUp_genericFibreMap_comp_structure, Category.id_comp]
  · apply U.sq.hom_ext
    · rw [Category.assoc, blowUp_genericFibreMap_comp_g, uu]
      change pullback.lift (qm U p Zc hZ hπ) U.fG (cnd U p Zc hZ hπ) ≫ pullback.fst _ _ ≫ bι U p π ≫ p = _
      rw [pullback.lift_fst_assoc, reassoc_of% (blowUp_genericLift_comp_incl U p Zc hZ hπ), iG_comp_p, Category.id_comp]
    · rw [Category.assoc, blowUp_genericFibreMap_comp_structure, uu, Category.id_comp]
      exact pullback.lift_snd _ _ _

abbrev blowUpClosureModification [IsProper p] (hpbc : UniversalPushforwardBaseChange Λ p) {π : O} (hπ : π ≠ 0) (hu : ¬ IsUnit π) : ModelModification Λ U where
  B := GenericFibreClosureModel₂ U p hπ hu
  a := bι U p π ≫ p
  ov := Category.assoc _ _ _
  pr := by
    have : IsClosedImmersion (bι U p π) := inferInstance
    infer_instance
  pbc := by
    have : IsClosedImmersion (bι U p π) := inferInstance
    exact UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) hpbc
  d := ee U p hπ hu
  w := blowUp_genericFibreMap_comp_g U p hπ hu
  iso := isIso_comparisonMap U p Zc hZ hπ hu
end BlowupModification
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupLocalDivisibility
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree TraitGenericPointRange DenseRestrictionKernel EqualityOnDenseOpen BlowupGenericClosure
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem dvd_on_openSubscheme_of_dvd_restrict {T : SmallScheme₂} (V : T.Opens) (a b : Γ(T, ⊤))
    (h : T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a ∣ T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op b) :
    fn V.ι a ∣ fn V.ι b := by
  have hle : V.ι ''ᵁ (V.ι ⁻¹ᵁ ⊤) ≤ V := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have key : ∀ c : Γ(T, ⊤), fn V.ι c = T.presheaf.map (homOfLE hle).op (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c) := by
    intro c
    change (V.ι.app ⊤) c = _
    rw [Scheme.Opens.ι_app, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨d, hd⟩ := h
  exact ⟨T.presheaf.map (homOfLE hle).op d, by rw [key, key, hd, map_mul]; rfl⟩

theorem constSection_comp {T : SmallScheme₂} {X : SmallScheme₂} (r : T ⟶ X) (f : X ⟶ Sp O) (t : O) : globalConstant (r ≫ f) t = fn r (globalConstant f t) :=
  _root_.EtaleDuality.FunctionPullbackUnits.fn_comp r f _

variable (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) (σ : Γ(U.M, ⊤)) (t : O) (C : Ch W 2 0 0)
  (hC : C.IsUniversalBlowup p ![σ, globalConstant U.f t] Fin.elim0)

include hC in
theorem exists_local_lift_blowUp {T : SmallScheme₂} (q : T ⟶ U.M) (hD : LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t) (x : T) :
    ∃ (V : T.Opens) (u : (V : SmallScheme₂) ⟶ W), x ∈ V ∧ u ≫ p = V.ι ≫ q := by
  obtain ⟨V, hx, hd⟩ := hD x
  rcases hd with hd | hd
  · obtain ⟨c, hc⟩ := dvd_on_openSubscheme_of_dvd_restrict V _ _ hd
    have E : ChartEquations 0 (V.ι ≫ q) ![σ, globalConstant U.f t] Fin.elim0 1 ![c, 1] Fin.elim0 := by
      refine ⟨by simp, fun k ↦ ?_, fun e ↦ e.elim0⟩
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← constSection_comp]
        change c * _ = fn V.ι (q.appTop σ)
        rw [hc, mul_comm]
      · simp
    obtain ⟨a, ⟨ha, -, -⟩, -⟩ := hC.2 1 V (V.ι ≫ q) ![c, 1] Fin.elim0 E
    exact ⟨V, a ≫ C.j 1, hx, by rw [Category.assoc, ha]⟩
  · obtain ⟨c, hc⟩ := dvd_on_openSubscheme_of_dvd_restrict V _ _ hd
    have E : ChartEquations 0 (V.ι ≫ q) ![σ, globalConstant U.f t] Fin.elim0 0 ![1, c] Fin.elim0 := by
      refine ⟨by simp, fun k ↦ ?_, fun e ↦ e.elim0⟩
      fin_cases k
      · simp
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← constSection_comp]
        change c * fn V.ι (q.appTop σ) = _
        rw [hc, mul_comm]
    obtain ⟨a, ⟨ha, -, -⟩, -⟩ := hC.2 0 V (V.ι ≫ q) ![1, c] Fin.elim0 E
    exact ⟨V, a ≫ C.j 0, hx, by rw [Category.assoc, ha]⟩
end BlowupLocalDivisibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupUniversalProperty
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree TraitGenericPointRange DenseRestrictionKernel EqualityOnDenseOpen BlowupGenericClosure BlowupLocalDivisibility
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) [IsSeparated p] (Zc : U.M.Opens) [IsIso (p ∣_ Zc)] {π : O}
  (hπ : π ≠ 0) (hZπ : ∀ z, U.f z ∈ (Sp O).basicOpen (gf π) → z ∈ Zc)

include hπ hZπ in
theorem blowUp_hom_ext_of_flat {Y : SmallScheme₂} (r : Y ⟶ U.M) [Flat (r ≫ U.f)] (u₁ u₂ : Y ⟶ W) (h₁ : u₁ ≫ p = r) (h₂ : u₂ ≫ p = r) :
    u₁ = u₂ := by
  have : IsDomain O := Trait.dom (K := K)
  refine eq_dense (r ≫ U.f) hπ p u₁ u₂ (h₁.trans h₂.symm) ?_
  refine eq_over p Zc _ _ (by rw [Category.assoc, Category.assoc, h₁, h₂]) fun d ↦ ?_
  show p (u₁ d.1) ∈ Zc
  have e : p (u₁ d.1) = r d.1 := by rw [← Scheme.Hom.comp_apply, h₁]
  rw [e]
  apply hZπ
  have h : d.1 ∈ (r ≫ U.f) ⁻¹ᵁ (Sp O).basicOpen (gf π) := by rw [← basicOpen_fn]; exact d.2
  exact h

variable (σ : Γ(U.M, ⊤)) (t : O) (C : Ch W 2 0 0) (hC : C.IsUniversalBlowup p ![σ, globalConstant U.f t] Fin.elim0)

include hC hπ hZπ in
theorem exLift {T : SmallScheme₂} (q : T ⟶ U.M) [Flat (q ≫ U.f)] (hD : LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t) :
    ∃ u : T ⟶ W, u ≫ p = q := by
  choose V u hx hu using exists_local_lift_blowUp U p σ t C hC q hD
  let 𝒰 : T.OpenCover := {
    I₀ := T, X i := V i, f i := (V i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ⟨x, by simpa using hx x⟩, inferInstance⟩ }
  have compat : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ u x = pullback.snd (𝒰.f x) (𝒰.f y) ≫ u y := by
    intro x y
    have : Flat ((pullback.fst (𝒰.f x) (𝒰.f y) ≫ (V x).ι ≫ q) ≫ U.f) := by
      simp only [Category.assoc]; infer_instance
    refine blowUp_hom_ext_of_flat U p Zc hπ hZπ (pullback.fst (𝒰.f x) (𝒰.f y) ≫ (V x).ι ≫ q) _ _ (by rw [Category.assoc, hu]) ?_
    rw [Category.assoc, hu, ← Category.assoc, ← Category.assoc]
    congr 1
    exact pullback.condition.symm
  refine ⟨𝒰.glueMorphisms u compat, Scheme.Cover.hom_ext 𝒰 _ _ fun x ↦ ?_⟩
  rw [Scheme.Cover.ι_glueMorphisms_assoc]
  exact hu x

include hπ in
theorem factorB {T : SmallScheme₂} (q : T ⟶ U.M) [Flat (q ≫ U.f)] (u : T ⟶ W) (hu : u ≫ p = q) :
    (bι U p π).ker ≤ u.ker := by
  have : IsDomain O := Trait.dom (K := K)
  set D := T.basicOpen (fn (q ≫ U.f) (gf π))
  have hr : Set.range (D.ι ≫ u) ⊆ Set.range (BlowUpGenericLocus U p π).ι := by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, mem_blowUpGenericLocus]
    have e : (p ≫ U.f) ((D.ι ≫ u) d) = (q ≫ U.f) d.1 := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, reassoc_of% hu]; rfl
    rw [e]
    have h : d.1 ∈ (q ≫ U.f) ⁻¹ᵁ (Sp O).basicOpen (gf π) := by rw [← basicOpen_fn]; exact d.2
    exact h
  have h1 : (bι U p π).ker = (BlowUpGenericLocus U p π).ι.ker := Scheme.IdealSheafData.ker_subschemeι _
  have h2 : (D.ι ≫ u).ker = u.ker := by
    rw [← Scheme.IdealSheafData.map_ker, basicOpen_incl_ker_eq_bot (q ≫ U.f) hπ, Scheme.IdealSheafData.map_bot]
  rw [h1, ← h2, ← IsOpenImmersion.lift_fac (BlowUpGenericLocus U p π).ι (D.ι ≫ u) hr]
  exact Scheme.Hom.le_ker_comp _ _

include hC hπ hZπ in
theorem existsUnique_lift_blowUpClosure {T : SmallScheme₂} (q : T ⟶ U.M) [Flat (q ≫ U.f)] (hD : LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t) :
    ∃! q' : T ⟶ (BlowUpGenericLocus U p π).ι.image, q' ≫ (bι U p π ≫ p) = q := by
  obtain ⟨u, hu⟩ := exLift U p Zc hπ hZπ σ t C hC q hD
  refine ⟨IsClosedImmersion.lift (bι U p π) u (factorB U p hπ q u hu), ?_, fun q₁ h₁ ↦ ?_⟩
  · show _ ≫ bι U p π ≫ p = q
    rw [← Category.assoc, IsClosedImmersion.lift_fac, hu]
  · rw [← cancel_mono (bι U p π), IsClosedImmersion.lift_fac]
    exact blowUp_hom_ext_of_flat U p Zc hπ hZπ q _ _ (by rw [Category.assoc]; exact h₁) hu
end BlowupUniversalProperty
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupFlatness
open EtaleDuality EtaleDuality.FunctionPullbackUnits FlatTorsionFree TraitGenericPointRange EqualityOnDenseOpen BlowupGenericClosure
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem unitLE {X : SmallScheme₂} (h : X ⟶ Sp O) (a : O) (H : ∀ x, h x ∈ (Sp O).basicOpen (gf a)) (V : X.Opens)
    (e : V ≤ h ⁻¹ᵁ ⊤) : IsUnit ((h.appLE ⊤ V e).hom (gf a)) := by
  have hu : IsUnit (fn h (gf a)) := (isUnit_fn h _).2 H
  simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  exact hu.map _

variable (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) [QuasiCompact p] [IsSeparated p] [LocallyOfFiniteType p]

theorem flatB (ν : TraitValuation O) {π : O} (hπ : π ≠ 0) (hv : ν.v π = 1) : Flat (bf U p π) := by
  have : IsDomain O := Trait.dom (K := K)
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat)
    (fun U' : W.affineOpens ↦ (⟨bι U p π ⁻¹ᵁ U'.1, U'.2.preimage _⟩ : (BlowUpGenericLocus U p π).ι.image.affineOpens)) ?_ fun U' ↦ ?_
  · change ⨆ U' : W.affineOpens, bι U p π ⁻¹ᵁ U'.1 = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]; rfl
  set V' := bι U p π ⁻¹ᵁ U'.1
  have e : ((bf U p π).appLE ⊤ V' le_top).hom = (oV (bf U p π) V').comp (Scheme.ΓSpecIso (.of O)).hom.hom := by
    ext x; simp [oV]
  change ((bf U p π).appLE ⊤ V' le_top).hom.Flat
  rw [e]
  refine RingHom.Flat.comp (RingHom.Flat.of_bijective ?_) ?_
  · exact (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.bijective
  letI := (oV (bf U p π) V').toAlgebra
  change Module.Flat O Γ((BlowUpGenericLocus U p π).ι.image, V')
  refine flat_of_torsionFree ν _ fun a s ha hs ↦ ?_
  rw [Algebra.smul_def] at hs
  change oV (bf U p π) V' a * s = 0 at hs
  have inj := (BlowUpGenericLocus U p π).ι.toImage_app_injective U'
  set τ := ((BlowUpGenericLocus U p π).ι.toImage.app V').hom
  have hτ : τ (oV (bf U p π) V' a) =
      (((BlowUpGenericLocus U p π).ι.toImage ≫ bf U p π).appLE ⊤ ((BlowUpGenericLocus U p π).ι.toImage ⁻¹ᵁ V') le_top).hom (gf a) := by
    rw [← Scheme.Hom.appLE_comp_appLE _ _ ⊤ V' _ le_top le_rfl]
    simp only [τ, oV, Scheme.Hom.app_eq_appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  have hU : IsUnit (τ (oV (bf U p π) V' a)) := by
    rw [hτ]
    refine unitLE _ a (fun x ↦ ?_) _ _
    have e1 : ((BlowUpGenericLocus U p π).ι.toImage ≫ bf U p π) x = (p ≫ U.f) x.1 := by
      rw [bf, Scheme.Hom.toImage_imageι_assoc]; rfl
    rw [e1]
    exact dPi ν hπ hv a ha ((mem_blowUpGenericLocus U p π x.1).1 x.2)
  apply inj
  rw [map_zero]
  have h2 := congrArg τ hs
  rw [map_mul, map_zero] at h2
  exact (hU.mul_right_eq_zero).1 h2
end BlowupFlatness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupClosureDivisibility
open EtaleDuality EtaleDuality.FunctionPullbackUnits ChartDivisibilityExistence FlatTorsionFree TraitGenericPointRange BlowupGenericClosure BlowupModification BlowupFlatness BlowupUniversalProperty
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem locallyComparable_blowUpClosure (U : IntegralModel₂ O K) {W : SmallScheme₂} (p : W ⟶ U.M) (σ : Γ(U.M, ⊤)) (t : O) (C : Ch W 2 0 0)
    (hC : C.IsUniversalBlowup p ![σ, globalConstant U.f t] Fin.elim0) (π : O) :
    LocallyDvdComparable (bf U p π) (fn (bι U p π ≫ p) σ) t := by
  intro x
  obtain ⟨V0, hx, hd⟩ := naiveBlowUp_locally_dvd_or_dvd C hC (bι U p π x)
  refine ⟨bι U p π ⁻¹ᵁ V0, hx, ?_⟩
  have key : ∀ s : Γ(W, ⊤), (BlowUpGenericLocus U p π).ι.image.presheaf.map (homOfLE (le_top : bι U p π ⁻¹ᵁ V0 ≤ ⊤)).op
      (fn (bι U p π) s) = ((bι U p π).app V0) (W.presheaf.map (homOfLE (le_top : V0 ≤ ⊤)).op s) := by
    intro s
    rw [← CommRingCat.comp_apply (W.presheaf.map _) ((bι U p π).app V0), Scheme.Hom.naturality]
    rfl
  have e1 : fn (bι U p π ≫ p) σ = fn (bι U p π) (fn p σ) := _root_.EtaleDuality.FunctionPullbackUnits.fn_comp _ _ _
  have e2 : globalConstant (bf U p π) t = fn (bι U p π) (fn p (globalConstant U.f t)) := by
    show fn (bι U p π ≫ p ≫ U.f) (gf t) = _
    rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp]; rfl
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hd
  rw [e1, e2, key, key]
  rcases hd with hd | hd
  · exact Or.inl (map_dvd _ hd)
  · exact Or.inr (map_dvd _ hd)
end BlowupClosureDivisibility
open ChartDivisibilityExistence FlatTorsionFree TraitGenericPointRange BlowupGenericClosure BlowupModification BlowupFlatness BlowupUniversalProperty BlowupClosureDivisibility EtaleDuality EtaleDuality.FunctionPullbackUnits

theorem affineBlowupFlatPartUniversal_holds (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] : AffineBlowupFlatPartUniversal Λ l := by
  intro O K _ _ _ _ _ hl _ ν U _ σ t t₀ ht ht₀ hσ
  have : IsDomain O := Trait.dom (K := K)
  obtain ⟨π, hπ, hπu, hv⟩ := piE ν
  have hn : IsUnit ((l ^ k : ℕ) : Γ(U.M, ⊤)) := by
    have h1 := hl.map (U.f.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom)
    rw [map_natCast] at h1
    rw [Nat.cast_pow]
    exact h1.pow k
  obtain ⟨W, p, C, hC, hPr, hpbc, hqc, hsep, hloft, hiso⟩ := exW Λ hn ![σ, globalConstant U.f t]
  let Zc : U.M.Opens := U.M.basicOpen σ ⊔ U.M.basicOpen (globalConstant U.f t)
  have hZ : (Zc : Set U.M) = (Zer ![σ, globalConstant U.f t])ᶜ := by
    ext x
    simp only [Zc, TopologicalSpace.Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Set.mem_compl_iff, Zer,
      Set.mem_setOf_eq, not_forall, not_not, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have : IsIso (p ∣_ Zc) := hiso Zc hZ
  have hZπ : ∀ z, U.f z ∈ (Sp O).basicOpen (gf π) → z ∈ Zc := by
    intro z hz
    have h1 : U.f z ∈ (Sp O).basicOpen (gf t₀) := dPi ν hπ hv t₀ ht₀ hz
    have h2 : z ∈ U.M.basicOpen (fn U.f (gf t₀)) := by rw [basicOpen_fn]; exact h1
    obtain ⟨c, hc⟩ := hσ
    change z ∈ U.M.basicOpen (globalConstant U.f t₀) at h2
    rw [hc, Scheme.basicOpen_mul] at h2
    exact Or.inl h2.1
  have hZ' : ∀ w, U.g w ∈ Zc := fun w ↦ hZπ _ (by
    have e : U.f (U.g w) = specMapOfRingHom₂ (algebraMap O K) (U.fG w) := by
      rw [← Scheme.Hom.comp_apply, U.sq.w]; rfl
    rw [e]; exact genericPoint_mem_basicOpen π hπ _)
  refine ⟨blowUpClosureModification U p Zc hZ' hpbc hπ hπu, locallyComparable_blowUpClosure U p σ t C hC π, fun T q hf hD ↦ ?_, flatB U p ν hπ hv⟩
  have : Flat (q ≫ U.f) := hf
  exact existsUnique_lift_blowUpClosure U p Zc hπ hZπ σ t C hC q hD
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupChartEquation
open EtaleDuality EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]

abbrev sectionConstPair (σ : A) (t : O) : Fin 2 → Γ(Sp A, ⊤) := ![gf σ, gf (algebraMap O A t)]

def blowUpChartRingHom {W : SmallScheme₂} {p : W ⟶ Sp A} (C : Ch W 2 0 0) (i : Fin 2) : A →+* Γ(C.A i, ⊤) :=
  (C.j i ≫ p).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

theorem blowUpChartRingHom_apply {W : SmallScheme₂} {p : W ⟶ Sp A} (C : Ch W 2 0 0) (i : Fin 2) (a : A) :
    blowUpChartRingHom (p := p) C i a = fn (C.j i ≫ p) (gf a) := rfl

theorem chart_transition_mul_eq {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} {C : Ch W 2 0 0}
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : C.c 0 1 * blowUpChartRingHom (p := p) C 0 σ = blowUpChartRingHom (p := p) C 0 (algebraMap O A t) :=
  (hW.1 0).2.1 1

def chartRingHom₂ {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : NCh A σ t →+* Γ(C.A 0, ⊤) :=
  _root_.Ideal.Quotient.lift _ (Polynomial.eval₂RingHom (blowUpChartRingHom (p := p) C 0) (C.c 0 1)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [mul_comm (blowUpChartRingHom C 0 σ), chart_transition_mul_eq hW, sub_self, mul_zero])

theorem chartRingHom₂_C {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) (a : A) : chartRingHom₂ C hW (algebraMap A (NCh A σ t) a) = blowUpChartRingHom (p := p) C 0 a := by
  change chartRingHom₂ C hW (Ideal.Quotient.mk _ (Polynomial.C a)) = _
  simp [chartRingHom₂]

theorem chartRingHom₂_X {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : chartRingHom₂ C hW (Ideal.Quotient.mk _ Polynomial.X) = C.c 0 1 := by
  simp [chartRingHom₂]

def chM {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : C.A 0 ⟶ Sp (NCh A σ t) :=
  (C.A 0).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartRingHom₂ C hW))

theorem chartMap_pullback_function {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) (z : NCh A σ t) : fn (chM C hW) (gf z) = chartRingHom₂ C hW z :=
  fn_toSpecΓ _ z

theorem chartMap_comp_spec_algebraMap {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : chM C hW ≫ specMapOfRingHom₂ (algebraMap A (NCh A σ t)) = C.j 0 ≫ p := by
  refine hom_spec_ext_of_sections fun r ↦ ?_
  rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_comp, fn_specMap]
  change fn (chM C hW) (gf (algebraMap A (NCh A σ t) r)) = _
  rw [chartMap_pullback_function, chartRingHom₂_C, blowUpChartRingHom_apply]

theorem isClosedImmersion_chartMap {W : SmallScheme₂} {p : W ⟶ Sp A} {h : Fin 0 → Γ(Sp A, ⊤)} {σ : A} {t : O} (C : Ch W 2 0 0)
    (hW : C.IsUniversalBlowup p (sectionConstPair σ t) h) : IsClosedImmersion (chM C hW) := by
  refine BlowupProjective.closed_chart C hW 0 (chM C hW) (fun y ↦ ?_) (fun k ↦ ?_) (fun e ↦ e.elim0)
  · refine ⟨gf (algebraMap A (NCh A σ t) ((Scheme.ΓSpecIso (.of A)).hom y)), ?_⟩
    rw [chartMap_pullback_function, chartRingHom₂_C, blowUpChartRingHom_apply]
    simp [gf]
  · fin_cases k
    · refine ⟨1, ?_⟩
      rw [fn_one]
      exact ((hW.1 0).1).symm
    · exact ⟨gf (Ideal.Quotient.mk _ Polynomial.X), by rw [chartMap_pullback_function, chartRingHom₂_X]; rfl⟩
end BlowupChartEquation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace BlowupAffineChart
open EtaleDuality EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts BlowupChartEquation
variable {O : Type} [CommRing O] {S : SmallScheme₂} [IsAffine S] (h : S ⟶ Sp O) (σ : Γ(S, ⊤)) (t : O)

abbrev alg : Algebra O Γ(S, ⊤) := (h.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra

theorem chT {W : SmallScheme₂} {p : W ⟶ S} {C : Ch W 2 0 0} (hC : C.IsUniversalBlowup p ![σ, globalConstant h t] Fin.elim0) :
    letI := _root_.NearbyCycles.BlowupAffineChart.alg h
    ∃ C' : Ch W 2 0 0, C'.IsUniversalBlowup (p ≫ S.isoSpec.hom) (sectionConstPair σ t) Fin.elim0 := by
  letI := _root_.NearbyCycles.BlowupAffineChart.alg h
  have sq : IsPullback (𝟙 W) (p ≫ S.isoSpec.hom) p S.isoSpec.inv := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨C', hC'⟩ := stW.bc C sq hC
  refine ⟨C', ?_⟩
  have ef : pullbackSectionTuple S.isoSpec.inv ![σ, globalConstant h t] = sectionConstPair σ t := by
    funext i
    fin_cases i
    · exact AffineBlowupGenerators.fn_isoSpec_inv σ
    · exact AffineBlowupGenerators.fn_isoSpec_inv (globalConstant h t)
  have eh : pullbackSectionTuple S.isoSpec.inv (Fin.elim0 : Fin 0 → Γ(S, ⊤)) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [ef, eh] at hC'
  exact hC'

theorem fn_hom (y : Γ(S, ⊤)) : fn S.isoSpec.hom (gf y) = y := by
  have e : gf y = fn S.isoSpec.inv y := (AffineBlowupGenerators.fn_isoSpec_inv y).symm
  rw [e, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, Iso.hom_inv_id, _root_.EtaleDuality.FunctionPullbackUnits.fn_id]

theorem mem_chart_zero_of_isUnit {W : SmallScheme₂} {p : W ⟶ S} {C' : Ch W 2 0 0}
    (hC' : letI := _root_.NearbyCycles.BlowupAffineChart.alg h; C'.IsUniversalBlowup (p ≫ S.isoSpec.hom) (sectionConstPair σ t) Fin.elim0) (w : W) (hw : p w ∈ S.basicOpen σ) :
    w ∈ Set.range (C'.j 0) := by
  letI := _root_.NearbyCycles.BlowupAffineChart.alg h
  obtain ⟨i, y, rfl⟩ := C'.cov w
  fin_cases i
  · exact ⟨y, rfl⟩
  · have e := (hC'.1 1).2.1 0
    have e0 : fn (C'.j 1 ≫ p ≫ S.isoSpec.hom) (sectionConstPair σ t 0) = fn (C'.j 1 ≫ p) σ := by
      change fn (C'.j 1 ≫ p ≫ S.isoSpec.hom) (gf σ) = _
      rw [← Category.assoc, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp _ S.isoSpec.hom, fn_hom]
    have hy : y ∈ (C'.A 1).basicOpen (fn (C'.j 1 ≫ p) σ) := by rw [basicOpen_fn]; exact hw
    rw [← e0, ← e, Scheme.basicOpen_mul] at hy
    exact (C'.ov 1 0 y).2 hy.1

theorem chartB {W B : SmallScheme₂} {p : W ⟶ S} {C' : Ch W 2 0 0}
    (hC' : letI := _root_.NearbyCycles.BlowupAffineChart.alg h; C'.IsUniversalBlowup (p ≫ S.isoSpec.hom) (sectionConstPair σ t) Fin.elim0) (ι : B ⟶ W) [IsClosedImmersion ι] :
    letI := _root_.NearbyCycles.BlowupAffineChart.alg h
    ∃ m : ((ι ⁻¹ᵁ (C'.j 0).opensRange : B.Opens) : SmallScheme₂) ⟶ Sp (NCh Γ(S, ⊤) σ t), IsClosedImmersion m ∧
      m ≫ specMapOfRingHom₂ (algebraMap Γ(S, ⊤) (NCh Γ(S, ⊤) σ t)) = (ι ⁻¹ᵁ (C'.j 0).opensRange).ι ≫ ι ≫ p ≫ S.isoSpec.hom := by
  letI := _root_.NearbyCycles.BlowupAffineChart.alg h
  refine ⟨(ι ∣_ (C'.j 0).opensRange) ≫ (C'.j 0).isoOpensRange.inv ≫ chM C' hC', ?_, ?_⟩
  · have : IsClosedImmersion (ι ∣_ (C'.j 0).opensRange) := IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) (f := ι) inferInstance _
    have := isClosedImmersion_chartMap C' hC'
    infer_instance
  · rw [Category.assoc, Category.assoc, chartMap_comp_spec_algebraMap, Scheme.Hom.isoOpensRange_inv_comp_assoc, morphismRestrict_ι_assoc]
end BlowupAffineChart
end NearbyCycles
end
end

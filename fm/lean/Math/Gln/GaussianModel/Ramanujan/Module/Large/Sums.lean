import Gln.GaussianModel.Ramanujan.Module.Large.Koszul
import Gln.GaussianModel.Ramanujan.Module.Large.ExactSums
import Gln.GaussianModel.Ramanujan.Stability.Sums
import Mathlib.Algebra.Category.ModuleCat.AB

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Pairing
open Serre (IsoMod isoMod_family)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] {ι : Type}

instance : HasExactColimitsOfShape (Discrete ι) (GrMod 𝒜 (ModuleCat.{0} R)) :=
  ⟨GrMod.preservesFiniteLimits _ fun _ => ⟨fun _ _ _ => preservesLimitsOfShape_of_natIso (preservesColimitNatIso _).symm⟩⟩

instance : HasExactLimitsOfShape (Discrete ι) (GrMod 𝒜 (ModuleCat.{0} R)) :=
  ⟨GrMod.preservesFiniteColimits _ fun _ => ⟨fun _ _ _ => preservesColimitsOfShape_of_natIso (preservesLimitNatIso _).symm⟩⟩

section
variable {R} (F : Discrete ι ⥤ GrMod 𝒜 (ModuleCat.{0} R))

theorem iSup_range_tot : ⨆ j, (Tot.map (colimit.ι F j)).range = ⊤ := Submodule.eq_top_iff'.2 <| Tot.induction (fun a m =>
  ((iSup_range_of_isColimit (isColimitOfPreserves (GrMod.eval 𝒜 _ a) (colimit.isColimit F))).ge.trans (iSup_le fun j => by
    rintro _ ⟨m, rfl⟩; exact Submodule.mem_iSup_of_mem j ⟨_, Tot.map_of (colimit.ι F j) m⟩) :
      _ ≤ (⨆ j, (Tot.map (colimit.ι F j)).range).comap (Tot.of _ a)) (x := m) trivial) fun _ _ => add_mem

theorem nilp_colimit {y : B} (h : ∀ j, nilp R y (F.obj j)) : nilp R y (colimit F) := nilp_iff.2 fun t =>
  ((iSup_range_tot F).ge.trans (iSup_le fun j => by
    rintro _ ⟨m, rfl⟩; exact (nilp_iff.1 (h j) m).imp fun _ e => by rw [← Tot.map_smul, e, map_zero]) : _ ≤ tors R _ y) (x := t) trivial

theorem faint_colimit [BigLength R] {y : B} (h : ∀ j, faint 𝒜 R y (F.obj j)) : faint 𝒜 R y (colimit F) := by
  let f j := (tors R _ y).mapQ (tors R _ y) (Tot.map (colimit.ι F j)) fun _ h => h.imp fun _ e => by rw [← Tot.map_smul, e, map_zero]
  have : ⊤ ≤ ⨆ j, (f j).range := by
    rw [← Submodule.range_mkQ, ← Submodule.map_top, ← iSup_range_tot, Submodule.map_iSup]
    exact iSup_mono fun j => by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨Submodule.mkQ _ m, rfl⟩
  exact nonpos_iff_eq_zero.1 (moduleLength_top.ge.trans ((moduleLength_mono this).trans ((moduleLength_iSup_le _).trans
    ((ENNReal.tsum_le_tsum fun _ => moduleLength_range_le _).trans (ENNReal.tsum_eq_zero.2 h).le))))

attribute [local instance] HasDerivedCategory.standard

theorem saturated_sigma_cech (K : ι → GradedComplex 𝒜 R) (a) : 𝔸.Saturated (∐ fun i => (𝔸.cech R).obj (K i)) a := by
  have := Serre.hasCoproducts (ι := ι) (DerivedCategory.Q (C := GrMod 𝒜 (ModuleCat.{0} R)))
  have e (K : ι → GradedComplex 𝒜 R) := (𝔸.loc R).prop_iff_of_iso (PreservesCoproduct.iso DerivedCategory.Q K)
  refine 𝔸.saturated_of_loc ((e _).2 ?_) a
  unfold cech
  rw [List.ofFn_eq_map]
  induction List.finRange (r + 1) with
  | nil =>
    exact ObjectProperty.prop_of_isZero _ ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun _ => (DerivedCategory.Q.map_isZero (isZero_zero _)).eq_of_src ..))
  | cons k l ih =>
    have c (K : ι → GradedComplex 𝒜 R) := (e fun i => ((𝔸.form k).awayComplex R).F.obj (K i)).1 <| 𝔸.loc_of_inverts (𝔸.form k) (fun _ t => t k) fun n a b e =>
      let τ : HomologicalComplex.eval _ (.up ℤ) n ⋙ GrMod.eval 𝒜 (ModuleCat.{0} R) a ⟶ HomologicalComplex.eval _ _ n ⋙ GrMod.eval 𝒜 _ b :=
        ⟨fun K => (K.X n).act a b (𝔸.x k), fun _ _ f => ((f.f n).comm ..).symm⟩
      have : IsIso (Functor.whiskerLeft (Discrete.functor fun i => ((𝔸.form k).awayComplex R).F.obj (K i)) τ) :=
        (NatTrans.isIso_iff_isIso_app _).2 fun _ => (𝔸.form k).inverts_away _ a b e
      isIso_app_coconePt_of_preservesColimit _ τ _ (colimit.isColimit (Discrete.functor fun i => ((𝔸.form k).awayComplex R).F.obj (K i)))
    exact (𝔸.loc R).ext_of_isTriangulatedClosed₁ _ (IsTri.sigma fun i => Serre.isTri_cocone ((Cech.on R (l.map 𝔸.form)).diff ((𝔸.form k).awayComplex R) (K i))).choose_spec
      ((IsTri.sigma fun i => Serre.isTri_inl ((Cech.on R (l.map 𝔸.form)).F.obj (K i)) (((𝔸.form k).awayComplex R).F.obj (K i))).isExt.prop₂ _ ih (c _)) (c _)

theorem saturated_pi {K : ι → GradedComplex 𝒜 R} (h : ∀ n a, 𝔸.Saturated (K n) a) (a) : 𝔸.Saturated (∏ᶜ K) a :=
  𝔸.saturated_of_loc (fun _ _ t => (isLimitOfPreserves DerivedCategory.Q (productIsProduct K)).hom_ext fun i =>
    (loc_of_saturated (h i.as) _ t).trans zero_comp.symm) a
end

theorem preserves_of_replace {C D : Type*} [Category C] [Category D] [HasCoproductsOfShape ι C] [HasCoproductsOfShape ι D] {P H : C ⥤ D}
    [PreservesColimitsOfShape (Discrete ι) P] (τ : P ⟶ H) {K L : ι → C} (s : ∀ i, K i ⟶ L i) (_ : ∀ i, IsIso (H.map (s i))) (_ : ∀ i, IsIso (τ.app (L i)))
    (_ : IsIso (H.map (Limits.Sigma.map s))) (_ : IsIso (τ.app (∐ L))) : PreservesColimit (Discrete.functor K) H :=
  have : IsIso (sigmaComparison H L) := .of_isIso_fac_left (f := Limits.Sigma.map fun i => τ.app (L i)) (h := sigmaComparison P L ≫ τ.app _)
    (Sigma.hom_ext _ _ (by simp))
  have : IsIso (sigmaComparison H K) := .of_isIso_fac_right (f := H.map (Limits.Sigma.map s))
    (h := Limits.Sigma.map (fun i => H.map (s i)) ≫ sigmaComparison H L) (Sigma.hom_ext _ _ fun _ => by rw [ι_comp_sigmaComparison_assoc, ← H.map_comp]; simp)
  PreservesCoproduct.of_iso_comparison H K

variable {R} in
theorem isoMod_sigma {K L : ι → GradedComplex 𝒜 R} (f : ∀ i, K i ⟶ L i) (h : ∀ i, IsoMod (𝔸.torsion R) (f i)) : IsoMod (𝔸.torsion R) (Limits.Sigma.map f) :=
  isoMod_family (P := 𝔸.torsion R) (S := colim) (T := colim) (fun _ => preservesColimitNatIso _) (fun F h i => nilp_colimit F (h · i)) _ fun i => h i.as

instance (a j) : PreservesColimitsOfShape (Discrete ι) (𝔸.ComplexHypercohomology R a j) :=
  have _i (K : ι → GradedComplex 𝒜 R) := preserves_of_replace (𝔸.toH R a j) (K := K) (fun i => (𝔸.toCech R).app (K i)) (fun i => 𝔸.isIso_HC (𝔸.isoMod_toCech (K i)) a j)
    (fun i => 𝔸.saturated_cech (K i) a j) (𝔸.isIso_HC (𝔸.isoMod_sigma _ fun i => 𝔸.isoMod_toCech (K i)) a j) (𝔸.saturated_sigma_cech K a j)
  preservesColimitsOfShape_of_discrete _

theorem preservesLimit_HC (K : ι → GradedComplex 𝒜 R) (h : ∀ n a, 𝔸.Saturated (K n) a) (a j) : PreservesLimit (Discrete.functor K) (𝔸.ComplexHypercohomology R a j) :=
  have key {P H : GradedComplex 𝒜 R ⥤ ModuleCat.{0} R} [PreservesLimitsOfShape (Discrete ι) P] (τ : P ⟶ H) (_ : ∀ i, IsIso (τ.app (K i))) (_ : IsIso (τ.app (∏ᶜ K))) :
      PreservesLimit (Discrete.functor K) H :=
    have : IsIso (piComparison H K) := .of_isIso_fac_left (f := τ.app _) (h := piComparison P K ≫ Limits.Pi.map fun i => τ.app (K i)) (Pi.hom_ext _ _ (by simp))
    PreservesProduct.of_iso_comparison H K
  key (𝔸.toH R a j) (h · a j) (𝔸.saturated_pi h a j)

variable [BigLength R]

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (𝔸.Q R) :=
  have i (K : ι → GradedComplex 𝒜 R) := Serre.preserves_sigma (𝔸.LargeLocalisation R) (𝔸.null R).trW K fun _ _ h => (isIso_Q_iff _).2 <|
    isoMod_family (P := 𝔸.negligible R) (fun _ => preservesColimitNatIso _) (fun F h i => faint_colimit F (h · i)) _ fun i => (isIso_Q_iff _).1 (h i.as)
  preservesColimitsOfShape_of_discrete _

variable {𝔸 R} in
attribute [local instance] HasDerivedCategory.standard in
theorem isoMod_nullParts {K L : GradedComplex 𝒜 R} (f : K ⟶ L) (h : ∀ a, 𝔸.Saturated K a) (h' : ∀ a, 𝔸.Saturated L a) (i : IsIso ((𝔸.Q R).map f)) :
    IsoMod (nullParts 𝒜 R) f := (Serre.isoMod_iff_cone f).2 fun j a =>
  (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app (CochainComplex.mappingCone f))).symm.trans <|
    (Large.cohomologyLength_of_saturated₂ ((saturated_three (Serre.isTri_cone f)).2.2 (h a) (h' a)) j).symm.trans (Large.isZero_iff.1 ((𝔸.isTri_cone f).isIso_left.1 i) a j)

variable {𝔸 R} in
theorem isIso_pi {K L : ℕ → GradedComplex 𝒜 R} (f : ∀ n, K n ⟶ L n) (h : ∀ n, IsoMod (nullParts 𝒜 R) (f n)) : IsIso ((𝔸.Q R).map (Limits.Pi.map f)) :=
  have : IsoMod (nullParts 𝒜 R) (Limits.Pi.map f) := isoMod_family (P := nullParts 𝒜 R) (S := lim) (T := lim) (fun _ => preservesLimitNatIso _) (fun F z a =>
    (objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso (Pi.isoLimit F).symm)).trans <| nonpos_iff_eq_zero.1 <|
      (objectLength_fan_le (isLimitOfHasProductOfPreservesLimit (GrMod.eval 𝒜 _ a) fun n => F.obj ⟨n⟩)).trans (ENNReal.tsum_eq_zero.2 fun n => z ⟨n⟩ a).le) _ fun n => h n.as
  (isIso_Q_iff _).2 fun j => (this j).imp negligible_of_null negligible_of_null

theorem preservesLimit_Q (K : ℕ → GradedComplex 𝒜 R) (h : ∀ n a, 𝔸.Saturated (K n) a) : PreservesLimit (Discrete.functor K) (𝔸.Q R) :=
  Serre.preserves_pi (𝔸.LargeLocalisation R) (𝔸.null R).trW K fun Y s i => ⟨fun n => (𝔸.cech R).obj (Y n), fun n => (𝔸.toCech R).app (Y n), inferInstance,
    isIso_pi _ fun n => isoMod_nullParts _ (h n) (𝔸.saturated_cech (Y n)) (by rw [Functor.map_comp]; exact IsIso.comp_isIso' (i n) inferInstance)⟩

instance : HasCoproducts.{0} (𝔸.Large R) := fun _ => Serre.hasCoproducts (𝔸.Q R)

instance : HasProductsOfShape ℕ (𝔸.Large R) := ⟨fun F => by
  choose K h e using fun n => (F.obj ⟨n⟩).exists_saturated
  have := 𝔸.preservesLimit_Q R K h
  exact hasLimit_of_iso (F := Discrete.functor K ⋙ 𝔸.Q R) (Discrete.natIso fun n => (e n.as).some.symm)⟩

variable {𝔸 R}

theorem preserves_derive {r' : ℕ} {𝔸' : Axes 𝒜' r'} {R' : Type} [Ring R'] [BigLength R'] (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜' (ModuleCat.{0} R'))
    [T.Additive] [Derives 𝔸 𝔸' T] (_ : PreservesColimitsOfShape (Discrete ι) T) : PreservesColimitsOfShape (Discrete ι) (derive 𝔸 𝔸' T) := ⟨fun {F} =>
  have ⟨K, ⟨e⟩⟩ := Serre.exists_family (𝔸.Q R) F
  have := preservesColimitsOfShape_of_natIso (J := Discrete ι) (deriveQ 𝔸 𝔸' T).symm
  have := preservesColimit_of_preserves_colimit_cocone (F := derive 𝔸 𝔸' T) (isColimitOfPreserves (𝔸.Q R) (coproductIsCoproduct K))
    (isColimitOfPreserves (𝔸.Q R ⋙ derive 𝔸 𝔸' T) (coproductIsCoproduct K))
  preservesColimit_of_iso_diagram _ e⟩

instance {𝔸' : Axes 𝒜' r} (φ : Hom 𝔸' 𝔸) (ι : Type) : PreservesColimitsOfShape (Discrete ι) (φ.push R) :=
  have := preserves_derive (𝔸 := 𝔸) (𝔸' := 𝔸') (ι := ι) (φ.res R) ⟨⟨fun h => ⟨GrMod.isColimit fun a => isColimitOfPreserves (GrMod.eval 𝒜 _ (φ.deg a)) h⟩⟩⟩
  preservesColimitsOfShape_of_natIso (φ.pushIso R).symm

namespace Large

theorem cohomologyLength_coprod_le {ι : Type} (E : ι → 𝔸.Large R) (a j) : hl (∐ E) a j ≤ ∑' i, (E i).hl a j :=
  ((cohomologyLength_congr₂ (Sigma.mapIso (fun i => (E i).complexIso) ≪≫ (PreservesCoproduct.iso (𝔸.Q R) _).symm) a j).trans (cohomologyLength_Qh_obj ..)).trans_le <|
    (objectLength_cofan_le (isColimitOfHasCoproductOfPreservesColimit (𝔸.ComplexHypercohomology R a j) _)).trans
      (ENNReal.tsum_le_tsum fun i => ((cohomologyLength_congr₂ (E i).complexIso a j).trans (cohomologyLength_Qh_obj ..)).ge)

theorem cohomologyLength_prod_le (E : ℕ → 𝔸.Large R) (a j) : hl (∏ᶜ E) a j ≤ ∑' i, (E i).hl a j := by
  choose K h e using fun n => (E n).exists_saturated
  have := 𝔸.preservesLimit_Q R K h
  have := 𝔸.preservesLimit_HC R K h a j
  exact ((cohomologyLength_congr₂ (Pi.mapIso (fun i => (e i).some) ≪≫ (PreservesProduct.iso (𝔸.Q R) K).symm) a j).trans (cohomologyLength_Qh_obj ..)).trans_le <|
    (objectLength_fan_le (isLimitOfHasProductOfPreservesLimit (𝔸.ComplexHypercohomology R a j) K)).trans (ENNReal.tsum_le_tsum fun i => ((cohomologyLength_congr₂ (e i).some a j).trans (cohomologyLength_Qh_obj ..)).ge)

end Large
end RamanujanBound.Axes

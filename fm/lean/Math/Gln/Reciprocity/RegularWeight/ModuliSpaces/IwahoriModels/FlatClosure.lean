import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FlatClosure
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace FlatClosureExistence

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDiscreteValuationRing R] in
theorem pullback_fractionRing_point_asIdeal_eq_bot {H : SmallScheme₄} (f : H ⟶ Sp R) (x : ↥(pullback f (spm (algebraMap R (FractionRing R))))) :
    (f.base ((pullback.fst f (spm (algebraMap R (FractionRing R)))).base x)).asIdeal = ⊥ := by
  have h1 : f.base ((pullback.fst f (spm (algebraMap R (FractionRing R)))).base x) =
      (spm (algebraMap R (FractionRing R))).base ((pullback.snd f (spm (algebraMap R (FractionRing R)))).base x) :=
    congrArg (fun h : pullback f (spm (algebraMap R (FractionRing R))) ⟶ Sp R => h.base x) pullback.condition
  rw [h1]
  change Ideal.comap (algebraMap R (FractionRing R)) _ = ⊥
  rw [@Ideal.eq_bot_of_prime (FractionRing R) _ _ ((pullback.snd f (spm (algebraMap R (FractionRing R)))).base x).isPrime]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))

theorem closure_ex {H : SmallScheme₄} (f : H ⟶ Sp R) [QuasiCompact f] [LocallyOfFiniteType f] (G : Set H)
    (hG : ∀ a b : H, a ⤳ b → (f.base a).asIdeal = ⊥ → (f.base b).asIdeal = ⊥ → (a ∈ G ↔ b ∈ G)) :
    ∃ (C : SmallScheme₄) (c : C ⟶ H), IsClosedImmersion c ∧ Flat (c ≫ f) ∧ IsReduced C ∧
      (∀ x : C, ((c ≫ f).base x).asIdeal = ⊥ → c.base x ∈ G) ∧
      (∀ (Ω : Type) [Field Ω] (p : Sp Ω ⟶ H) (s : R →+* Ω), Function.Injective s → p ≫ f = spm s →
        p.base (closedPoint Ω) ∈ G → ∃ z : Sp Ω ⟶ C, z ≫ c = p) ∧
      (∀ x : C, ∃ y : C, y ⤳ x ∧ ((c ≫ f).base y).asIdeal = ⊥) ∧
      ∀ U : C.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(C, U)
        (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ (c ≫ f).appLE ⊤ U le_top).hom)
          (nonZeroDivisors R)))) := by
  let K := FractionRing R
  let a := spm (algebraMap R K)
  have hC : IsClopen ((pullback.fst f a).base ⁻¹' G) := by
    haveI : LocallyOfFiniteType (pullback.snd f a) := inferInstance
    haveI : QuasiCompact (pullback.snd f a) := inferInstance
    haveI : IsLocallyNoetherian (pullback f a) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f a)
    haveI : CompactSpace ↥(pullback f a) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f a)
    haveI : IsNoetherian (pullback f a) := {}
    exact MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.clopen_of_stable _ fun x y h =>
      hG _ _ (h.map (pullback.fst f a).continuous) (pullback_fractionRing_point_asIdeal_eq_bot f x) (pullback_fractionRing_point_asIdeal_eq_bot f y)
  obtain ⟨Z, ι, hι, hZ, hιC, hlift⟩ := _root_.UnitaryShimuraModels.ShimuraModelExistence.redSub _ _ hC
  have hcond : (ι ≫ pullback.fst f a) ≫ f = (ι ≫ pullback.snd f a) ≫ a := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hlift_eq : pullback.lift _ _ hcond = ι := pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨C, c, j, hc, hjc, hpb, hflat⟩ := (_root_.UnitaryShimuraModels.clos_holds R K).1 H Z f (ι ≫ pullback.snd f a) (ι ≫ pullback.fst f a)
    hcond (by rw [hlift_eq]; exact hι)
  haveI : Flat (c ≫ f) := hflat
  obtain ⟨-, hgen, hred, hinj⟩ := (_root_.UnitaryShimuraModels.clos_holds R K).2 C Z (c ≫ f) _ j hpb
  have hgood : ∀ x : C, ((c ≫ f).base x).asIdeal = ⊥ → c.base x ∈ G := by
    intro x hx
    obtain ⟨y, hyx, hy⟩ := hgen x
    obtain ⟨z, rfl⟩ := _root_.UnitaryShimuraModels.ShimuraModelExistence.exists_preimage_of_genericFibre hpb y hy
    refine (hG _ _ (hyx.map c.continuous) hy hx).1 ?_
    have h1 : ι.base z ∈ (pullback.fst f a).base ⁻¹' G := by rw [← hιC]; exact ⟨z, rfl⟩
    have h2 : c.base (j.base z) = (pullback.fst f a).base (ι.base z) :=
      congrArg (fun h : Z ⟶ H => h.base z) hjc
    rw [h2]; exact h1
  refine ⟨C, c, hc, hflat, hred hZ, hgood, ?_, hgen, hinj⟩
  intro Ω _ p s hs hp hpG
  let σ : K →+* Ω := IsFractionRing.lift hs
  have hσ : σ.comp (algebraMap R K) = s := RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r
  have hsA : spm s = spm σ ≫ a := by rw [← hσ]; simp [spm, a]
  let q := pullback.lift (f := f) (g := a) p (spm σ) (by rw [hp, hsA])
  have hq : q ≫ pullback.fst f a = p := pullback.lift_fst _ _ _
  obtain ⟨z, hz⟩ := hlift Ω q (by
    change (pullback.fst f a).base (q.base _) ∈ G
    have : (pullback.fst f a).base (q.base (closedPoint Ω)) = p.base (closedPoint Ω) :=
      congrArg (fun h : Sp Ω ⟶ H => h.base (closedPoint Ω)) hq
    rw [this]; exact hpG)
  exact ⟨z ≫ j, by rw [Category.assoc, hjc, ← Category.assoc, hz, hq]⟩

end FlatClosureExistence
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
namespace GenericallyEtaleClosure

theorem red_of_etale {K : Type} [Field K] {Z : SmallScheme₄} (f : Z ⟶ Sp K) [Etale f] : IsReduced Z := by
  have : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x => by
    obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    have h1 : RingHom.Etale (f.appLE ⊤ W le_top).hom :=
      HasRingHomProperty.appLE @Etale f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ _
    let e : K ≃+* Γ(Sp K, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm
    let φ : K →+* Γ(Z, W) := (f.appLE ⊤ W le_top).hom.comp e.toRingHom
    have h2 : φ.Etale := RingHom.Etale.respectsIso.2 _ e h1
    letI := φ.toAlgebra
    haveI : Algebra.Etale K Γ(Z, W) := h2
    haveI : _root_.IsReduced Γ(Z, W) := Algebra.FormallyUnramified.isReduced_of_field K _
    let := TopCat.Presheaf.algebra_section_stalk Z.presheaf (⟨x, hx⟩ : W)
    have := hW.isLocalization_stalk ⟨x, hx⟩
    exact isReduced_localizationPreserves (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ inferInstance
  exact isReduced_of_isReduced_stalk Z

theorem geomRed_of_etale {X Y : SmallScheme₄} (d : X ⟶ Y) [Etale d] : GeometricallyReduced d := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  haveI : Etale snd := MorphismProperty.of_isPullback h (inferInstance : Etale d)
  exact red_of_etale snd

theorem etale_of_clopen {Z H : SmallScheme₄} (j : Z ⟶ H) [IsClosedImmersion j] [IsReduced H]
    (ho : IsOpen (Set.range j.base)) : Etale j := by
  let U : H.Opens := ⟨_, ho⟩
  have hU : j ⁻¹ᵁ U = ⊤ := by
    ext x; simp [U]
  haveI : Surjective (j ∣_ U) := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := y.2
    refine ⟨⟨x, show j.base x ∈ U from hx ▸ y.2⟩, ?_⟩
    apply Subtype.ext
    exact (morphismRestrict_base_coe j U _).trans hx
  haveI : IsIso (j ∣_ U) := isIso_of_isClosedImmersion_of_surjective _
  haveI : IsIso (j ⁻¹ᵁ U).ι := by rw [hU]; exact (Scheme.topIso _).isIso_hom
  have e : (j ⁻¹ᵁ U).ι ≫ j = (j ∣_ U) ≫ U.ι := (morphismRestrict_ι j U).symm
  haveI : Etale ((j ⁻¹ᵁ U).ι ≫ j) := by rw [e]; infer_instance
  have e2 : j = inv (j ⁻¹ᵁ U).ι ≫ ((j ⁻¹ᵁ U).ι ≫ j) := by simp
  rw [e2]
  infer_instance

theorem genEt_of_genericFibre_specialisation_stable {c : AllPlacesAboveLSetting} {H Y : SmallScheme₄} (m : H ⟶ Y) (f : Y ⟶ Sp c.O₀) [IsReduced Y] [LocallyOfFiniteType f]
    [QuasiCompact (m ≫ f)] [LocallyOfFiniteType (m ≫ f)] (hm : GenEt c m f) {C : SmallScheme₄} (i : C ⟶ H)
    [IsClosedImmersion i] [IsReduced C]
    (hst : ∀ a b : H, a ⤳ b → ((m ≫ f).base a).asIdeal = ⊥ → ((m ≫ f).base b).asIdeal = ⊥ →
      (a ∈ Set.range i.base ↔ b ∈ Set.range i.base)) : GenEt c i (m ≫ f) := by
  let a := spm (algebraMap c.O₀ (FractionRing c.O₀))
  have hY : IsPullback (pullback.fst f a) (pullback.snd f a) f a := IsPullback.of_hasPullback _ _
  have hH : IsPullback (pullback.fst (m ≫ f) a) (pullback.snd (m ≫ f) a) (m ≫ f) a := IsPullback.of_hasPullback _ _
  let d₀ : pullback (m ≫ f) a ⟶ pullback f a :=
    hY.lift (pullback.fst (m ≫ f) a ≫ m) (pullback.snd (m ≫ f) a) (by rw [Category.assoc, hH.w])
  have hd₁ : d₀ ≫ pullback.snd f a = pullback.snd (m ≫ f) a := hY.lift_snd _ _ _
  have hd₂ : d₀ ≫ pullback.fst f a = pullback.fst (m ≫ f) a ≫ m := hY.lift_fst _ _ _
  have hsq : IsPullback (pullback.fst (m ≫ f) a) d₀ m (pullback.fst f a) :=
    IsPullback.of_bot (by rw [hd₁]; exact hH) hd₂.symm hY
  haveI : CharZero (FractionRing c.O₀) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective c.O₀ (FractionRing c.O₀))
  obtain ⟨-, het⟩ := hm (FractionRing c.O₀) (algebraMap c.O₀ (FractionRing c.O₀)) _ _ _ _ _ _
    (IsFractionRing.injective _ _) hY hsq
  haveI : Etale d₀ := het
  haveI : IsReduced (pullback f a) := UnitaryShimuraModels.ShimuraModelExistence.redLoc c.O₀ (FractionRing c.O₀) (nonZeroDivisors c.O₀) Y _ f
    (pullback.fst f a) (pullback.snd f a) hY ‹_›
  haveI : IsLocallyNoetherian (pullback f a) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f a)
  haveI : GeometricallyReduced d₀ := geomRed_of_etale d₀
  haveI : IsReduced (pullback (m ≫ f) a) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian d₀
  let gH := pullback.fst (m ≫ f) a
  have hC : IsPullback (pullback.fst i gH) (pullback.snd i gH) i gH := IsPullback.of_hasPullback _ _
  let iK := pullback.snd i gH
  have hR : Set.range iK.base = gH.base ⁻¹' Set.range i.base := Scheme.Pullback.range_snd i gH
  haveI : IsLocallyNoetherian (pullback (m ≫ f) a) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (m ≫ f) a)
  haveI : CompactSpace ↥(pullback (m ≫ f) a) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (m ≫ f) a)
  haveI : IsNoetherian (pullback (m ≫ f) a) := {}
  have hclo : IsClopen (Set.range iK.base) := MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.clopen_of_stable _ fun x y h => by
    rw [hR]
    exact hst _ _ (h.map gH.continuous) (FlatClosureExistence.pullback_fractionRing_point_asIdeal_eq_bot (m ≫ f) x) (FlatClosureExistence.pullback_fractionRing_point_asIdeal_eq_bot (m ≫ f) y)
  haveI : Etale iK := etale_of_clopen iK hclo.isOpen
  intro K _ _ s Xe Ce g fe gC d hs hX hCe
  let σ : FractionRing c.O₀ →+* K := IsFractionRing.lift hs
  have hσ : σ.comp (algebraMap c.O₀ (FractionRing c.O₀)) = s :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r
  have hsA : spm s = spm σ ≫ a := by rw [← hσ]; simp [spm, a]
  let k : Xe ⟶ pullback (m ≫ f) a := hH.lift g (fe ≫ spm σ) (by rw [hX.w, hsA, Category.assoc])
  have hk : g = k ≫ gH := (hH.lift_fst _ _ _).symm
  have big : IsPullback gC d i (k ≫ gH) := by rw [← hk]; exact hCe
  let e : Ce ⟶ pullback i gH := hC.lift gC (d ≫ k) (by rw [big.w, Category.assoc])
  have sq : IsPullback e d iK k := IsPullback.of_right (by rw [hC.lift_fst]; exact big) (hC.lift_snd _ _ _) hC
  exact ⟨MorphismProperty.of_isPullback sq inferInstance, MorphismProperty.of_isPullback sq inferInstance⟩

end GenericallyEtaleClosure
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open ModelFibreProductPoints
namespace EtaleSubscheme

theorem et_sub {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (W : CorrespondenceFibreProduct₃ c S) {C : SmallScheme₄} (i : C ⟶ W.C) [IsClosedImmersion i] [IsReduced C]
    (hst : ∀ a b : W.C, a ⤳ b → W.IsGen a → W.IsGen b → (a ∈ Set.range i.base ↔ b ∈ Set.range i.base)) :
    GenEt c (i ≫ W.π) c.S.f := by
  have := W.qc
  have := W.lft
  have : IsReduced c.S.X := c.S.red
  have := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.cx.S.π c.cx.S.qp
  have := c.cx.S.cl
  have : LocallyOfFiniteType c.S.f := inferInstanceAs (LocallyOfFiniteType (c.cx.S.c ≫ c.cx.S.π))
  exact GenericallyEtaleStability.genEt_comp i W.π c.S.f (GenericallyEtaleClosure.genEt_of_genericFibre_specialisation_stable W.π c.S.f W.et i hst) W.et

end EtaleSubscheme
end UnitaryVanishing
end
end

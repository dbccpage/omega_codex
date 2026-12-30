import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.Main
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps
namespace CoverProjectivityDimension
theorem weakLefschetzOfVanishing_of_conclusion (Λ : Type) [Field Λ] (l : ℕ) [EtaleCohomologyTheory.Coef Λ l 1] : EtaleDuality.ProjectivePairStatement Λ l := by
  obtain ⟨T⟩ := EtaleDuality.tensorDataExists_holds Λ
  exact EtaleDuality.v4_core T (EtaleDuality.fm1 T) (EtaleDuality.fm2 T (EtaleDuality.fm1 T)) (EtaleDuality.stBidOpen T (EtaleDuality.fm1 T) (EtaleDuality.fm2 T (EtaleDuality.fm1 T)) (EtaleDuality.cd Λ))
    (EtaleDuality.cd Λ) (EtaleDuality.mainDual Λ l) (EtaleDuality.stPure Λ l 1)
theorem isProj_comp {κ : Type} [CommRing κ] {X X' : SmallScheme₂} {hb : X ⟶ Sp κ} (hp : EtaleCohomologyTheory.IsProj hb) (ν : X' ⟶ X)
    [IsFinite ν] : EtaleCohomologyTheory.IsProj (ν ≫ hb) := by
  obtain ⟨M, i, hi, rfl⟩ := hp
  exact ⟨M, ν ≫ i, by have := hi; infer_instance, by simp⟩
theorem rationalPoint_eq_of_closedPoint_eq {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (y y' : Sp κ ⟶ X) (hy : y ≫ f = 𝟙 _)
    (hy' : y' ≫ f = 𝟙 _) (hp : y (IsLocalRing.closedPoint κ) = y' (IsLocalRing.closedPoint κ)) : y = y' := by
  apply (Scheme.SpecToEquivOfField κ X).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  refine ⟨hp, ?_⟩
  set p := y (IsLocalRing.closedPoint κ)
  set a := X.descResidueField (Scheme.stalkClosedPointTo y)
  set a' := (X.residueFieldCongr hp).hom ≫ X.descResidueField (Scheme.stalkClosedPointTo y')
  have ey : Spec.map a ≫ X.fromSpecResidueField p = y :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField κ X y
  have ey' : Spec.map a' ≫ X.fromSpecResidueField p = y' := by
    simp only [a', Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField κ X y'
  set b := Spec.preimage (X.fromSpecResidueField p ≫ f)
  have hb : Spec.map b = X.fromSpecResidueField p ≫ f := Spec.map_preimage _
  have h1 : b ≫ a = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp, hb, ← Category.assoc, ey, hy, Spec.map_id])
  have h2 : b ≫ a' = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp, hb, ← Category.assoc, ey', hy', Spec.map_id])
  ext t
  have inj : Function.Injective a.hom := a.hom.injective
  have h3 : b (a t) = t := inj (by
    have := congrArg (fun φ => φ.hom (a t)) h1
    simpa using this)
  have h4 := congrArg (fun φ => φ.hom (a t)) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at h4
  rw [h3] at h4
  exact h4.symm
theorem trLe_fin {κ : Type} [Field κ] [IsAlgClosed κ] {X X' : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
    (ν : X' ⟶ X) [IsFinite ν] (V : X.Opens) (d : ℕ) (h : EtaleCohomologyTheory.TrLe f (V : Set X) d) :
    EtaleCohomologyTheory.TrLe (ν ≫ f) (ν ⁻¹' (V : Set X)) d := by
  have h1 : EtaleCohomologyTheory.TrLe (V.ι ≫ f) Set.univ d := by
    intro Ω _ _ x hx hp _
    exact h Ω (x ≫ V.ι) (by rw [Category.assoc]; exact hx) inferInstance (by rintro _ ⟨p, rfl⟩; exact (x p).2)
  have h2 := EtaleDuality.trCl f V.ι isClosed_univ d h1
  have hZ : IsClosed (ν ⁻¹' closure (V.ι '' Set.univ)) := isClosed_closure.preimage ν.continuous
  have h3 := MiddleDegreeVanishing.HeckeCorrespondence.qFin κ X' X f ν _ _ d hZ h2 (Set.image_preimage_subset _ _) (fun x _ => by
    refine Set.Finite.of_finite_image (f := fun y : MiddleDegreeVanishing.HeckeCorrespondence.RationalPointOver (ν ≫ f) => y.pt) ?_ ?_
    · refine (ν.finite_preimage_singleton (ν x.pt)).subset ?_
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      change (y.1 ≫ ν) (IsLocalRing.closedPoint κ) = (x.1 ≫ ν) (IsLocalRing.closedPoint κ)
      rw [hy]
    · intro y _ y' _ hyy
      exact Subtype.ext (rationalPoint_eq_of_closedPoint_eq y.1 y'.1 y.2 y'.2 hyy))
  intro Ω _ _ x hx hp hr
  refine h3 Ω x hx hp (hr.trans (Set.preimage_mono fun z hz => subset_closure ⟨⟨z, hz⟩, trivial, rfl⟩))
theorem integralClosure_comp_surjective {A A' D : Type} [CommRing A] [CommRing A'] [CommRing D] (e : A' →+* A)
    (he : Function.Surjective e) (π : A →+* D) : icl (π.comp e) = icl π := by
  letI := e.toAlgebra
  letI := π.toAlgebra
  letI : Algebra A' D := (π.comp e).toAlgebra
  haveI : IsScalarTower A' A D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A' A := Algebra.IsIntegral.of_surjective (Algebra.ofId A' A) he
  ext y
  change IsIntegral A' y ↔ IsIntegral A y
  exact ⟨fun hy => hy.tower_top, fun hy => isIntegral_trans (R := A') (A := A) y hy⟩
theorem finite_toIntegralClosure_comp_surjective {A A' D : Type} [CommRing A] [CommRing A'] [CommRing D] (e : A' →+* A)
    (he : Function.Surjective e) (π : A →+* D) (hf : (toIntegralClosure₂ π).Finite) : (toIntegralClosure₂ (π.comp e)).Finite := by
  have h1 : (((RingEquiv.subringCongr (integralClosure_comp_surjective e he π)).symm.toRingHom.comp (toIntegralClosure₂ π)).comp e).Finite :=
    ((RingHom.Finite.of_surjective _ (RingEquiv.surjective _)).comp hf).comp (RingHom.Finite.of_surjective _ he)
  convert h1 using 1
  ext a; rfl
theorem app_comp {Y Z Zb : SmallScheme₂} (π : Y ⟶ Z) (j : Z ⟶ Zb) (W : Zb.Opens) :
    ((π ≫ j).app W).hom = (π.app (j ⁻¹ᵁ W)).hom.comp (j.appLE W (j ⁻¹ᵁ W) le_rfl).hom := by
  rw [Scheme.Hom.comp_app, ← Scheme.Hom.app_eq_appLE]; rfl
theorem finite_toIntegralClosure_chart {Y Z Zb : SmallScheme₂} (π : Y ⟶ Z) (j : Z ⟶ Zb) {W : Zb.Opens} {U : Z.Opens} (pre : j ⁻¹ᵁ W = U)
    (bij : Function.Bijective (j.appLE W U pre.ge)) (hf : (toIntegralClosure₂ (π.app U).hom).Finite) :
    (toIntegralClosure₂ ((π ≫ j).app W).hom).Finite := by
  subst pre
  rw [app_comp]; exact finite_toIntegralClosure_comp_surjective _ bij.2 _ hf
theorem chart_iso {X' Y Z Zb : SmallScheme₂} (π : Y ⟶ Z) (j : Z ⟶ Zb) (ν : X' ⟶ Zb) {W : Zb.Opens} {U : Z.Opens}
    (pre : j ⁻¹ᵁ W = U) (bij : Function.Bijective (j.appLE W U pre.ge))
    (ε : Γ(X', ν ⁻¹ᵁ W) ≃+* icl ((π ≫ j).app W).hom) (hε : ε.toRingHom.comp (ν.app W).hom = toIntegralClosure₂ ((π ≫ j).app W).hom) :
    ∃ Φ : Γ(X', ν ⁻¹ᵁ W) ≃+* icl (π.app U).hom,
      Φ.toRingHom.comp (ν.app W).hom = (toIntegralClosure₂ (π.app U).hom).comp (j.appLE W U pre.ge).hom := by
  subst pre
  have heq : icl ((π ≫ j).app W).hom = icl (π.app (j ⁻¹ᵁ W)).hom := by
    rw [app_comp]; exact integralClosure_comp_surjective _ bij.2 _
  refine ⟨ε.trans (RingEquiv.subringCongr heq), ?_⟩
  ext a
  have h1 := congrArg (fun φ => (φ a : Γ(Y, (π ≫ j) ⁻¹ᵁ W))) hε
  simp only [RingHom.comp_apply] at h1 ⊢
  change ((ε ((ν.app W).hom a)) : Γ(Y, (π ≫ j) ⁻¹ᵁ W)) = _
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [h1]
  change ((π ≫ j).app W).hom a = _
  rw [app_comp]; rfl
theorem cov_qcqs {Y Z Zb : SmallScheme₂} [CompactSpace Z] [IsLocallyNoetherian Z] (π : Y ⟶ Z) (U₀ : Z.Opens)
    (hπ : CovOf π U₀) (j : Z ⟶ Zb) [IsOpenImmersion j] [CompactSpace Zb] [QuasiSeparatedSpace Zb] :
    QuasiCompact (π ≫ j) ∧ QuasiSeparated (π ≫ j) ∧ IsFinite ((π ≫ j) ∣_ (j ''ᵁ U₀)) := by
  have := hπ.et
  have := hπ.fin
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have hU : IsCompact (U₀ : Set Z) := ModularityOverCMFields.QuasiAffineCharts.cptU U₀
  have : CompactSpace U₀.toScheme := isCompact_iff_compactSpace.1 hU
  have hc : CompactSpace (π ⁻¹ᵁ U₀).toScheme := (quasiCompact_iff_compactSpace (π ∣_ U₀)).1 inferInstance
  have hY : CompactSpace Y := by
    have h1 : IsCompact ((π ⁻¹ᵁ U₀ : Y.Opens) : Set Y) := isCompact_iff_compactSpace.2 hc
    rw [hπ.rng] at h1
    exact ⟨by simpa using h1⟩
  refine ⟨(quasiCompact_iff_compactSpace _).2 hY, (quasiSeparated_iff_quasiSeparatedSpace _).2 inferInstance, ?_⟩
  rw [morphismRestrict_comp]
  have h1 : IsFinite (π ∣_ (j ⁻¹ᵁ j ''ᵁ U₀)) := by rw [Scheme.Hom.preimage_image_eq]; exact hπ.fin
  have : IsIso (j ∣_ (j ''ᵁ U₀)) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [eq_top_iff]; rintro ⟨y, hy⟩ -
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨z, show j z ∈ j ''ᵁ U₀ from ⟨z, hz, rfl⟩⟩, Subtype.ext (morphismRestrict_base_coe _ _ _)⟩
  have h2 : IsFinite (j ∣_ (j ''ᵁ U₀)) := inferInstance
  exact MorphismProperty.comp_mem @IsFinite _ _ h1 h2
end CoverProjectivityDimension
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace CoverProjectivityDimension
theorem hypR_bd {κ : Type} [Field κ] {Z Zb X' Y : SmallScheme₂} (j : Z ⟶ Zb) [IsOpenImmersion j] {hb : Zb ⟶ Sp κ}
    {h : Z ⟶ Sp κ} (ov : j ≫ hb = h) {W : Zb.Opens} {U : Z.Opens} (hW : IsAffineOpen W) (pre : j ⁻¹ᵁ W = U)
    (hc : IsCompact (U : Set Z)) (hq : IsQuasiSeparated (U : Set Z)) (bij : Function.Bijective (j.appLE W U pre.ge))
    (G : Finset Γ(Z, U)) (aff : ∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) (sup : ⨆ g ∈ G, Z.basicOpen g = U)
    (V : Zb.Opens) (η : Γ(Z, U)) (hη : ∀ u : Γ(Zb, W), j.appLE W U pre.ge u = η → Zb.basicOpen u = V ⊓ W)
    (π : Y ⟶ Z) (ν : X' ⟶ Zb) [IsFinite ν] (ε : Γ(X', ν ⁻¹ᵁ W) ≃+* icl ((π ≫ j).app W).hom)
    (hε : ε.toRingHom.comp (ν.app W).hom = toIntegralClosure₂ ((π ≫ j).app W).hom)
    (l : ℕ) (x : Sp κ ⟶ X') (hx : x ≫ ν ≫ hb = 𝟙 _) (hxW : ν (x (IsLocalRing.closedPoint κ)) ∈ W)
    (hxj : ν (x (IsLocalRing.closedPoint κ)) ∉ Set.range j)
    (hH : ∀ χ : Γ(Z, U) →+* κ, χ.comp (UniformisedCompactification.sectionsStructureHom h U) = RingHom.id κ → (∀ g ∈ G, χ g = 0) →
      ∃ e : ℕ, 0 < e ∧ ∀ χ' : icl (π.app U).hom →+* κ, χ'.comp (toIntegralClosure₂ (π.app U).hom) = χ →
        HenselianRingHypothesis l ((Ideal.span (G : Set Γ(Z, U))).map (toIntegralClosure₂ (π.app U).hom)) (toIntegralClosure₂ (π.app U).hom (η ^ e)) χ') :
    EtaleDuality.StrictLocalisationHypothesis l (ν ⁻¹' (Set.range j)ᶜ) (ν ⁻¹' (V : Set Zb)ᶜ) x := by
  obtain ⟨Φ, hΦ⟩ := chart_iso π j ν pre bij ε hε
  have hW' : IsAffineOpen (ν ⁻¹ᵁ W) := hW.preimage ν
  have hiso : IsIso (CommRingCat.ofHom Φ.toRingHom) :=
    ⟨⟨CommRingCat.ofHom Φ.symm.toRingHom, by ext; simp, by ext; simp⟩⟩
  let g : Sp (icl (π.app U).hom) ⟶ X' := Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫ hW'.fromSpec
  have hgo : IsOpenImmersion g := inferInstance
  have sq : g ≫ ν = Spec.map (CommRingCat.ofHom (toIntegralClosure₂ (π.app U).hom)) ≫ ModularityOverCMFields.QuasiAffineCharts.chart j hW pre := by
    have h0 := hW.SpecMap_appLE_fromSpec ν hW' le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h0
    simp only [g, ModularityOverCMFields.QuasiAffineCharts.chart, Category.assoc]
    rw [← h0, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext a
    exact congrArg (fun φ => ((φ a : icl (π.app U).hom) : Γ(Y, π ⁻¹ᵁ U))) hΦ
  have hpt : ∀ y : Sp (icl (π.app U).hom), ν (g y) = ModularityOverCMFields.QuasiAffineCharts.chart j hW pre
      (Spec.map (CommRingCat.ofHom (toIntegralClosure₂ (π.app U).hom)) y) := fun y => by
    rw [← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply]
  have hr : Set.range x ⊆ Set.range hW'.fromSpec := by
    rw [hW'.range_fromSpec]; rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint κ)]; exact hxW
  let x' := IsOpenImmersion.lift hW'.fromSpec x hr
  let ψ := Spec.preimage x'
  let χ' : icl (π.app U).hom →+* κ := ψ.hom.comp Φ.symm.toRingHom
  have hχ' : specMapOfRingHom₂ χ' ≫ g = x := by
    have h1 : specMapOfRingHom₂ χ' ≫ Spec.map (CommRingCat.ofHom Φ.toRingHom) = x' := by
      rw [← Spec.map_preimage x', ← Spec.map_comp]
      congr 1
      ext t
      change ψ (Φ.symm (Φ t)) = ψ t
      rw [RingEquiv.symm_apply_apply]
    simp only [g]
    rw [← Category.assoc, h1]
    exact IsOpenImmersion.lift_fac _ _ _
  let χ : Γ(Z, U) →+* κ := χ'.comp (toIntegralClosure₂ (π.app U).hom)
  have hsx : specMapOfRingHom₂ χ ≫ ModularityOverCMFields.QuasiAffineCharts.chart j hW pre = x ≫ ν := by
    have : specMapOfRingHom₂ χ = specMapOfRingHom₂ χ' ≫ Spec.map (CommRingCat.ofHom (toIntegralClosure₂ (π.app U).hom)) := by
      rw [← Spec.map_comp]; rfl
    rw [this, Category.assoc, ← sq, ← Category.assoc, hχ']
  have hs : χ.comp (UniformisedCompactification.sectionsStructureHom h U) = RingHom.id κ := by
    have h1 : specMapOfRingHom₂ χ ≫ specMapOfRingHom₂ (UniformisedCompactification.sectionsStructureHom h U) = 𝟙 _ := by
      rw [← ModularityOverCMFields.QuasiAffineCharts.chart_over j hW pre ov, ← Category.assoc, hsx, Category.assoc, hx]
    rw [← Spec.map_comp] at h1
    have h3 : CommRingCat.ofHom (UniformisedCompactification.sectionsStructureHom h U) ≫ CommRingCat.ofHom χ = 𝟙 _ :=
      Spec.map_injective (h1.trans (Spec.map_id _).symm)
    exact congrArg CommRingCat.Hom.hom h3
  have hpt0 : ModularityOverCMFields.QuasiAffineCharts.chart j hW pre (specMapOfRingHom₂ χ (IsLocalRing.closedPoint κ)) = ν (x (IsLocalRing.closedPoint κ)) := by
    change (specMapOfRingHom₂ χ ≫ ModularityOverCMFields.QuasiAffineCharts.chart j hW pre) (IsLocalRing.closedPoint κ) = (x ≫ ν) (IsLocalRing.closedPoint κ)
    rw [hsx]
  have hG : ∀ c ∈ G, χ c = 0 := by
    intro c hc'
    by_contra hne
    refine hxj ?_
    rw [← hpt0, ModularityOverCMFields.QuasiAffineCharts.chart_range j hW pre hc hq bij G aff sup]
    refine ⟨c, hc', fun hm => hne ?_⟩
    have h2 : χ c ∈ IsLocalRing.maximalIdeal κ := hm
    simpa using h2
  obtain ⟨e, he, H⟩ := hH χ hs hG
  obtain ⟨R, iR, iSH, s, φ, r, hpe, hsχ, hctr⟩ := H χ' rfl
  refine ⟨icl (π.app U).hom, inferInstance, g, inferInstance, (Ideal.span (G : Set Γ(Z, U))).map (toIntegralClosure₂ (π.app U).hom),
    toIntegralClosure₂ (π.app U).hom (η ^ e), R, iR, iSH, s, φ, r, ?_, ?_, hpe, ?_,
    fun a ha => hctr.int _ (Ideal.mem_map_of_mem s ha), hctr.rad, hctr.ass, hctr.etp⟩
  · ext y
    change ν (g y) ∉ Set.range j ↔ _
    rw [hpt y, ModularityOverCMFields.QuasiAffineCharts.chart_range j hW pre hc hq bij G aff sup]
    refine Iff.trans ?_ (PrimeSpectrum.mem_zeroLocus (y : PrimeSpectrum (icl (π.app U).hom)) _).symm
    rw [SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap, Ideal.span_le]
    constructor
    · intro h' c hc'; by_contra hn; exact h' ⟨c, hc', hn⟩
    · rintro h' ⟨c, hc', hn⟩; exact hn (h' hc')
  · obtain ⟨u, hu⟩ := bij.2 η
    have hbu := hη u hu
    ext y
    have key : ModularityOverCMFields.QuasiAffineCharts.chart j hW pre (Spec.map (CommRingCat.ofHom (toIntegralClosure₂ (π.app U).hom)) y) ∈ V ↔
        η ∉ (Spec.map (CommRingCat.ofHom (toIntegralClosure₂ (π.app U).hom)) y : PrimeSpectrum Γ(Z, U)).asIdeal := by
      rw [← hu, ← ModularityOverCMFields.QuasiAffineCharts.chart_mem j hW pre _ u, hbu]
      exact ⟨fun h' => ⟨h', ModularityOverCMFields.QuasiAffineCharts.chart_W j hW pre _⟩, fun h' => h'.1⟩
    change ν (g y) ∉ V ↔ y ∈ PrimeSpectrum.zeroLocus {toIntegralClosure₂ (π.app U).hom (η ^ e)}
    rw [hpt y, key, not_not]
    refine Iff.trans ?_ ((PrimeSpectrum.mem_zeroLocus (y : PrimeSpectrum (icl (π.app U).hom)) _).trans
      Set.singleton_subset_iff).symm
    rw [map_pow]
    exact (Ideal.IsPrime.pow_mem_iff_mem (PrimeSpectrum.isPrime (y : PrimeSpectrum (icl (π.app U).hom))) e he).symm
  · rw [hsχ]; exact hχ'
end CoverProjectivityDimension
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
theorem assembleY (hA : ACoreL) (hF : CoverIntegralClosureFinite) (hN : RelativeNormalisationCharts) (hK : KzL) : AssembleY := by
  intro l n R _ X _ f _ ω 𝒞 c κ _ _ ρ Z h a hl hp hO m s hm hs hc Y π hπ hπc
  obtain ⟨k, M, t, r, G, hg, hKt⟩ := hO
  obtain ⟨_, _⟩ := DerivedPatching.NoetherianFibreSpreading.fib_inst hp
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  have : SmoothOfRelativeDimension n h := MorphismProperty.of_isPullback hp inferInstance
  have : LocallyOfFiniteType h := MorphismProperty.of_isPullback hp (inferInstance : LocallyOfFiniteType f)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  have : Smooth h := SmoothOfRelativeDimension.smooth n h
  obtain ⟨C⟩ := UniformisedCompactification.normalisation_projectiveSpace DerivedPatching.assemblyRationality_holds κ X Z ω a h k M t r G hg
  obtain ⟨V, η, hV, hj, hη, hu⟩ := DerivedPatching.assemblyAffine_holds κ X Z ω a h k M t r G hg C m s hm hs
  have hT := ModularityOverCMFields.quasiAffineChart_auxStatement_holds κ Z h n M _ r C V
  have : IsProper C.hb := C.proj.isProper
  have : CompactSpace C.Zb := QuasiCompact.compactSpace_of_compactSpace C.hb
  have : IsLocallyNoetherian C.Zb := LocallyOfFiniteType.isLocallyNoetherian C.hb
  obtain ⟨hqc, hqs, hfin⟩ := CoverProjectivityDimension.cov_qcqs π _ hπ C.j
  have hpre : (π ≫ C.j) ⁻¹ᵁ (C.j ''ᵁ ω.nz a s) = ⊤ := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq, hπ.rng]
  have hicl : ∀ i, (toIntegralClosure₂ ((π ≫ C.j).app (C.Ub i)).hom).Finite := fun i =>
    CoverProjectivityDimension.finite_toIntegralClosure_chart π C.j (C.pre i) (C.bij i)
      (hF κ Z Y h π _ _ (G i) hπ ⟨hg.aff i, hg.sup i⟩ (DerivedPatching.NoetherianFibreSpreading.noeth_of_fin _ _ (hg.fin i)))
  obtain ⟨X', ν, i', w, hνf, hi', hri, hε⟩ := hN C.Zb Y (π ≫ C.j) (C.j ''ᵁ ω.nz a s) (Fin M) C.Ub hpre hfin C.aff C.cov hicl
  have hlift : IsOpenImmersion (pullback.lift i' π w) := by
    haveI : IsOpenImmersion (pullback.lift i' π w ≫ pullback.fst ν C.j) := by rw [pullback.lift_fst]; exact hi'
    exact IsOpenImmersion.of_comp _ (pullback.fst ν C.j)
  have hrng : Set.range (pullback.lift i' π w) = pullback.snd ν C.j ⁻¹' (ω.nz a s : Set Z) := by
    ext z; constructor
    · rintro ⟨y, rfl⟩
      show (pullback.lift i' π w ≫ pullback.snd ν C.j) y ∈ ω.nz a s
      rw [pullback.lift_snd]
      have hy : y ∈ π ⁻¹ᵁ ω.nz a s := by rw [hπ.rng]; trivial
      exact hy
    · intro hz
      have hm : pullback.fst ν C.j z ∈ Set.range i' := by
        rw [hri]; show ν (pullback.fst ν C.j z) ∈ (C.j ''ᵁ ω.nz a s : Set C.Zb)
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]; exact ⟨_, hz, rfl⟩
      obtain ⟨y, hy⟩ := hm
      refine ⟨y, (pullback.fst ν C.j).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, hy]
  refine ⟨pullback ν C.j, pullback.snd ν C.j, pullback.lift i' π w, inferInstance, hlift, pullback.lift_snd _ _ _,
    hrng, ?_⟩
  intro Λ _ _ J ι hι b hb
  have hZbs : C.Zb.IsSeparated := ⟨by rw [← terminal.comp_from C.hb]; infer_instance⟩
  have hXq : IsQuasiCompactSeparated X' := ⟨QuasiCompact.compactSpace_of_compactSpace ν, ⟨by rw [← terminal.comp_from ν]; infer_instance⟩⟩
  have hZc : IsClosed (ν ⁻¹' (Set.range C.j)ᶜ) := by
    rw [Set.preimage_compl]; exact (C.j.isOpenEmbedding.isOpen_range.preimage ν.continuous).isClosed_compl
  have hjV : (C.j ''ᵁ ω.nz a s : Set C.Zb) = Set.range C.j ∩ V := by
    rw [← hj]; exact (Set.image_preimage_eq_inter_range).trans (Set.inter_comm _ _)
  have hUo : ((ν ⁻¹ᵁ (C.j ''ᵁ ω.nz a s) : X'.Opens) : Set X') = (ν ⁻¹' (Set.range C.j)ᶜ ∪ ν ⁻¹' (V : Set C.Zb)ᶜ)ᶜ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not]
    change ν x ∈ (C.j ''ᵁ ω.nz a s : Set C.Zb) ↔ _; rw [hjV]; rfl
  have : SmoothOfRelativeDimension n ((ν ⁻¹ᵁ (C.j ''ᵁ ω.nz a s)).ι ≫ ν ≫ C.hb) := by
    have heq : Set.range (ν ⁻¹ᵁ (C.j ''ᵁ ω.nz a s)).ι = Set.range i' := by rw [Scheme.Opens.range_ι, hri]; rfl
    have : Etale π := hπ.et
    have e1 : SmoothOfRelativeDimension (0 + n) (π ≫ h) := inferInstance
    rw [zero_add] at e1
    have e2 : SmoothOfRelativeDimension (0 + n) ((IsOpenImmersion.isoOfRangeEq _ _ heq).hom ≫ π ≫ h) := inferInstance
    rw [zero_add] at e2
    have eq : (ν ⁻¹ᵁ (C.j ''ᵁ ω.nz a s)).ι ≫ ν ≫ C.hb = (IsOpenImmersion.isoOfRangeEq _ _ heq).hom ≫ π ≫ h := by
      conv_lhs => rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ i' heq, Category.assoc, reassoc_of% w, C.ov]
    rw [eq]; exact e2
  have hsub : pullback.fst ν C.j ⁻¹' (ν ⁻¹' (V : Set C.Zb)ᶜ) = (Set.range (pullback.lift i' π w))ᶜ := by
    rw [hrng]; ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← hj]; rfl
  have hKB := EtaleDuality.strictLocal_shriek_vanishing Λ l κ hl (ν ≫ C.hb) (ν ⁻¹' (Set.range C.j)ᶜ) (ν ⁻¹' (V : Set C.Zb)ᶜ) hZc _ hUo n
    (fun x hx hxm => by
      have hy : ν (x (IsLocalRing.closedPoint κ)) ∈ (⨆ i, C.Ub i : C.Zb.Opens) := by rw [C.cov]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
      obtain ⟨ε, hε'⟩ := hε _ (C.aff i)
      have hno := DerivedPatching.NoetherianFibreSpreading.noeth_of_fin _ _ (hg.fin i)
      have hbo : Z.basicOpen (η i) = ω.nz a (t i) ⊓ ω.nz a s := by
        rw [(DerivedPatching.AmpleCocycleSections.rat_all (hg.sec i) (DerivedPatching.AmpleCocycleSections.sec_pow k hs)).2 _ (hη i), DerivedPatching.AmpleCocycleSections.nz_pow hg.pos]
      refine CoverProjectivityDimension.hypR_bd C.j C.ov (C.aff i) (C.pre i) (ModularityOverCMFields.QuasiAffineCharts.cptU _)
        ((isQuasiSeparated_univ (α := Z)).of_subset (Set.subset_univ _)) (C.bij i) (G i) (hg.aff i) (hg.sup i) V
        (η i) (hu i) π ν ε hε' l x hx hi hxm.1 (fun χ h₁ h₂ => ?_)
      obtain ⟨e, he, H⟩ := hA l n R X f ω 𝒞 c κ ρ Z h a k m (t i) s (η i) (G i) (ω.nz a s) Y π hp (hg.sec i) hs hc
        (hη i) ⟨hg.aff i, hg.sup i⟩ hno (hKt i) hπ hbo hπc χ h₁ h₂
      exact ⟨e, he, fun χ' hχ' => hK l κ _ _ (π.app _).hom (G i) (η i ^ e) χ χ' (inferInstance : EtaleCohomologyTheory.Coef Λ l 1).pr
        (hF κ Z Y h π _ _ (G i) hπ ⟨hg.aff i, hg.sup i⟩ hno) hχ' H⟩)
  exact CoverProjectivityDimension.weakLefschetzOfVanishing_of_conclusion Λ l κ hl (ν ≫ C.hb) (CoverProjectivityDimension.isProj_comp C.proj ν) _ _ _ (ν ⁻¹ᵁ V) hUo
    (by simp [Set.preimage_compl]) (hV.preimage ν) n (CoverProjectivityDimension.trLe_fin C.hb ν _ n hT) hKB (pullback.fst ν C.j)
    (by rw [Scheme.Pullback.range_fst]; simp [Set.preimage_compl]) ι (hsub ▸ hι) b hb
end UnitaryCusps
end
end

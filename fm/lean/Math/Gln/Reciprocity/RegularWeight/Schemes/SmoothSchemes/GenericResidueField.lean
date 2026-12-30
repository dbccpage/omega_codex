import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.SmoothnessCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.SchemeCriteria
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.GenericPointTranscendenceDegree
open _root_.UnitaryShimuraModels

theorem le_trdeg_mv {κ Ω : Type} [Field κ] [CommRing Ω] [IsDomain Ω] [Algebra κ Ω] {s : ℕ}
    (g : MvPolynomial (Fin s) κ →ₐ[κ] Ω) (hg : Function.Injective g) : (s : Cardinal) ≤ Algebra.trdeg κ Ω := by
  have := trdeg_le_of_injective g hg
  rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this

theorem trdeg_gen {K : Type} [Field K] (n : ℕ) (S : SmallScheme₄) (fS : S ⟶ Sp K) [SmoothOfRelativeDimension n fS]
    (η : S) (hη : ∀ y : S, y ⤳ η → y = η) :
    letI : Algebra K (S.residueField η) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
    (n : Cardinal) ≤ Algebra.trdeg K (S.residueField η) := by
  letI : Algebra K (S.residueField η) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
  obtain ⟨V, e, hV, -, he, hc⟩ := EtaleCohomologyTheory.exists_chart fS (EtaleCohomologyTheory.isAff_spec K (Fin n)) η
  have hr : Set.range (S.fromSpecResidueField η) ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩; rw [Scheme.fromSpecResidueField_apply]; simpa using hV
  let y := IsOpenImmersion.lift V.ι (S.fromSpecResidueField η) hr
  have hy : y ≫ V.ι = S.fromSpecResidueField η := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (y ≫ e)
  have hK : CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)) ≫ ψ =
      (Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, ← SmoothnessCriterion.fromSpecResidueField_comp, ← hy, Category.assoc, Category.assoc, ← hc]
  let pt : (Spec (S.residueField η) : SmallScheme₄) := closedPoint (S.residueField η)
  have hypt : V.ι (y pt) = η := by
    rw [← Scheme.Hom.comp_apply, hy, Scheme.fromSpecResidueField_apply]
  let ξ : Sp (MvPolynomial (Fin n) K) := ⟨⊥, Ideal.isPrime_bot⟩
  haveI : Flat e := inferInstance
  obtain ⟨v, hv, hev⟩ := Flat.generalizingMap e
    (show ξ ⤳ e (y pt) from (PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
  have hv' : v = y pt := V.ι.isOpenEmbedding.injective
    ((hη _ (hypt ▸ hv.map V.ι.continuous)).trans hypt.symm)
  have hξ : (Spec.map ψ pt) = ξ := by
    rw [hψ, Scheme.Hom.comp_apply, ← hv', hev]
  have hinj : Function.Injective ψ.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have h1 : (Spec.map ψ pt).asIdeal = RingHom.ker ψ.hom := by
      change Ideal.comap ψ.hom (maximalIdeal (S.residueField η)) = _
      rw [maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
    rw [← h1, hξ]
  let g : MvPolynomial (Fin n) K →ₐ[K] S.residueField η :=
    { toRingHom := ψ.hom
      commutes' := fun c => by
        change (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)) ≫ ψ).hom c = _
        rw [hK]; rfl }
  exact le_trdeg_mv g hinj
end UnitaryCusps.GenericPointTranscendenceDegree
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.GenericPointTranscendenceDegree
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.SmoothnessCriterion

def TanHypU (O k : Type) [CommRing O] [Field k] (ρ : O →+* k) (n : ℕ) (X : SmallScheme₄) (f : X ⟶ Sp O)
    (U₀ : X.Opens) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W]
    (x : Sp (TrivSqZeroExt k W) ⟶ X), x ≫ f = spm ((algebraMap k _).comp ρ) → ⊤ ≤ x ⁻¹ᵁ U₀ →
    n < Module.finrank k W → ∃ l : W →ₗ[k] k, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom ≫ x

theorem tan_chartU (O A k : Type) [CommRing O] [CommRing A] [Field k] (ρ : O →+* k) (n : ℕ) (X : SmallScheme₄)
    (f : X ⟶ Sp O) (U₀ : X.Opens) (hT : TanHypU O k ρ n X f U₀) (i : Sp A ⟶ X) [IsOpenImmersion i]
    (hiU : Set.range i ⊆ U₀) (φ : O →+* A)
    (hφ : i ≫ f = spm φ) [Algebra O A] (hOA : algebraMap O A = φ) [Algebra A k]
    (hz : (algebraMap A k).comp φ = ρ) [Algebra.FiniteType O A] (W : Type) [AddCommGroup W] [Module k W]
    [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W] (x : A →+* TrivSqZeroExt k W)
    (hx : x.comp (algebraMap O A) = (algebraMap k _).comp ((algebraMap A k).comp (algebraMap O A)))
    (hlt : n < Module.finrank k W) : ∃ l : W →ₗ[k] k, l ≠ 0 ∧ (TrivSqZeroExt.map l).toRingHom.comp x =
        (TrivSqZeroExt.map (0 : W →ₗ[k] k)).toRingHom.comp x := by
  have hx' : x.comp φ = (algebraMap k _).comp ρ := by rw [← hz, ← hOA]; exact hx
  obtain ⟨l, hl, e⟩ := hT W (Spec.map (CommRingCat.ofHom x) ≫ i) (by
    rw [Category.assoc, hφ, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hx']) (fun p _ => by
      change (Spec.map (CommRingCat.ofHom x) ≫ i) p ∈ U₀
      rw [Scheme.Hom.comp_apply]; exact hiU ⟨_, rfl⟩) hlt
  refine ⟨l, hl, ?_⟩
  rw [spm, spm, ← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_injective.eq_iff] at e
  exact congrArg CommRingCat.Hom.hom e

theorem exists_generization_in_genericFibre (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [LocallyOfFiniteType f] (fS : S ⟶ Sp K) (j : S ⟶ X)
    (hpb : IsPullback j fS f (spm (algebraMap O K)))
    [SmoothOfRelativeDimension n fS] (x : X) :
    ∃ η : S, j η ⤳ x ∧
      letI : Algebra K (S.residueField η) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
      (n : Cardinal) ≤ Algebra.trdeg K (S.residueField η) := by
  let η0 : Sp O := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨y0, hy0, hfy0⟩ := Flat.generalizingMap f
    (show η0 ⤳ f x from (PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
  have hmem : y0 ∈ Set.range (pullback.fst f (spm (algebraMap O K))) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [hfy0]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
  obtain ⟨w, hw⟩ := hmem
  set s := hpb.isoPullback.inv w
  have hs : j s = y0 := by
    rw [← hw]; simp only [s]
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  have hZ := irreducibleComponent_mem_irreducibleComponents s
  have hgen := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)
  set η := hZ.1.genericPoint
  refine ⟨η, ?_, ?_⟩
  · exact ((hgen.specializes (mem_irreducibleComponent)).map j.continuous).trans (hs ▸ hy0)
  · have hmin : ∀ y : S, y ⤳ η → y = η := fun y hy => by
      have h1 : irreducibleComponent s ⊆ closure {y} := by
        rw [← hgen.def]; exact hy.closure_subset
      have h2 := hZ.2 isIrreducible_singleton.closure h1
      exact (hy.antisymm (hgen.specializes (h2 (subset_closure rfl)))).eq
    exact trdeg_gen n S fS η hmin

theorem chartU (O K k : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field k] [IsAlgClosed k]
    (ρ : O →+* k) [IsLocalHom ρ] (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) [Flat f] [LocallyOfFiniteType f]
    (fS : S ⟶ Sp K) (j : S ⟶ X) (hpb : IsPullback j fS f (spm (algebraMap O K)))
    [SmoothOfRelativeDimension n fS] (U₀ : X.Opens)
    (hT : TanHypU O k ρ n X f U₀) (A : Type) [CommRing A] (i : Sp A ⟶ X) [IsOpenImmersion i] (φ : O →+* A)
    (hφ : i ≫ f = spm φ) (hiU : Set.range i ⊆ U₀) (p0 : Sp A) (hp0 : maximalIdeal O ≤ (f (i p0)).asIdeal) :
    ∃ U : X.Opens, i p0 ∈ U ∧ SmoothOfRelativeDimension n (U.ι ≫ f) := by
  classical
  letI : Algebra O A := φ.toAlgebra
  haveI : Algebra.FiniteType O A := by
    have : LocallyOfFiniteType (spm φ) := hφ ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have hfp : f (i p0) = Spec.map (CommRingCat.ofHom φ) p0 := by
    rw [← Scheme.Hom.comp_apply, hφ]
  have hp0' : maximalIdeal O ≤ p0.asIdeal.under O := by
    rw [hfp] at hp0; exact hp0
  haveI : p0.asIdeal.IsPrime := p0.isPrime
  obtain ⟨z, hz, hpz⟩ := exists_point O A k ρ p0.asIdeal hp0'
  letI : Algebra A k := z.toAlgebra
  have hfin := finrank_le O A k n (fun W _ _ _ _ _ x hx hlt =>
    tan_chartU O A k ρ n X f U₀ hT i hiU φ hφ rfl hz W x hx hlt)
  obtain ⟨η, hη, htr⟩ := exists_generization_in_genericFibre O K n X S f fS j hpb (i p0)
  letI : Algebra K (S.residueField η) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ fS.appTop ≫ S.presheaf.germ ⊤ η trivial ≫ S.residue η).hom.toAlgebra
  have hjη : j η ∈ Set.range i := hη.mem_open i.isOpenEmbedding.isOpen_range ⟨p0, rfl⟩
  have hrange : Set.range (S.fromSpecResidueField η ≫ j) ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]; exact hjη
  let ψ := IsOpenImmersion.lift i (S.fromSpecResidueField η ≫ j) hrange
  have hψ : ψ ≫ i = S.fromSpecResidueField η ≫ j := IsOpenImmersion.lift_fac _ _ _
  let χ : A →+* S.residueField η := (Spec.preimage ψ).hom
  have hSψ : Spec.map (CommRingCat.ofHom χ) = ψ := Spec.map_preimage ψ
  have hχ : χ.comp (algebraMap O A) = (algebraMap K _).comp (algebraMap O K) := by
    have : Spec.map (CommRingCat.ofHom (χ.comp (algebraMap O A))) =
        Spec.map (CommRingCat.ofHom ((algebraMap K (S.residueField η)).comp (algebraMap O K))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, hSψ]
      change ψ ≫ spm φ = _
      rw [← hφ, ← Category.assoc, hψ, Category.assoc, hpb.w, ← Category.assoc, fromSpecResidueField_comp]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  haveI : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) hpb.flip
      (IsPreimmersion.of_isLocalization (nonZeroDivisors O))
  haveI : IsPreimmersion (ψ ≫ i) := by rw [hψ]; infer_instance
  haveI : IsPreimmersion ψ := IsPreimmersion.of_comp ψ i
  have hsos : χ.SurjectiveOnStalks := by
    have h := ((IsPreimmersion.SpecMap_iff (CommRingCat.ofHom χ)).1 (hSψ ▸ inferInstance)).2
    exact h
  have hfr : ∀ l : S.residueField η, ∃ a b : A, χ b ≠ 0 ∧ χ b * l = χ a := by
    intro l
    obtain ⟨a, b, c, hc, hb, e⟩ := (RingHom.surjective_localRingHom_iff (f := χ) ⊥).1 (hsos ⊥ Ideal.isPrime_bot) l
    refine ⟨a, b, hb, mul_left_cancel₀ hc ?_⟩
    rw [← mul_assoc]; exact e
  have hk : RingHom.ker χ ≤ RingHom.ker (algebraMap A k) := by
    let pt : Spec (S.residueField η) := ⟨⊥, Ideal.isPrime_bot⟩
    have h1 : i (ψ pt) = j η := by
      rw [← Scheme.Hom.comp_apply, hψ, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have h2 : ψ pt ⤳ p0 := by
      rw [← i.isOpenEmbedding.isInducing.specializes_iff, h1]; exact hη
    have h3 : (ψ pt).asIdeal = RingHom.ker χ := by
      rw [← hSψ]; exact (RingHom.ker_eq_comap_bot χ).symm
    rw [← h3]
    exact fun a ha => hpz ((PrimeSpectrum.le_iff_specializes _ _).2 h2 ha)
  obtain ⟨g, hg, hstd⟩ := core O K A k (S.residueField η) χ n hχ hfr hk htr hfin
  let e : Sp (Localization.Away g) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap A _)) ≫ i
  have hp0g : (p0 : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away g))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact fun hgp => hg (hpz hgp)
  obtain ⟨p1, hp1⟩ := hp0g
  refine ⟨e.opensRange, ⟨(p1 : Sp (Localization.Away g)), ?_⟩, ?_⟩
  · exact congrArg i hp1
  · rw [← IsOpenImmersion.isoOfRangeEq_inv_fac e (Scheme.Opens.ι _)
      (congr_arg TopologicalSpace.Opens.carrier e.opensRange.opensRange_ι.symm), Category.assoc]
    suffices h : SmoothOfRelativeDimension n (e ≫ f) by
      have := smoothOfRelativeDimension_comp (n := 0) (m := n)
        (IsOpenImmersion.isoOfRangeEq e (Scheme.Opens.ι _)
          (congr_arg TopologicalSpace.Opens.carrier e.opensRange.opensRange_ι.symm)).inv (e ≫ f)
      rwa [Nat.zero_add] at this
    have he : e ≫ f = Spec.map (CommRingCat.ofHom (algebraMap O (Localization.Away g))) := by
      simp only [e, Category.assoc, hφ, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [he, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hstd)
end UnitaryCusps.GenericPointTranscendenceDegree
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryCusps.GenericPointTranscendenceDegree
open _root_.UnitaryShimuraModels

theorem away_frac (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (ϖ : O) (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K where
  map_units := by
    rintro ⟨_, m, rfl⟩
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective O K)).2 (pow_ne_zero m hϖ.ne_zero))
  surj z := by
    obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨ϖ ^ m, m, rfl⟩⟩, ?_⟩
    have hu : algebraMap O K ↑u * algebraMap O K ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    simp only at h ⊢
    rw [map_mul, ← h, map_mul]
    linear_combination (-(z * algebraMap O K (ϖ ^ m))) * hu
  exists_of_eq {x y} h := ⟨1, by rw [IsFractionRing.injective O K h]⟩

theorem isOpenImmersion_genericPoint_dvr (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] : IsOpenImmersion (spm (algebraMap O K)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  haveI := away_frac O K ϖ hϖ
  exact IsOpenImmersion.of_isLocalization (S := K) ϖ

theorem gen_nbhd (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (n : ℕ) (X S : SmallScheme₄) (f : X ⟶ Sp O) (fS : S ⟶ Sp K) [SmoothOfRelativeDimension n fS]
    (j : S ⟶ X) (hpb : IsPullback j fS f (spm (algebraMap O K))) (x : X) (hx : (f x).asIdeal = ⊥) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  haveI := isOpenImmersion_genericPoint_dvr O K
  haveI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  have hmem : x ∈ Set.range (pullback.fst f (spm (algebraMap O K))) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    rw [hx]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
  obtain ⟨w, hw⟩ := hmem
  refine ⟨j.opensRange, ⟨hpb.isoPullback.inv w, ?_⟩, ?_⟩
  · rw [← hw, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  · have hr : Set.range j.opensRange.ι ⊆ Set.range j := by
      rw [Scheme.Opens.range_ι]; exact subset_of_eq rfl
    let ℓ := IsOpenImmersion.lift j j.opensRange.ι hr
    have hℓ : ℓ ≫ j = j.opensRange.ι := IsOpenImmersion.lift_fac _ _ _
    have h : SmoothOfRelativeDimension (0 + (n + 0)) (ℓ ≫ fS ≫ spm (algebraMap O K)) := inferInstance
    rw [← hpb.w, ← Category.assoc, hℓ, Nat.zero_add, Nat.add_zero] at h
    exact h

theorem loc_of {X Y : SmallScheme₄} (f : X ⟶ Y) (n : ℕ) (U : X.Opens)
    (G : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n (U.ι ≫ f) := by
  haveI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have hmemU : ∀ x : U.toScheme, U.ι x ∈ U := fun x => by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  choose V hxV hV using fun x : U.toScheme => G (U.ι x) (hmemU x)
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (fun x : U.toScheme => U.ι ⁻¹ᵁ V x) ?_).2 fun x => ?_
  · exact top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hxV y⟩
  · have hr : Set.range ((U.ι ⁻¹ᵁ V x).ι ≫ U.ι) ⊆ Set.range (V x).ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      have h1 : (U.ι ⁻¹ᵁ V x).ι p ∈ U.ι ⁻¹ᵁ V x := by
        rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨p, rfl⟩
      exact h1
    let ℓ := IsOpenImmersion.lift (V x).ι ((U.ι ⁻¹ᵁ V x).ι ≫ U.ι) hr
    have hℓ : ℓ ≫ (V x).ι = (U.ι ⁻¹ᵁ V x).ι ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
    haveI := hV x
    have h : SmoothOfRelativeDimension (0 + n) (ℓ ≫ (V x).ι ≫ f) := inferInstance
    rw [← Category.assoc, hℓ, Category.assoc, Nat.zero_add] at h
    exact h
end UnitaryCusps.GenericPointTranscendenceDegree

namespace UnitaryVanishing
open _root_.UnitaryShimuraModels

theorem smPt_holds : SmoothOfTangentBound := by
  intro O K k _ _ _ _ _ _ _ _ ρ _ n X S f _ _ fS _ j U hpb hT
  refine UnitaryCusps.GenericPointTranscendenceDegree.loc_of f n U fun x hxU => ?_
  by_cases hm : maximalIdeal O ≤ (f x).asIdeal
  · obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    have hV' : IsAffineOpen V := hV
    obtain ⟨p0, hp0⟩ : x ∈ Set.range hV'.fromSpec := by rw [hV'.range_fromSpec]; exact hxV
    let φ := (Spec.preimage (hV'.fromSpec ≫ f)).hom
    have hφ : hV'.fromSpec ≫ f = spm φ := (Spec.map_preimage _).symm
    have hiU : Set.range hV'.fromSpec ⊆ U := by rw [hV'.range_fromSpec]; exact hVU
    obtain ⟨W, hW, h⟩ := UnitaryCusps.GenericPointTranscendenceDegree.chartU O K k ρ n X S f fS j hpb U hT Γ(X, V) hV'.fromSpec φ hφ hiU p0
      (hp0 ▸ hm)
    exact ⟨W, hp0 ▸ hW, h⟩
  · have hb : (f x).asIdeal = ⊥ := by
      by_contra hne
      exact hm (IsLocalRing.eq_maximalIdeal ((f x).isPrime.isMaximal hne)).ge
    exact UnitaryCusps.GenericPointTranscendenceDegree.gen_nbhd O K n X S f fS j hpb x hb
end UnitaryVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint

variable {R B k : Type} [CommRing R] [CommRing B] [Algebra R B] [Field k] {n : ℕ}

def differentialCoords (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) (b : B) : Fin n → k :=
  fun i => φ₀ (bas.coord i (KaehlerDifferential.D R B b))

theorem differentialCoords_mul (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) (a b : B) :
    differentialCoords bas φ₀ (a * b) = φ₀ a • differentialCoords bas φ₀ b + φ₀ b • differentialCoords bas φ₀ a := by
  funext i
  simp [differentialCoords, Derivation.leibniz, map_add, smul_eq_mul]

theorem differentialCoords_add (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) (a b : B) :
    differentialCoords bas φ₀ (a + b) = differentialCoords bas φ₀ a + differentialCoords bas φ₀ b := by
  funext i
  simp [differentialCoords]

theorem differentialCoords_algebraMap (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) (r : R) :
    differentialCoords bas φ₀ (algebraMap R B r) = 0 := by
  funext i
  simp [differentialCoords]

def tanHom (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) : B →+* TrivSqZeroExt k (Fin n → k) where
  toFun b := TrivSqZeroExt.inl (φ₀ b) + TrivSqZeroExt.inr (differentialCoords bas φ₀ b)
  map_one' := by
    have := differentialCoords_algebraMap bas φ₀ (1 : R)
    simp only [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        differentialCoords_mul, op_smul_eq_smul]
      simp [add_comm]
  map_zero' := by
    have := differentialCoords_algebraMap bas φ₀ (0 : R)
    simp only [map_zero] at this
    ext <;> simp [this]
  map_add' a b := by
    ext <;> simp [differentialCoords_add]

theorem eq_zero_of_forall_differentialCoords (bas : Module.Basis (Fin n) B Ω[B⁄R]) (φ₀ : B →+* k) (l : (Fin n → k) →ₗ[k] k)
    (h : ∀ b, l (differentialCoords bas φ₀ b) = 0) : l = 0 := by
  have key : ∀ ω : Ω[B⁄R], l (fun i => φ₀ (bas.coord i ω)) = 0 := by
    intro ω
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact h b
    | zero =>
      have : (fun i => φ₀ (bas.coord i 0)) = 0 := by funext i; simp
      rw [this, map_zero]
    | add x y _ _ hx hy =>
      have : (fun i => φ₀ (bas.coord i (x + y))) = (fun i => φ₀ (bas.coord i x)) + (fun i => φ₀ (bas.coord i y)) := by
        funext i; simp
      rw [this, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      have : (fun i => φ₀ (bas.coord i (a • x))) = φ₀ a • (fun i => φ₀ (bas.coord i x)) := by
        funext i; simp [smul_eq_mul]
      rw [this, map_smul, hx, smul_zero]
  apply Module.Basis.ext (Pi.basisFun k (Fin n))
  intro j
  have := key (bas j)
  have e : (fun i => φ₀ (bas.coord i (bas j))) = Pi.basisFun k (Fin n) j := by
    funext i
    simp [Module.Basis.coord_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [e] at this
  simpa using this

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint
open _root_.UnitaryShimuraModels

theorem basisOmega {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Nontrivial B] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n A B] : Nonempty (Module.Basis (Fin n) B Ω[B⁄A]) := by
  have : Algebra.IsStandardSmooth A B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B) n
  have : Module.Finite B Ω[B⁄A] := Module.finite_of_rank_eq_nat hr
  exact ⟨Module.finBasisOfFinrankEq B Ω[B⁄A] (Module.finrank_eq_of_rank_eq hr)⟩

theorem tanCore (O k : Type) [CommRing O] [Field k] (ρ : O →+* k) (n : ℕ) (Y : SmallScheme₄) (g : Y ⟶ Sp O)
    [SmoothOfRelativeDimension n g] (y₀ : Sp k ⟶ Y) (hy : y₀ ≫ g = spm ρ) :
    ∃ x : Sp (TrivSqZeroExt k (Fin n → k)) ⟶ Y, x ≫ g = spm ((algebraMap k _).comp ρ) ∧
      spm (TrivSqZeroExt.fstHom k k (Fin n → k)).toRingHom ≫ x = y₀ ∧
      ∀ l : (Fin n → k) →ₗ[k] k, spm (TrivSqZeroExt.map l).toRingHom ≫ x =
        spm (TrivSqZeroExt.map (0 : (Fin n → k) →ₗ[k] k)).toRingHom ≫ x → l = 0 := by
  obtain ⟨W, hW, V, hV, hpV, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := g)
      (y₀ (IsLocalRing.closedPoint k))
  have hr : Set.range y₀ ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum k) t (IsLocalRing.closedPoint k)]
  set φ₀ := Spec.preimage (IsOpenImmersion.lift hV.fromSpec y₀ hr) with hφ₀
  have hy₀ : Spec.map φ₀ ≫ hV.fromSpec = y₀ := by simp [φ₀]
  letI := (g.appLE W V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(Sp O, W) Γ(Y, V) := hs
  have : Nontrivial Γ(Y, V) := φ₀.hom.domain_nontrivial
  obtain ⟨bas⟩ := basisOmega (A := Γ(Sp O, W)) (B := Γ(Y, V)) n
  set ψ := tanHom bas φ₀.hom with hψ
  have key : g.appLE W V e ≫ CommRingCat.ofHom ψ =
      g.appLE W V e ≫ φ₀ ≫ CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Fin n → k))) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have := differentialCoords_algebraMap bas φ₀.hom a
    rw [RingHom.algebraMap_toAlgebra] at this
    simp [ψ, tanHom, this, TrivSqZeroExt.algebraMap_eq_inl]
  have hfst : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Fin n → k)).toRingHom = φ₀ := by
    ext b
    simp [ψ, tanHom]
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, ?_, ?_, ?_⟩
  · calc (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec) ≫ g
          = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (g.appLE W V e) ≫ hW.fromSpec := by
            rw [Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec g hW hV e]
      _ = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Fin n → k)))) ≫
            Spec.map φ₀ ≫ Spec.map (g.appLE W V e) ≫ hW.fromSpec := by
            rw [← Category.assoc, ← Spec.map_comp, key, Spec.map_comp, Spec.map_comp]
            simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k (Fin n → k)))) ≫ y₀ ≫ g := by
            rw [IsAffineOpen.SpecMap_appLE_fromSpec g hW hV e, ← Category.assoc (Spec.map φ₀), hy₀]
      _ = _ := by
            rw [hy, spm, spm, ← Spec.map_comp]
            rfl
  · rw [spm, ← Category.assoc, ← Spec.map_comp, hfst, hy₀]
  · intro l hl
    rw [← Category.assoc, ← Category.assoc] at hl
    have h1 := (cancel_mono hV.fromSpec).mp hl
    rw [spm, spm, ← Spec.map_comp, ← Spec.map_comp] at h1
    apply eq_zero_of_forall_differentialCoords bas φ₀.hom l
    intro b
    have h4 := Spec.map_injective h1
    have h3 := congrArg (fun h : Γ(Y, V) ⟶ CommRingCat.of (TrivSqZeroExt k k) => (h.hom b).snd) h4
    simpa [ψ, tanHom] using h3

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint

variable {k B C : Type} [CommRing k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C]

theorem omegaRel_subsingleton (hs : Function.Surjective (KaehlerDifferential.mapBaseChange k B C)) :
    Subsingleton Ω[C⁄B] := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ ω : Ω[C⁄B], ω = 0 := by
    intro ω
    obtain ⟨ω', rfl⟩ := KaehlerDifferential.map_surjective k B C ω
    obtain ⟨t, rfl⟩ := hs ω'
    exact (KaehlerDifferential.exact_mapBaseChange_map k B C).apply_apply_eq_zero t
  rw [h0 a, h0 b]

theorem subsingleton_h1Cotangent_of_injective_mapBaseChange [Subsingleton (Algebra.H1Cotangent k C)]
    (hi : Function.Injective (KaehlerDifferential.mapBaseChange k B C)) :
    Subsingleton (Algebra.H1Cotangent B C) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : Algebra.H1Cotangent B C, x = 0 := by
    intro x
    have h1 : Algebra.H1Cotangent.δ k B C x = 0 := by
      apply hi
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k B C).apply_apply_eq_zero x
    obtain ⟨y, rfl⟩ := ((Algebra.H1Cotangent.exact_map_δ k B C) x).mp h1
    rw [Subsingleton.elim y 0, map_zero]
  rw [h0 a, h0 b]

theorem etale_of_bij [Algebra.FinitePresentation B C]
    [Subsingleton (Algebra.H1Cotangent k C)]
    (hb : Function.Bijective (KaehlerDifferential.mapBaseChange k B C)) : Algebra.Etale B C := by
  have : Subsingleton Ω[C⁄B] := omegaRel_subsingleton hb.2
  have : Subsingleton (Algebra.H1Cotangent B C) := subsingleton_h1Cotangent_of_injective_mapBaseChange hb.1
  have : Algebra.IsStandardSmooth B C :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential (Module.Basis.empty (ι := Empty) Ω[C⁄B])
      (by rintro _ ⟨i, _⟩; exact i.elim)
  have : Algebra.FormallyUnramified B C := ⟨inferInstance⟩
  exact Algebra.Etale.iff_formallyUnramified_and_smooth.mpr ⟨inferInstance, inferInstance⟩

theorem bij_of_surj {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    {n : ℕ} (bM : Module.Basis (Fin n) S M) (bN : Module.Basis (Fin n) S N) (f : M →ₗ[S] N)
    (hf : Function.Surjective f) : Function.Bijective f := by
  let e : N ≃ₗ[S] M := bN.equiv bM (Equiv.refl _)
  have hs : Function.Surjective (e.toLinearMap ∘ₗ f) := e.surjective.comp hf
  have : Module.Finite S M := Module.Finite.of_basis bM
  have hi := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ f) hs
  exact ⟨fun a b h => hi (by simp [h]), hf⟩

theorem etale_of_surj [Algebra.FinitePresentation B C] [Subsingleton (Algebra.H1Cotangent k C)] {n : ℕ}
    (bB : Module.Basis (Fin n) B Ω[B⁄k]) (bC : Module.Basis (Fin n) C Ω[C⁄k])
    (hs : Function.Surjective (KaehlerDifferential.mapBaseChange k B C)) : Algebra.Etale B C :=
  etale_of_bij (bij_of_surj (Algebra.TensorProduct.basis C bB) bC _ hs)

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint

variable {B C k : Type} [CommRing B] [CommRing C] [Algebra B C] [Field k]

def tanHom1 (φ : C →+* k) (lam : Ω[C⁄B] →+ k) (hsmul : ∀ (c : C) ω, lam (c • ω) = φ c * lam ω) :
    C →+* TrivSqZeroExt k k where
  toFun b := TrivSqZeroExt.inl (φ b) + TrivSqZeroExt.inr (lam (KaehlerDifferential.D B C b))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, hsmul, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

theorem lam_zero (φ : C →+* k)
    (h : ∀ z : C →+* TrivSqZeroExt k k, (TrivSqZeroExt.fstHom k k k).toRingHom.comp z = φ →
      z.comp (algebraMap B C) = (TrivSqZeroExt.inlHom k k).comp (φ.comp (algebraMap B C)) →
      z = (TrivSqZeroExt.inlHom k k).comp φ)
    (lam : Ω[C⁄B] →+ k) (hsmul : ∀ (c : C) ω, lam (c • ω) = φ c * lam ω) (ω : Ω[C⁄B]) : lam ω = 0 := by
  have hz := h (tanHom1 φ lam hsmul) (by ext; simp [tanHom1]) (by ext <;> simp [tanHom1])
  have hd : ∀ c : C, lam (KaehlerDifferential.D B C c) = 0 := by
    intro c
    have := congrArg (fun z : C →+* TrivSqZeroExt k k => (z c).snd) hz
    simpa [tanHom1] using this
  have hω : ω ∈ Submodule.span C (Set.range (KaehlerDifferential.D B C)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact hd c
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [hsmul, hx, mul_zero]

theorem omega_le_smul [Algebra k C] (φ : C →ₐ[k] k)
    (h : ∀ z : C →+* TrivSqZeroExt k k, (TrivSqZeroExt.fstHom k k k).toRingHom.comp z = (φ : C →+* k) →
      z.comp (algebraMap B C) = (TrivSqZeroExt.inlHom k k).comp ((φ : C →+* k).comp (algebraMap B C)) →
      z = (TrivSqZeroExt.inlHom k k).comp (φ : C →+* k)) (ω : Ω[C⁄B]) :
    ω ∈ (RingHom.ker (φ : C →+* k)) • (⊤ : Submodule C Ω[C⁄B]) := by
  by_contra hω
  set N := (RingHom.ker (φ : C →+* k)) • (⊤ : Submodule C Ω[C⁄B]) with hN
  letI : Module k (Ω[C⁄B] ⧸ N) := Module.compHom _ (algebraMap k C)
  have hv : N.mkQ ω ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (Ω[C⁄B] ⧸ N), f (N.mkQ ω) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff k _).mp hc)
  have key : ∀ (c : C) (v : Ω[C⁄B] ⧸ N), c • v = (algebraMap k C (φ c)) • v := by
    intro c v
    induction v using Submodule.Quotient.induction_on with
    | _ w =>
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← sub_smul]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      simp [RingHom.mem_ker]
  let lam : Ω[C⁄B] →+ k := f.toAddMonoidHom.comp N.mkQ.toAddMonoidHom
  have hs : ∀ (c : C) w, lam (c • w) = (φ : C →+* k) c * lam w := by
    intro c w
    show f (N.mkQ (c • w)) = φ c * f (N.mkQ w)
    rw [LinearMap.map_smul, key]
    exact f.map_smul (φ c) (N.mkQ w)
  exact hf (lam_zero (φ : C →+* k) h lam hs ω)

theorem etale_away {k B C : Type} [Field k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C] [Algebra B C]
    [IsScalarTower k B C] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k B]
    [Algebra.IsStandardSmoothOfRelativeDimension n k C] (φ : C →ₐ[k] k)
    (h : ∀ z : C →+* TrivSqZeroExt k k, (TrivSqZeroExt.fstHom k k k).toRingHom.comp z = (φ : C →+* k) →
      z.comp (algebraMap B C) = (TrivSqZeroExt.inlHom k k).comp ((φ : C →+* k).comp (algebraMap B C)) →
      z = (TrivSqZeroExt.inlHom k k).comp (φ : C →+* k)) :
    ∃ g : C, φ g ≠ 0 ∧ Algebra.Etale B (Localization.Away g) := by
  have : Algebra.IsStandardSmooth k C := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.IsStandardSmooth k B := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.FiniteType B C := Algebra.FiniteType.of_restrictScalars_finiteType k B C
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker (φ : C →+* k)) (⊤ : Submodule C Ω[C⁄B]) (Module.Finite.fg_top)
    (fun ω _ => omega_le_smul φ h ω)
  have hφr : φ r = 1 := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hr1
    simpa using hr1
  refine ⟨r, by simp [hφr], ?_⟩
  have hmap : ∀ c : C, KaehlerDifferential.map B B C (Localization.Away r) (KaehlerDifferential.D B C c) = 0 := by
    intro c
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r
    apply (hu.smul_left_cancel).mp
    rw [smul_zero, algebraMap_smul, ← LinearMap.map_smul, hr _ trivial, map_zero]
  have hsub : Subsingleton Ω[(Localization.Away r)⁄B] := by
    have hs := KaehlerDifferential.span_range_map_derivation_of_isLocalization B C (Localization.Away r)
      (Submonoid.powers r)
    have : Set.range (KaehlerDifferential.map B B C (Localization.Away r) ∘ KaehlerDifferential.D B C) ⊆ {0} := by
      rintro _ ⟨c, rfl⟩
      exact hmap c
    have htop : (⊤ : Submodule (Localization.Away r) Ω[(Localization.Away r)⁄B]) ≤ ⊥ := by
      rw [← hs, Submodule.span_le]
      intro x hx
      simpa using this hx
    refine ⟨fun a b => ?_⟩
    have ha := htop (Submodule.mem_top (x := a))
    have hb := htop (Submodule.mem_top (x := b))
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]
  have hu : IsUnit ((φ : C →+* k) r) := by simp [hφr]
  let ψ : Localization.Away r →+* k := IsLocalization.Away.lift r hu
  have : Nontrivial (Localization.Away r) := ψ.domain_nontrivial
  have : Nontrivial B := ((φ : C →+* k).comp (algebraMap B C)).domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 C (Localization.Away r) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away r
  have hCg : Algebra.IsStandardSmoothOfRelativeDimension n k (Localization.Away r) := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans (R := k) (S := C) (T := Localization.Away r) n 0
    simpa using this
  have : Algebra.IsStandardSmooth k (Localization.Away r) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Algebra.FiniteType B (Localization.Away r) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k B (Localization.Away r)
  have : Algebra.FinitePresentation B (Localization.Away r) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨bB⟩ := basisOmega (A := k) (B := B) n
  obtain ⟨bC⟩ := basisOmega (A := k) (B := Localization.Away r) n
  refine etale_of_surj (k := k) bB bC ?_
  intro y
  have h0 : KaehlerDifferential.map k B (Localization.Away r) (Localization.Away r) y = 0 := Subsingleton.elim _ _
  exact (KaehlerDifferential.exact_mapBaseChange_map k B (Localization.Away r) y).mp h0

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint
open _root_.UnitaryShimuraModels

theorem exists_algHom_ker_eq_maximal {k C : Type} [Field k] [IsAlgClosed k] [CommRing C] [Algebra k C] [Algebra.FiniteType k C]
    (m : Ideal C) [m.IsMaximal] : ∃ φ : C →ₐ[k] k, RingHom.ker (φ : C →+* k) = m := by
  let _ : Field (C ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (C ⧸ m)
  have hb : Function.Bijective (Algebra.ofId k (C ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId k (C ⧸ m)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext c
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

theorem stdIso (k : Type) [Field k] :
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).IsStandardSmoothOfRelativeDimension 0 := by
  rw [RingHom.IsStandardSmoothOfRelativeDimension]
  algebraize [(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)

theorem chartK (k : Type) [Field k] (n : ℕ) {Y : SmallScheme₄} (g : Y ⟶ Sp k) [SmoothOfRelativeDimension n g]
    (y : Y) (O : Y.Opens) (hy : y ∈ O) :
    ∃ (V : Y.Opens) (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ ⊤), y ∈ V ∧ V ≤ O ∧
      ((g.appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨W, hW, V0, hV0, hyV0, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := g) y
  have hWt : W = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have h1 : g y ∈ W := e hyV0
    rwa [Subsingleton.elim (α := PrimeSpectrum k) p (g y)]
  subst hWt
  obtain ⟨h, hle, hyh⟩ := hV0.exists_basicOpen_le (V := O) ⟨y, hy⟩ hyV0
  refine ⟨Y.basicOpen h, hV0.basicOpen h, le_top, hyh, hle, ?_⟩
  have heq : g.appLE ⊤ (Y.basicOpen h) le_top =
      g.appLE ⊤ V0 e ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op := (g.appLE_map _ _).symm
  have : IsLocalization.Away h Γ(Y, Y.basicOpen h) := hV0.isLocalization_basicOpen h
  have hl := RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (R := Γ(Y, V0)) (Rᵣ := Γ(Y, Y.basicOpen h)) h
  have h3 := hl.comp (hs.comp (stdIso k))
  convert h3 using 2
  · simp
  · rw [heq]; rfl

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint
open _root_.UnitaryShimuraModels

theorem etaleNearAux (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Y X : SmallScheme₄) (f : X ⟶ Sp k) (π : Y ⟶ X)
    [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension n (π ≫ f)]
    (htan : ∀ z : Sp (TrivSqZeroExt k k) ⟶ Y, z ≫ π ≫ f = spm (algebraMap k _) →
      spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z ≫ π = z ≫ π →
      spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z = z) (y : Y) (hy : y ∈ closedPoints Y) :
    ∃ V : Y.Opens, y ∈ V ∧ Etale (V.ι ≫ π) := by
  obtain ⟨U, hU, eU, hxU, -, hB⟩ := chartK k n f (π y) ⊤ trivial
  obtain ⟨V, hV, eV, hyV, hVU, hC⟩ := chartK k n (π ≫ f) y (π ⁻¹ᵁ U) hxU
  let _ : Algebra k Γ(X, U) :=
    ((f.appLE ⊤ U eU).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  let _ : Algebra k Γ(Y, V) :=
    (((π ≫ f).appLE ⊤ V eV).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  let _ : Algebra Γ(X, U) Γ(Y, V) := (π.appLE U V hVU).hom.toAlgebra
  have hcomp : (π ≫ f).appLE ⊤ V eV = f.appLE ⊤ U eU ≫ π.appLE U V hVU := by
    rw [Scheme.Hom.appLE_comp_appLE]
  have : IsScalarTower k Γ(X, U) Γ(Y, V) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    simp only [RingHom.algebraMap_toAlgebra, hcomp, CommRingCat.hom_comp, RingHom.comp_assoc]
  have : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X, U) := hB
  have : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(Y, V) := hC
  have : Algebra.IsStandardSmooth k Γ(Y, V) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have hmax := hV.primeIdealOf_isMaximal_of_isClosed ⟨y, hyV⟩ hy
  obtain ⟨φ, hker⟩ := exists_algHom_ker_eq_maximal (k := k) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  have htanR : ∀ z : Γ(Y, V) →+* TrivSqZeroExt k k,
      (TrivSqZeroExt.fstHom k k k).toRingHom.comp z = (φ : Γ(Y, V) →+* k) →
      z.comp (algebraMap Γ(X, U) Γ(Y, V)) =
        (TrivSqZeroExt.inlHom k k).comp ((φ : Γ(Y, V) →+* k).comp (algebraMap Γ(X, U) Γ(Y, V))) →
      z = (TrivSqZeroExt.inlHom k k).comp (φ : Γ(Y, V) →+* k) := by
    intro z h1 h2
    have hk : z.comp (algebraMap k Γ(Y, V)) = algebraMap k (TrivSqZeroExt k k) := by
      ext a
      · have := congrArg (fun w => (w (algebraMap k Γ(X, U) a)).fst) h2
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] at this
        simp [this, TrivSqZeroExt.algebraMap_eq_inl]
      · have := congrArg (fun w => (w (algebraMap k Γ(X, U) a)).snd) h2
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] at this
        simp [this, TrivSqZeroExt.algebraMap_eq_inl]
    let Z : Sp (TrivSqZeroExt k k) ⟶ Y := Spec.map (CommRingCat.ofHom z) ≫ hV.fromSpec
    have ha : Z ≫ π ≫ f = spm (algebraMap k _) := by
      show (Spec.map (CommRingCat.ofHom z) ≫ hV.fromSpec) ≫ π ≫ f = _
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec (π ≫ f) (isAffineOpen_top _) hV eV,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, spm]
      congr 1
      apply CommRingCat.hom_ext
      exact hk
    have hb : spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ Z ≫ π = Z ≫ π := by
      have hZ : Z ≫ π = Spec.map (CommRingCat.ofHom (z.comp (algebraMap Γ(X, U) Γ(Y, V)))) ≫ hU.fromSpec := by
        show (Spec.map (CommRingCat.ofHom z) ≫ hV.fromSpec) ≫ π = _
        rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec π hU hV hVU, ← Category.assoc,
          ← Spec.map_comp]
        rfl
      rw [hZ, h2, spm, ← Category.assoc, ← Spec.map_comp]
      congr 2
      ext b
      · simp
      · simp
    have hc := htan Z ha hb
    rw [spm, ← Category.assoc, ← Spec.map_comp] at hc
    have e2 := Spec.map_injective ((cancel_mono hV.fromSpec).mp hc)
    have e3 : ∀ c, TrivSqZeroExt.map (0 : k →ₗ[k] k) (z c) = z c :=
      fun c => congrArg (fun w => w.hom c) e2
    ext c
    · simpa using RingHom.congr_fun h1 c
    · rw [← e3 c]; simp
  obtain ⟨g, hg, hE⟩ := etale_away n φ htanR
  let j := Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) (Localization.Away g))) ≫ hV.fromSpec
  refine ⟨j.opensRange, ?_, ?_⟩
  · have hq : hV.primeIdealOf ⟨y, hyV⟩ ∈
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) (Localization.Away g)))).opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway]
      change g ∉ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
      rw [← hker]
      simpa [RingHom.mem_ker] using hg
    obtain ⟨q, hq'⟩ := hq
    refine ⟨q, ?_⟩
    simp only [j, Scheme.Hom.comp_apply, hq']
    exact hV.fromSpec_primeIdealOf ⟨y, hyV⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp j, Category.assoc]
    have hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Localization.Away g))) ≫
        hU.fromSpec := by
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec π hU hV hVU, ← Category.assoc,
        ← Spec.map_comp]
      congr 1
    rw [hj]
    have hE' : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Localization.Away g)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr hE
    infer_instance

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.EtaleCriterionNearPoint
open _root_.UnitaryShimuraModels

theorem eq_top_of_closedPoints {Y : SmallScheme₄} [JacobsonSpace Y] (U : Y.Opens) (h : closedPoints Y ⊆ U) :
    U = ⊤ := by
  by_contra hne
  have hne' : ((U : Set Y)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h'
    exact hne (SetLike.coe_injective (by simpa using h'))
  obtain ⟨y, hy1, hy2⟩ := nonempty_inter_closedPoints hne' U.isOpen.isClosed_compl.isLocallyClosed
  exact hy1 (h hy2)

theorem etaleNear (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Y X : SmallScheme₄) (f : X ⟶ Sp k) (π : Y ⟶ X)
    [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension n (π ≫ f)]
    (htan : ∀ z : Sp (TrivSqZeroExt k k) ⟶ Y, z ≫ π ≫ f = spm (algebraMap k _) →
      spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z ≫ π = z ≫ π →
      spm (TrivSqZeroExt.map (0 : k →ₗ[k] k)).toRingHom ≫ z = z) (y : Y) (hy : y ∈ closedPoints Y) :
    ∃ V : Y.Opens, y ∈ V ∧ Etale (V.ι ≫ π) :=
  etaleNearAux k n Y X f π htan y hy

theorem etCrit : UnitaryVanishing.EtCrit := by
  intro k _ _ n Y X f π _ _ htan
  have : SmoothOfRelativeDimension n (π ≫ f) := inferInstance
  have : Smooth (π ≫ f) := SmoothOfRelativeDimension.smooth n (π ≫ f)
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (π ≫ f)
  choose V hV hE using fun y : closedPoints Y => etaleNear k n Y X f π htan y.1 y.2
  have hL : IsZariskiLocalAtSource @Etale.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale.{0}) V ?_ hE
  apply eq_top_of_closedPoints
  intro y hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hV ⟨y, hy⟩⟩

end UnitaryCusps.EtaleCriterionNearPoint
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels

theorem tanEx_of : TanEx := by
  intro O k _ _ ρ n X f U _ x₀ hx hU
  have hr : Set.range x₀ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hU (Set.mem_univ t)
  obtain ⟨x, h1, h2, h3⟩ := UnitaryCusps.EtaleCriterionNearPoint.tanCore O k ρ n U (U.ι ≫ f) (IsOpenImmersion.lift U.ι x₀ hr)
    (by rw [← Category.assoc, IsOpenImmersion.lift_fac, hx])
  refine ⟨x ≫ U.ι, by rw [Category.assoc, h1], by rw [← Category.assoc, h2, IsOpenImmersion.lift_fac], ?_⟩
  intro l hl
  apply h3 l
  rw [← Category.assoc, ← Category.assoc] at hl
  exact (cancel_mono U.ι).mp hl

theorem etCrit_of : EtCrit := UnitaryCusps.EtaleCriterionNearPoint.etCrit

end UnitaryVanishing
end
end
section
open IsLocalRing
noncomputable section
namespace UnitaryCusps
namespace SmoothSpecialFibrePoints

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (ι : O →+* V) [IsLocalHom ι]
  {A : Type} [CommRing A] (g : O →+* A)

theorem assocPow (hι : Function.Injective ι) (ϖ : O) (hϖ : Irreducible ϖ)
    (hJ : ∀ a : A, (∀ M : Ideal A, M.IsMaximal → g ϖ ∈ M → a ∈ M) →
      ∃ b, a = g ϖ * b)
    (hpt : ∀ M : Ideal A, M.IsMaximal → g ϖ ∈ M →
      ∃ φ : A →+* V, φ.comp g = ι ∧ ∀ a ∈ M, φ a ∈ nonunits V)
    (t : O) (ht : t ≠ 0) : ∀ (m : ℕ) (δ : A), δ ∣ g t →
      (∀ φ : A →+* V, φ.comp g = ι → Associated (φ δ) (ι ϖ ^ m)) →
      Associated δ (g ϖ ^ m) := by
  have hϖι : ¬ IsUnit (ι ϖ) := fun h => hϖ.not_isUnit ((isUnit_map_iff ι ϖ).mp h)
  have hϖ0 : ι ϖ ≠ 0 := by
    intro h; apply hϖ.ne_zero; apply hι; rw [h, map_zero]
  have hφ : ∀ φ : A →+* V, φ.comp g = ι → ∀ o, φ (g o) = ι o := by
    intro φ h o; rw [← h]; rfl
  intro m
  induction m with
  | zero =>
    intro δ hδ hpts
    simp only [pow_zero] at hpts ⊢
    rw [associated_one_iff_isUnit]
    by_contra hu
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {δ}) (by
      rwa [Ne, Ideal.span_singleton_eq_top])
    have hδM : δ ∈ M := hle (Ideal.mem_span_singleton_self δ)
    obtain ⟨N, hN⟩ := IsDiscreteValuationRing.associated_pow_irreducible ht hϖ
    obtain ⟨u, hu'⟩ := hN.symm
    have htM : g t ∈ M := by
      obtain ⟨e, he⟩ := hδ; rw [he]; exact M.mul_mem_right e hδM
    have hpM : g ϖ ^ N ∈ M := by
      have : g (ϖ ^ N) = g t * g (↑u⁻¹ : O) := by
        rw [← hu', ← map_mul, mul_assoc, Units.mul_inv, mul_one]
      rw [← map_pow, this]; exact M.mul_mem_right _ htM
    have hϖM : g ϖ ∈ M := hM.isPrime.mem_of_pow_mem N hpM
    obtain ⟨φ, hφc, hφM⟩ := hpt M hM hϖM
    exact hφM δ hδM (associated_one_iff_isUnit.mp (hpts φ hφc))
  | succ m ih =>
    intro δ hδ hpts
    have hmem : ∀ M : Ideal A, M.IsMaximal → g ϖ ∈ M → δ ∈ M := by
      intro M hM hϖM
      obtain ⟨φ, hφc, hφM⟩ := hpt M hM hϖM
      have hle : M ≤ Ideal.comap φ (maximalIdeal V) := fun a ha => hφM a ha
      have hne : Ideal.comap φ (maximalIdeal V) ≠ ⊤ := by
        rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]
        exact (maximalIdeal.isMaximal V).ne_top ∘ (Ideal.eq_top_iff_one _).mpr
      have heq := hM.eq_of_le hne hle
      rw [heq, Ideal.mem_comap]
      show φ δ ∈ nonunits V
      intro hu
      apply hϖι
      have h1 : IsUnit (ι ϖ ^ (m + 1)) := ((hpts φ hφc).isUnit_iff).mp hu
      exact isUnit_of_dvd_unit (dvd_pow_self _ (Nat.succ_ne_zero m)) h1
    obtain ⟨δ₁, rfl⟩ := hJ δ hmem
    have hδ₁ : δ₁ ∣ g t := by
      obtain ⟨e, he⟩ := hδ; exact ⟨g ϖ * e, by rw [he]; ring⟩
    have hpts₁ : ∀ φ : A →+* V, φ.comp g = ι → Associated (φ δ₁) (ι ϖ ^ m) := by
      intro φ hφc
      have h := hpts φ hφc
      rw [map_mul, hφ φ hφc, pow_succ'] at h
      exact Associated.of_mul_left h (Associated.refl _) hϖ0
    have := ih δ₁ hδ₁ hpts₁
    rw [pow_succ']
    exact Associated.mul_left _ this

end SmoothSpecialFibrePoints
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UnitaryCusps
namespace SmoothSpecialFibrePoints
open _root_.UnitaryShimuraModels

theorem covAff (X : SmallScheme₄) (U : X.Opens) : U ≤ ⨆ i : {V : X.Opens // IsAffineOpen V ∧ V ≤ U}, i.1 := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
  exact Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hxV⟩

theorem eqLoc (X : SmallScheme₄) (W : X.Opens) (s t : Γ(X, W))
    (h : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hVW : V ≤ W),
      X.presheaf.map (homOfLE hVW).op s = X.presheaf.map (homOfLE hVW).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun i : {V : X.Opens // IsAffineOpen V ∧ V ≤ W} => i.1) W
    (fun i => homOfLE i.2.2) (covAff X W) s t (fun i => h i.1 i.2.1 i.2.2)

theorem presheaf_res_res (X : SmallScheme₄) {A B C : X.Opens} (h1 : A ≤ B) (h2 : B ≤ C) (s : Γ(X, C)) :
    X.presheaf.map (homOfLE h1).op (X.presheaf.map (homOfLE h2).op s) =
      X.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem glueDvd (X : SmallScheme₄) (U : X.Opens) (a b : Γ(X, U))
    (hnz : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (c : Γ(X, V)),
      X.presheaf.map (homOfLE hVU).op b * c = 0 → c = 0)
    (hd : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U),
      X.presheaf.map (homOfLE hVU).op b ∣ X.presheaf.map (homOfLE hVU).op a) : b ∣ a := by
  classical
  let I := {V : X.Opens // IsAffineOpen V ∧ V ≤ U}
  let c : ∀ i : I, Γ(X, i.1) := fun i => (hd i.1 i.2.1 i.2.2).choose
  have hc : ∀ i : I, X.presheaf.map (homOfLE i.2.2).op a = X.presheaf.map (homOfLE i.2.2).op b * c i :=
    fun i => (hd i.1 i.2.1 i.2.2).choose_spec
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 (fun i : I => i.1) c := by
    intro i j
    apply eqLoc
    intro W hW hWij
    have hWU : W ≤ U := hWij.trans (inf_le_left.trans i.2.2)
    apply sub_eq_zero.mp
    apply hnz W hW hWU
    change X.presheaf.map (homOfLE hWU).op b * (X.presheaf.map (homOfLE hWij).op
      (X.presheaf.map (homOfLE (inf_le_left : i.1 ⊓ j.1 ≤ i.1)).op (c i)) -
      X.presheaf.map (homOfLE hWij).op (X.presheaf.map (homOfLE (inf_le_right : i.1 ⊓ j.1 ≤ j.1)).op (c j))) = 0
    have ei : X.presheaf.map (homOfLE hWU).op b * X.presheaf.map (homOfLE (hWij.trans inf_le_left)).op (c i) =
        X.presheaf.map (homOfLE hWU).op a := by
      rw [← presheaf_res_res X (hWij.trans inf_le_left) i.2.2 b, ← presheaf_res_res X (hWij.trans inf_le_left) i.2.2 a, hc i, map_mul]
    have ej : X.presheaf.map (homOfLE hWU).op b * X.presheaf.map (homOfLE (hWij.trans inf_le_right)).op (c j) =
        X.presheaf.map (homOfLE hWU).op a := by
      rw [← presheaf_res_res X (hWij.trans inf_le_right) j.2.2 b, ← presheaf_res_res X (hWij.trans inf_le_right) j.2.2 a, hc j, map_mul]
    rw [presheaf_res_res, presheaf_res_res, mul_sub, ei, ej, sub_self]
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun i : I => i.1) U
    (fun i => homOfLE i.2.2) (covAff X U) c hcomp
  let s' : Γ(X, U) := s
  refine ⟨s', eqLoc X U _ _ fun V hV hVU => ?_⟩
  have := hs ⟨V, hV, hVU⟩
  change X.presheaf.map (homOfLE hVU).op s = c ⟨V, hV, hVU⟩ at this
  rw [map_mul, this, ← hc ⟨V, hV, hVU⟩]

theorem glueAssoc (X : SmallScheme₄) (U : X.Opens) (a b : Γ(X, U))
    (h : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U),
      (∀ c : Γ(X, V), X.presheaf.map (homOfLE hVU).op b * c = 0 → c = 0) ∧
      Associated (X.presheaf.map (homOfLE hVU).op a) (X.presheaf.map (homOfLE hVU).op b)) :
    Associated a b := by
  have hnzb := fun V hV hVU => (h V hV hVU).1
  have hnza : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (c : Γ(X, V)),
      X.presheaf.map (homOfLE hVU).op a * c = 0 → c = 0 := by
    intro V hV hVU c hc
    obtain ⟨u, hu⟩ := (h V hV hVU).2
    have := (h V hV hVU).1 (↑u⁻¹ * c) (by rw [← hu, mul_assoc, ← mul_assoc (↑u : Γ(X, V)), u.mul_inv, one_mul, hc])
    simpa using this
  obtain ⟨v, hv⟩ := glueDvd X U a b hnzb fun V hV hVU => (h V hV hVU).2.symm.dvd
  obtain ⟨w, hw⟩ := glueDvd X U b a hnza fun V hV hVU => (h V hV hVU).2.dvd
  have hglob : ∀ c : Γ(X, U), b * c = 0 → c = 0 := by
    intro c hc
    apply eqLoc
    intro V hV hVU
    rw [map_zero]
    apply hnzb V hV hVU
    rw [← map_mul, hc, map_zero]
  have hvw : v * w = 1 := by
    have h0 : b * (v * w - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← hv, ← hw, sub_self]
    exact sub_eq_zero.mp (hglob _ h0)
  exact ⟨⟨w, v, by rw [mul_comm, hvw], hvw⟩, hw.symm⟩

end SmoothSpecialFibrePoints
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryCusps
namespace SmoothSpecialFibrePoints
open _root_.UnitaryShimuraModels

def sectionsStructureMap {O : Type} [CommRing O] {X : SmallScheme₄} (f : X ⟶ Sp O) (V : X.Opens) : O →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (.of O)).inv ≫ f.appLE ⊤ V le_top).hom

theorem eq_zero_of_const_mul_eq_zero_of_smooth {O A : Type} [CommRing O] [IsDomain O] [CommRing A] (g : O →+* A) (hg : g.Smooth) (ϖ : O)
    (hϖ : ϖ ≠ 0) (c : A) (h : g ϖ * c = 0) : c = 0 := by
  let _ := g.toAlgebra
  have hf : Module.Flat O A := hg.flat
  have reg : IsSMulRegular O ϖ := fun a b hab => mul_left_cancel₀ hϖ hab
  have := IsSMulRegular.of_flat (S := A) reg
  apply this
  change g ϖ * c = g ϖ * 0
  rw [mul_zero, h]

theorem smooth_sections_of_le_smoothLocus {O : Type} [CommRing O] (X : SmallScheme₄) (f : X ⟶ Sp O) (U : X.Opens) [Smooth (U.ι ≫ f)]
    (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U) : (sectionsStructureMap f V).Smooth := by
  have h1 : Smooth (V.ι ≫ f) := by
    rw [← Scheme.homOfLE_ι X hVU, Category.assoc]; infer_instance
  have : IsAffine V := hV
  have h2 := (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp h1
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop] at h2
  have key : ∀ (W : X.Opens) (_ : W = V) (e : W ≤ f ⁻¹ᵁ ⊤), RingHom.Smooth (f.appLE ⊤ W e).hom →
      RingHom.Smooth (f.appLE ⊤ V le_top).hom := by
    rintro W rfl e h; exact h
  have h3 : RingHom.Smooth (f.appLE ⊤ V le_top).hom := key _ (Scheme.Opens.ι_image_top V) le_top h2
  exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of O)).inv.hom)
    (by exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of O)).inv)) h3

theorem affTr {O : Type} [CommRing O] {R : Type} [CommRing R] (ι : O →+* R) (X : SmallScheme₄) (f : X ⟶ Sp O)
    (U V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U) (φ : Γ(X, V) →+* R) (hφ : φ.comp (sectionsStructureMap f V) = ι) :
    ∃ (y : Sp R ⟶ X) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = spm ι ∧
      ∀ d : Γ(X, U), (Scheme.ΓSpecIso (.of R)).hom (y.appLE U ⊤ h d) = φ (X.presheaf.map (homOfLE hVU).op d) := by
  let y : Sp R ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
  have h : ⊤ ≤ y ⁻¹ᵁ U := by
    intro x _
    show y.base x ∈ U
    apply hVU
    have hm : y.base x ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at hm
  refine ⟨y, h, ?_, ?_⟩
  · have e1 := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp O)) hV le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e1
    simp only [y, Category.assoc, ← e1, ← Spec.map_comp]
    show Spec.map _ = Spec.map _
    congr 1
    ext o
    rw [← hφ]
    rfl
  · intro d
    rw [← CommRingCat.comp_apply]
    have h0 : ⊤ ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ U) := h
    have key : y.appLE U ⊤ h = hV.fromSpec.app U ≫ (Spec.map (CommRingCat.ofHom φ)).appLE _ ⊤ h0 :=
      Scheme.Hom.comp_appLE _ _ _ _ _
    have key2 : ∀ e, (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ e = (Spec.map (CommRingCat.ofHom φ)).appTop := by
      intro e
      exact (Scheme.Hom.app_eq_appLE (U := ⊤) _).symm
    have : y.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom =
        X.presheaf.map (homOfLE hVU).op ≫ CommRingCat.ofHom φ := by
      rw [key, IsAffineOpen.fromSpec_app_of_le _ _ hVU]
      simp only [Category.assoc]
      congr 1
      rw [Scheme.Hom.map_appLE_assoc, key2, Scheme.ΓSpecIso_naturality]
      exact (Scheme.ΓSpecIso Γ(X, V)).inv_hom_id_assoc _
    rw [this]; rfl

end SmoothSpecialFibrePoints
end UnitaryCusps
end
end
section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryCusps
namespace SmoothSpecialFibrePoints

theorem isReduced_specialFibre_of_smooth {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] (g : O →+* A)
    (hg : g.Smooth) (ϖ : O) (hϖ : Irreducible ϖ) : IsReduced (A ⧸ Ideal.span {g ϖ}) := by
  classical
  let _ := g.toAlgebra
  have : Algebra.Smooth O A := hg
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  have : UniqueFactorizationMonoid (O ⧸ maximalIdeal O) := inferInstance
  have hT : IsReduced (A ⊗[O] (O ⧸ maximalIdeal O)) := by
    have : Algebra.Smooth (O ⧸ maximalIdeal O) ((O ⧸ maximalIdeal O) ⊗[O] A) := inferInstance
    have hred : IsReduced ((O ⧸ maximalIdeal O) ⊗[O] A) := by
      apply isReduced_ofLocalizationMaximal
      intro J hJ
      have := (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime (O ⧸ maximalIdeal O)
        ((O ⧸ maximalIdeal O) ⊗[O] A) J (Localization.AtPrime J)).1
      infer_instance
    exact isReduced_of_injective (Algebra.TensorProduct.comm O A (O ⧸ maximalIdeal O)).toRingEquiv.toRingHom
      (Algebra.TensorProduct.comm O A (O ⧸ maximalIdeal O)).injective
  have hmap : (maximalIdeal O).map (algebraMap O A) = Ideal.span {g ϖ} := by
    rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]; rfl
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (maximalIdeal O)
  rw [← hmap]
  exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective

theorem jacobson_dvd_of_mem_maximal_of_smooth {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] (g : O →+* A)
    (hg : g.Smooth) (ϖ : O) (hϖ : Irreducible ϖ) (a : A)
    (ha : ∀ M : Ideal A, M.IsMaximal → g ϖ ∈ M → a ∈ M) : ∃ b, a = g ϖ * b := by
  classical
  have hred := isReduced_specialFibre_of_smooth g hg ϖ hϖ
  have hI : g ϖ ∈ Ideal.span {g ϖ} := Ideal.subset_span rfl
  have hMo : maximalIdeal O ≤ (Ideal.span {g ϖ}).comap g := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hI
  let σ : ResidueField O →+* A ⧸ Ideal.span {g ϖ} := Ideal.quotientMap _ g hMo
  let _ := σ.toAlgebra
  have hσft : σ.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := residue O)
    exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
      (RingHom.FiniteType.of_finitePresentation hg.finitePresentation)
  have : Algebra.FiniteType (ResidueField O) (A ⧸ Ideal.span {g ϖ}) := hσft
  have : IsJacobsonRing (A ⧸ Ideal.span {g ϖ}) := isJacobsonRing_of_finiteType (A := ResidueField O)
  have hrad : (⊥ : Ideal (A ⧸ Ideal.span {g ϖ})).IsRadical := by
    rintro x ⟨n, hn⟩
    exact Ideal.mem_bot.mpr (IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩)
  have hjac := IsJacobsonRing.out ‹IsJacobsonRing (A ⧸ Ideal.span {g ϖ})› hrad
  have hmem : Ideal.Quotient.mk (Ideal.span {g ϖ}) a ∈ (⊥ : Ideal (A ⧸ Ideal.span {g ϖ})).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro N ⟨-, hN⟩
    have hNc : (N.comap (Ideal.Quotient.mk (Ideal.span {g ϖ}))).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have := ha _ hNc (by rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hI]; exact N.zero_mem)
    exact this
  rw [hjac, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hmem
  obtain ⟨b, hb⟩ := hmem
  exact ⟨b, by rw [← hb, mul_comm]⟩

theorem algClosedRes (Ω : Type) [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) :
    IsAlgClosed (ResidueField 𝒪) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPmap, hPdeg, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).mpr (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)) hp
  have hdeg : (P.map (algebraMap 𝒪 Ω)).degree ≠ 0 := by
    rw [hPmon.degree_map, hPdeg]
    intro h
    exact hirr.not_isUnit (hp.degree_le_zero_iff_eq_one.mp h.le ▸ isUnit_one)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral 𝒪 r := ⟨P, hPmon, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h0 : P.eval s = 0 := by
    apply IsFractionRing.injective 𝒪 Ω
    rw [map_zero, ← Polynomial.eval₂_at_apply, hs, ← Polynomial.eval_map]
    exact hr
  refine ⟨residue 𝒪 s, ?_⟩
  rw [← hPmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem resPt (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι] (_hc : 𝒪.subtype.comp ι = algebraMap O Ω)
    {A : Type} [CommRing A] (g : O →+* A) (hg : g.FiniteType) (ϖ : O) (hϖ : Irreducible ϖ)
    (M : Ideal A) (hM : M.IsMaximal) (hϖM : g ϖ ∈ M) :
    ∃ ψ : A →+* ResidueField 𝒪, ψ.comp g = (residue 𝒪).comp ι ∧ ∀ a ∈ M, ψ a = 0 := by
  classical
  have : IsAlgClosed (ResidueField 𝒪) := algClosedRes Ω 𝒪
  have hMo : maximalIdeal O ≤ M.comap g := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]; exact hϖM
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let σ : ResidueField O →+* A ⧸ M := Ideal.quotientMap M g hMo
  let _ := σ.toAlgebra
  have hσ : σ.comp (residue O) = (Ideal.Quotient.mk M).comp g := rfl
  have hσft : σ.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := residue O)
    rw [hσ]
    exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hg
  have : Algebra.FiniteType (ResidueField O) (A ⧸ M) := hσft
  have : Module.Finite (ResidueField O) (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra (ResidueField O) (ResidueField 𝒪) := (ResidueField.map ι).toAlgebra
  let L : A ⧸ M →ₐ[ResidueField O] ResidueField 𝒪 := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk M), ?_, ?_⟩
  · ext o
    have h1 := L.commutes (residue O o)
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact h1
  · intro a ha
    simp only [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

theorem exists_lift_closedPoint_of_smooth (O Ω : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι] (hc : 𝒪.subtype.comp ι = algebraMap O Ω)
    {A : Type} [CommRing A] (g : O →+* A) (hg : g.Smooth) (ϖ : O) (hϖ : Irreducible ϖ)
    (M : Ideal A) (hM : M.IsMaximal) (hϖM : g ϖ ∈ M) :
    ∃ φ : A →+* 𝒪, φ.comp g = ι ∧ ∀ a ∈ M, φ a ∈ nonunits 𝒪 := by
  classical
  obtain ⟨ψ, hψg, hψM⟩ := resPt O Ω 𝒪 ι hc g (RingHom.FiniteType.of_finitePresentation hg.finitePresentation) ϖ hϖ M hM hϖM
  let _ := g.toAlgebra
  have : Module.Flat O A := hg.flat
  have : M.IsPrime := hM.isPrime
  have hMo : maximalIdeal O = M.comap g := by
    refine (maximalIdeal.isMaximal O).eq_of_le ?_ ?_
    · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]
      exact fun h => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]
      exact hϖM
  have : M.LiesOver (maximalIdeal O) := ⟨hMo⟩
  obtain ⟨P, hPM, hP, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal O)) (q := maximalIdeal O) M bot_le
  have hft : LocallyOfFiniteType (UnitaryShimuraModels.spm g) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.FiniteType.of_finitePresentation hg.finitePresentation)
  obtain ⟨y, hy1, hy2⟩ := UnitaryShimuraModels.specL_holds O Ω 𝒪 ι hc (UnitaryShimuraModels.Sp A) (UnitaryShimuraModels.spm g) (UnitaryShimuraModels.spm ψ) (by
      rw [UnitaryShimuraModels.spm, UnitaryShimuraModels.spm, UnitaryShimuraModels.spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψg]) (by
      refine ⟨⟨P, hP⟩, ?_, ?_⟩
      · refine (PrimeSpectrum.le_iff_specializes (R := A) ⟨P, hP⟩ _).mp ?_
        intro a ha
        show ψ a ∈ maximalIdeal (ResidueField 𝒪)
        rw [hψM a (hPM ha)]; exact zero_mem _
      · exact hPl.over.symm)
  refine ⟨(Spec.preimage y).hom, ?_, ?_⟩
  · have h1 : CommRingCat.ofHom g ≫ Spec.preimage y = CommRingCat.ofHom ι := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]; exact hy1
    exact congrArg CommRingCat.Hom.hom h1
  · intro a ha
    have h1 : Spec.preimage y ≫ CommRingCat.ofHom (residue 𝒪) = CommRingCat.ofHom ψ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]; exact hy2
    have h2 : residue 𝒪 ((Spec.preimage y).hom a) = ψ a := congrArg (fun F => F.hom a) h1
    rw [hψM a ha] at h2
    exact (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h2)

end SmoothSpecialFibrePoints
end UnitaryCusps
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section

namespace UnitaryVanishing
open UnitaryCusps.SmoothSpecialFibrePoints

theorem assOf_of : AssociatedOfValuation := by
  intro O Ω _ _ _ _ _ _ _ _ _ 𝒪 ι _ hc X f U _ δ t t₀ ht ht₀ hdiv hpts
  have hι : Function.Injective ι := by
    intro a b h
    apply FaithfulSMul.algebraMap_injective O Ω
    rw [← hc]; simp [h]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible ht₀ hϖ
  apply glueAssoc X U
  intro V hV hVU
  have hsm := smooth_sections_of_le_smoothLocus X f U V hV hVU
  have hnz := eq_zero_of_const_mul_eq_zero_of_smooth (sectionsStructureMap f V) hsm ϖ hϖ.ne_zero
  have hJ := jacobson_dvd_of_mem_maximal_of_smooth (sectionsStructureMap f V) hsm ϖ hϖ
  have hpt := exists_lift_closedPoint_of_smooth O Ω 𝒪 ι hc (sectionsStructureMap f V) hsm ϖ hϖ
  have htr := affTr ι X f U V hV hVU
  have hres : ∀ o : O, X.presheaf.map (homOfLE hVU).op (f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of O)).inv o)) =
      sectionsStructureMap f V o := by
    intro o
    simp only [sectionsStructureMap]
    rw [← CommRingCat.comp_apply]
    erw [Scheme.Hom.appLE_map]
    rfl
  have hnzp : ∀ (n : ℕ) (c : Γ(X, V)), sectionsStructureMap f V ϖ ^ n * c = 0 → c = 0 := by
    intro n
    induction n with
    | zero => intro c h; simpa using h
    | succ n ih => intro c h; apply ih; apply hnz; rw [← mul_assoc, ← pow_succ']; exact h
  refine ⟨fun c hc' => ?_, ?_⟩
  · rw [hres] at hc'
    obtain ⟨u, hu⟩ := hm
    apply hnzp m
    rw [← map_pow, ← hu, map_mul, mul_comm (sectionsStructureMap f V t₀), mul_assoc, hc', mul_zero]
  rw [hres t₀]
  have hdivV : X.presheaf.map (homOfLE hVU).op δ ∣ sectionsStructureMap f V t := by
    obtain ⟨e, he⟩ := hdiv
    exact ⟨X.presheaf.map (homOfLE hVU).op e, by rw [← hres, he, map_mul]⟩
  have hptsV : ∀ φ : Γ(X, V) →+* 𝒪, φ.comp (sectionsStructureMap f V) = ι →
      Associated (φ (X.presheaf.map (homOfLE hVU).op δ)) (ι ϖ ^ m) := by
    intro φ hφ
    obtain ⟨y, h, hy, hyd⟩ := htr φ hφ
    have h1 := hpts y h hy
    rw [hyd] at h1
    exact h1.trans (by rw [← map_pow]; exact hm.map ι)
  have key := assocPow ι (sectionsStructureMap f V) hι ϖ hϖ hJ hpt t ht m _ hdivV hptsV
  exact key.trans (by rw [← map_pow]; exact (hm.map (sectionsStructureMap f V)).symm)

end UnitaryVanishing
end
end

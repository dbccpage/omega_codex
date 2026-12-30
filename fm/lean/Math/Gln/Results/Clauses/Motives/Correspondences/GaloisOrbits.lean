import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Motives.Correspondences.ChowSpreadingOut
import Gln.Results.Clauses.Schemes.ProjectiveSpace.GenericSmoothness

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Topology ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Orbit

variable {T Y Z : Scheme.{0}}

theorem dim_range {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (h : IsEmbedding f) :
    topologicalKrullDim (Set.range f) = topologicalKrullDim A :=
  (IsHomeomorph.topologicalKrullDim_eq _ h.toHomeomorph.isHomeomorph).symm

section dimension

variable {k : Type} [Field k] {z : Z ⟶ Sp k}

theorem dim_eq {d : ℕ} (h : IsPrime d z) : topologicalKrullDim Z = d := by
  obtain ⟨int, proj, U, dense, smooth⟩ := h
  have := Model.proper proj
  obtain ⟨x, hx⟩ := dense.nonempty
  have : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨W, -, V, hV, hx', e, hs⟩ := smooth.exists_isStandardSmoothOfRelativeDimension (⟨x, hx⟩ : U.toScheme)
  have h₁ := Dimension.ringKrullDim_of_appLE _ d hx' e hs
  have h₂ : topologicalKrullDim (Spec Γ(U.toScheme, V)) = topologicalKrullDim (V : Set U.toScheme) :=
    (IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph).symm
  rw [← Dimension.topologicalKrullDim_spec, h₂, Dimension.dense (U.ι ≫ z) V V.isOpen (V.isOpen.dense ⟨_, hx'⟩)] at h₁
  exact (Dimension.dense z U U.isOpen dense).symm.trans h₁

theorem exists_dim [IsIntegral Z] (h : IsProjective z) : ∃ d : ℕ, topologicalKrullDim Z = d := by
  have := Model.proper h
  obtain ⟨A, _, i, _, hi, y, -⟩ := Dimension.exists_chart z (genericPoint Z)
  have : Nonempty (Spec A) := ⟨y⟩
  have : IsDomain A := (affine_isIntegral_iff A).1 (isIntegral_of_isOpenImmersion i)
  obtain ⟨d, hd, -⟩ := Dimension.exists_ringKrullDim_eq_trdeg k A
  have o := i.isOpenEmbedding.isOpen_range
  exact ⟨d, by rw [← Dimension.dense z _ o (o.dense ⟨_, y, rfl⟩), dim_range i.isEmbedding, Dimension.topologicalKrullDim_spec, hd]⟩

end dimension

theorem exists_image (maps : St_maps) {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') {y : Y ⟶ Sp R} {g : T ⟶ Sp R'} [IsIntegral T]
    (hg : IsProjective g) (hy : IsProjective y) (G : T ⟶ Y) (hG : G ≫ y = g ≫ spectrumMap₂ ψ) :
    ∃ (C : Scheme.{0}) (a : C ⟶ Y) (ι : T ⟶ pullback (a ≫ y) (spectrumMap₂ ψ)), IsIntegral C ∧ IsProjective (a ≫ y) ∧ IsClosedImmersion ι ∧
      ι ≫ pullback.fst _ _ ≫ a = G ∧ ι ≫ pullback.snd _ _ = g ∧ DenseRange (ι ≫ pullback.fst _ _) := by
  have := Model.proper hg
  obtain ⟨n, i, hi, rfl⟩ := hg
  obtain ⟨m, hP, -⟩ := Space.exists_isPullback ψ n
  have hw := Model.product maps ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩ hy
  generalize Space.π R n = z at hP hw
  generalize Space.π R' n = z' at hP hG this ⊢
  obtain ⟨Γ, Γ₁, Γ₂⟩ : ∃ Γ : T ⟶ pullback z y, Γ ≫ pullback.fst z y = i ≫ m ∧ Γ ≫ pullback.snd z y = G :=
    ⟨pullback.lift (i ≫ m) G (by rw [hG, Category.assoc, Category.assoc, hP.w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have := Model.proper hw
  have : QuasiCompact (Γ ≫ pullback.snd z y ≫ y) := by rw [← Category.assoc, Γ₂, hG]; infer_instance
  have : QuasiCompact Γ := QuasiCompact.of_comp Γ (pullback.snd z y ≫ y)
  have := GoodModelAlmostAllPrimes.dominant_toImage Γ
  have := IsSchemeTheoreticallyDominant.isReduced Γ.toImage
  have dense := Γ.toImage.denseRange
  have : IrreducibleSpace Γ.image := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← dense.closure_eq, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ Γ.toImage.continuous.continuousOn).closure
  let w : Γ.image ⟶ Sp R := (Γ.imageι ≫ pullback.snd z y) ≫ y
  have hw' : IsProjective w := by
    obtain ⟨N, u, hu, eu⟩ := hw
    exact ⟨N, Γ.imageι ≫ u, inferInstance, by rw [Category.assoc, eu, ← Category.assoc]⟩
  have sq := IsPullback.of_hasPullback w (spectrumMap₂ ψ)
  have fac : Γ.toImage ≫ Γ.imageι ≫ pullback.snd z y = G := by rw [← Category.assoc, Scheme.Hom.toImage_imageι, Γ₂]
  obtain ⟨e, e₁, e₂⟩ : ∃ e : T ⟶ pullback w (spectrumMap₂ ψ), e ≫ pullback.fst w (spectrumMap₂ ψ) = Γ.toImage ∧ e ≫ pullback.snd w (spectrumMap₂ ψ) = i ≫ z' :=
    ⟨pullback.lift Γ.toImage (i ≫ z') (by rw [← hG, ← Category.assoc, fac]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨t, t₁, t₂⟩ : ∃ t : pullback w (spectrumMap₂ ψ) ⟶ Space R' n, t ≫ m = pullback.fst w (spectrumMap₂ ψ) ≫ Γ.imageι ≫ pullback.fst z y ∧
      t ≫ z' = pullback.snd w (spectrumMap₂ ψ) :=
    ⟨hP.lift _ _ (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Γ.imageι]; exact sq.w), hP.lift_fst _ _ _, hP.lift_snd _ _ _⟩
  have : IsProper (t ≫ z') := t₂ ▸ MorphismProperty.of_isPullback (P := @IsProper) sq (Model.proper hw')
  have : IsSeparated t := IsSeparated.of_comp t z'
  have retract : e ≫ t = i := hP.hom_ext
    (by rw [Category.assoc, t₁, ← Category.assoc, e₁, ← Category.assoc, Scheme.Hom.toImage_imageι, Γ₁]) (by rw [Category.assoc, t₂, e₂])
  have : IsClosedImmersion (e ≫ t) := by rwa [retract]
  refine ⟨_, Γ.imageι ≫ pullback.snd z y, e, isIntegral_of_irreducibleSpace_of_isReduced _, hw', IsClosedImmersion.of_comp e t, ?_, e₂, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans fac)
  · exact e₁ ▸ dense

variable {k K : Type} [Field k] [Field K] [Algebra k K] (z : Z ⟶ Sp k)

theorem fixes (σ : Gal(K/k)) : (σ : K →+* K).comp (algebraMap k K) = algebraMap k K := RingHom.ext σ.commutes

theorem gal_fst (σ : Gal(K/k)) : UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [UnitarySimilitudeShimura.galMap, dite_eq_left (fixes σ), pullback.lift_fst, Category.comp_id]

theorem gal_snd (σ : Gal(K/k)) : UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ (σ : K →+* K) := by
  rw [UnitarySimilitudeShimura.galMap, dite_eq_left (fixes σ), pullback.lift_snd]

theorem isIso_gal (σ : Gal(K/k)) : IsIso (UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K)) := by
  have : IsIso (CommRingCat.ofHom (σ : K →+* K)) := σ.toRingEquiv.toCommRingCatIso.isIso_hom
  rw [UnitarySimilitudeShimura.galMap, dite_eq_left (fixes σ)]
  infer_instance

variable [Normal k K]

theorem exists_aut {L : Type} [Field L] (α β : K →+* L) (h : α.comp (algebraMap k K) = β.comp (algebraMap k K)) :
    ∃ σ : Gal(K/k), α.comp (σ : K →+* K) = β := by
  let := α.toAlgebra
  let := (α.comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : K →ₐ[k] L := { β with commutes' := fun x => (RingHom.congr_fun h x).symm }
  exact ⟨φ.restrictNormal' K, RingHom.ext fun x => φ.restrictNormal_commutes K x⟩

theorem exists_conj (x y : UnitarySimilitudeShimura.bc z (algebraMap k K)) (h : pullback.fst z _ x = pullback.fst z _ y) :
    ∃ σ : Gal(K/k), UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) x = y := by
  obtain ⟨w, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  have c := pullback.condition (f := pullback.fst z (spectrumMap₂ (algebraMap k K))) (g := pullback.fst z (spectrumMap₂ (algebraMap k K)))
  generalize pullback.fst (pullback.fst z (spectrumMap₂ (algebraMap k K))) (pullback.fst z (spectrumMap₂ (algebraMap k K))) = u at c ⊢
  generalize pullback.snd (pullback.fst z (spectrumMap₂ (algebraMap k K))) (pullback.fst z (spectrumMap₂ (algebraMap k K))) = v at c ⊢
  obtain ⟨α, hα⟩ := Spec.map_surjective (Scheme.fromSpecResidueField _ w ≫ u ≫ pullback.snd _ _)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (Scheme.fromSpecResidueField _ w ≫ v ≫ pullback.snd _ _)
  have e : CommRingCat.ofHom (algebraMap k K) ≫ α = CommRingCat.ofHom (algebraMap k K) ≫ β := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hα, hβ]
    simp only [Category.assoc]
    rw [← pullback.condition, reassoc_of% c]
  obtain ⟨σ, hσ⟩ := exists_aut (k := k) (K := K) α.hom β.hom (congrArg CommRingCat.Hom.hom e)
  have e' : CommRingCat.ofHom (σ : K →+* K) ≫ α = β := CommRingCat.hom_ext hσ
  have key : Scheme.fromSpecResidueField _ w ≫ u ≫ UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) = Scheme.fromSpecResidueField _ w ≫ v := by
    apply pullback.hom_ext
    · simp only [Category.assoc, gal_fst, c]
    · simp only [Category.assoc, gal_snd]
      rw [← hβ, ← e', Spec.map_comp, hα]
      simp only [Category.assoc]
  obtain ⟨p⟩ : Nonempty (Spec (Scheme.residueField _ w)) := ⟨IsLocalRing.closedPoint _⟩
  have := congrArg (fun f => f p) key
  simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
  exact ⟨σ, this⟩

theorem components [IsIntegral T] (ι : T ⟶ UnitarySimilitudeShimura.bc z (algebraMap k K)) [IsClosedImmersion ι] (dense : DenseRange (ι ≫ pullback.fst _ _)) :
    Set.range ι ∈ irreducibleComponents _ ∧ ∀ C ∈ irreducibleComponents (UnitarySimilitudeShimura.bc z (algebraMap k K)), ∃ σ : Gal(K/k),
      UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) ⁻¹' C = Set.range ι := by
  have : Flat (spectrumMap₂ (algebraMap k K)) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have range : closure {ι (genericPoint T)} = Set.range ι := by
    rw [((genericPoint_spec T).image ι.continuous).def, Set.image_univ, ι.isClosedEmbedding.isClosed_range.closure_eq]
  have gen (x : Z) : pullback.fst z _ (ι (genericPoint T)) ⤳ x :=
    ((genericPoint_spec T).image (ι ≫ pullback.fst z _).continuous).specializes (by rw [Set.image_univ]; exact dense x)
  have all : ∀ C ∈ irreducibleComponents (UnitarySimilitudeShimura.bc z (algebraMap k K)), ∃ σ : Gal(K/k),
      UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K) ⁻¹' C = Set.range ι := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    obtain ⟨η, sp, hη⟩ := Flat.generalizingMap (pullback.fst z (spectrumMap₂ (algebraMap k K))) (gen (pullback.fst z _ ξ))
    have sub : C ⊆ closure {η} := by
      rw [← hξ.def]
      exact specializes_iff_closure_subset.1 sp
    obtain ⟨σ, hσ⟩ := exists_conj z _ _ hη.symm
    have := isIso_gal z σ
    refine ⟨σ, ?_⟩
    rw [sub.antisymm (hC.2 isIrreducible_singleton.closure sub), ← range, ← hσ]
    let g := (UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K)).homeomorph
    change g ⁻¹' closure {g _} = _
    rw [g.preimage_closure, ← Set.image_singleton, g.preimage_image]
  refine ⟨?_, all⟩
  have hC := irreducibleComponent_mem_irreducibleComponents (ι (genericPoint T))
  obtain ⟨σ, hσ⟩ := all _ hC
  have := isIso_gal z σ
  let g := (UnitarySimilitudeShimura.galMap z (algebraMap k K) (σ : K →+* K)).homeomorph
  change g ⁻¹' _ = _ at hσ
  refine ⟨range ▸ isIrreducible_singleton.closure, fun S hS sub => ?_⟩
  rw [← hσ] at sub ⊢
  refine Set.image_subset_iff.1 (hC.2 (hS.image g g.continuous.continuousOn) fun x hx => ⟨g.symm x, sub ?_, g.apply_symm_apply x⟩)
  rwa [Set.mem_preimage, g.apply_symm_apply]

end Orbit

open Orbit in
theorem st_orbit (maps : St_maps) (sheets : SheetsOfFiniteMap) (_dim : St_dimension) : St_orbit := by
  intro k X f d hf T a b ab prime
  have := prime.1
  have : Normal k CharactersWithLocalConditions.Qb := inferInstance
  obtain ⟨G, G₁, G₂⟩ : ∃ G : T ⟶ pullback f f, G ≫ pullback.fst f f = a ≫ pullback.fst _ _ ∧ G ≫ pullback.snd f f = b ≫ pullback.fst _ _ :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% ab]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨Z, c, ι, int, proj, closed, fst, snd, dense⟩ := exists_image maps (algebraMap k CharactersWithLocalConditions.Qb) prime.2.1 (Model.product maps hf.2 hf.2) G
    (by rw [reassoc_of% G₂, pullback.condition, Category.assoc])
  obtain ⟨mem, all⟩ := components _ ι dense
  obtain ⟨d', hd⟩ := exists_dim proj
  have pure := isPure_of_dimension k d' Z _ proj hd
  have h := dim_eq (((sheets _ d' _).2 _ (((sheets k d' Z).2 _ pure).2.2.2 _ (algebraMap k CharactersWithLocalConditions.Qb))).2.1 ⟨_, mem⟩)
  have r : Set.range (component ⟨_, mem⟩) = Set.range ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [← dim_range (component ⟨_, mem⟩).isEmbedding, r, dim_range ι.isEmbedding, dim_eq prime] at h
  obtain rfl : d = d' := by exact_mod_cast h
  refine ⟨⟨Z, _, c ≫ pullback.fst f f, c ≫ pullback.snd f f, by rw [Category.assoc, pullback.condition], Category.assoc _ _ _, pure⟩,
    ι, closed, ?_, ?_, mem, all⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_fst, ← G₁, ← fst]
      simp only [Category.assoc]
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_snd, Category.comp_id, snd, ab]
  · apply pullback.hom_ext
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_fst, ← G₂, ← fst]
      simp only [Category.assoc]
    · rw [Category.assoc, UnitarySimilitudeShimura.bcMap, pullback.lift_snd, Category.comp_id, snd]

end MainClauses.ArithmeticGeometry.Chow

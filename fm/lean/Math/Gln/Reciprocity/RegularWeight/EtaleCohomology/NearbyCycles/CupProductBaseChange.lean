import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.PairingPullback
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.FiniteLevelVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.RelativeModifications
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProperBaseChangeLeg
variable {Λ : Type} [Field Λ]
theorem leg {G X S B : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] {g : G ⟶ X} {i : S ⟶ X} {π : B ⟶ X} {g' : G ⟶ B}
    (hP : UniversalPushforwardBaseChange Λ π) (hg : g' ≫ π = g) {K' : D Λ B} {φ : DerivedArrowOver g' 0 (done Λ G) K'} (hφ : φ.IsPush)
    {Bs : SmallScheme₂} {q : Bs ⟶ B} {p : Bs ⟶ S} (sq : IsPullback q p π i) (y : NearbyCyclesData g i (done Λ G)) :
    ∃ (κ : DerivedArrowOver π 0 K' y.B₁) (ψ : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') y.B₀), φ.comp κ g 0 hg = y.φ ∧ ψ.IsPush ∧
      ψ.comp y.χ (q ≫ π) 0 sq.w.symm = (DerivedArrowOver.cartesianArrow q K').comp κ (q ≫ π) 0 := by
  obtain ⟨κ, hκ⟩ := (hφ.bij π g hg 0 0 (add_zero 0) y.B₁).2 y.φ
  simp only at hκ
  have hκp : κ.IsPush := by
    have h1 : (φ.comp κ g 0 hg).IsPush := by rw [hκ]; exact y.hφ
    exact DerivedArrowOver.IsPush.of_comp hg (by norm_num) h1 hφ
  obtain ⟨ψ, hψ⟩ := exists_isBC sq κ (DerivedArrowOver.cartesianArrow q K') y.χ (DerivedArrowOver.cart_isCartesianOfDegree q K') y.hχ
  have hK' : Bdd K' := hφ.bdd (OpenDirectImageConstructible.bdd_done G)
  have hbc : BCAlong Λ π i := hP π (𝟙 B) (𝟙 X) (IsPullback.id_horiz π) i
  exact ⟨κ, ψ, hκ, hbc ψ κ (DerivedArrowOver.cartesianArrow q K') y.χ hψ hK' hκp, hψ.w⟩
end ProperBaseChangeLeg
theorem czFib (l : ℕ) : AffineSpecialFibreProperties l := by
  intro O K _ _ _ _ _ hl _ X _ f _ Φ
  obtain ⟨h1, h2⟩ := SpecialFibreNoetherian.spN f Φ
  refine ⟨h1, h2, MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) Φ.sqS inferInstance, ?_⟩
  have hu : IsUnit ((l : ResidueField O)) := by simpa using hl.map (residue O)
  exact hu.ne_zero
theorem nearbyCupProductBaseChange_holds (Λ : Type) [Field Λ] : NearbyCupProductBaseChange Λ := by
  intro T G X S B _ _ _ g i π g' hP hg x K' φ hφ
  have sq := IsPullback.of_hasPullback π i
  obtain ⟨κo, ψo, ho, hpo, wo⟩ := ProperBaseChangeLeg.leg hP hg hφ sq x.o
  obtain ⟨κe, ψe, he, hpe, we⟩ := ProperBaseChangeLeg.leg hP hg hφ sq x.e
  obtain ⟨κb, ψb, hb, hpb, wb⟩ := ProperBaseChangeLeg.leg hP hg hφ sq x.b
  obtain ⟨πB, hπB⟩ := (hφ.bij (𝟙 B) g' (Category.comp_id g') 0 0 (add_zero 0) (T.ten K' K')).2
    ((T.un (done Λ G)).comp (T.tn φ φ) g' 0)
  simp only at hπB
  obtain ⟨π', hπ'⟩ := ((T.tensor_isCartesian (DerivedArrowOver.cartesianArrow (pullback.fst π i) K') (DerivedArrowOver.cartesianArrow (pullback.fst π i) K')
    (DerivedArrowOver.cart_isCartesianOfDegree _ K') (DerivedArrowOver.cart_isCartesianOfDegree _ K')).bij (𝟙 _) (pullback.fst π i) (Category.id_comp _) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ (pullback.fst π i)).obj K')).2 ((DerivedArrowOver.cartesianArrow (pullback.fst π i) K').comp πB (pullback.fst π i) 0)
  simp only at hπ'
  have ov₁ : (T.un (done Λ G)).comp (T.tn x.e.φ x.b.φ) g 0 = x.o.φ.comp x.π₁ g 0 := x.ov₁
  have ov₀ : x.π₀.comp (T.tn x.e.χ x.b.χ) i 0 = x.o.χ.comp x.π₁ i 0 := x.ov₀
  have key : πB.comp (T.tn κe κb) π 0 = κo.comp x.π₁ π 0 := by
    apply (hφ.bij π g hg 0 0 (add_zero 0) _).1
    show φ.comp (πB.comp (T.tn κe κb) π 0) g 0 hg = φ.comp (κo.comp x.π₁ π 0) g 0 hg
    rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ πB (T.tn κe κb) g' π g (Category.comp_id g') (Category.id_comp π) hg, hπB,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (T.un (done Λ G)) (T.tn φ φ) (T.tn κe κb) g' g g (Category.id_comp g') hg hg,
      ← T.tensorArrow_comp hg (add_zero 0), he, hb, ov₁,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ κo x.π₁ g π g hg (Category.comp_id π) (Category.comp_id g), ho]
  refine ⟨pullback π i, pullback.fst π i, pullback.snd π i, sq, π', ψo, ψe, ψb, hpo, hpe, hpb, ?_, ?_⟩
  · apply ((T.tensor_isCartesian x.e.χ x.b.χ x.e.hχ x.b.hχ).bij (pullback.snd π i) (pullback.fst π i ≫ π) sq.w.symm 0 0
      (add_zero 0) _).1
    show (π'.comp (T.tn ψe ψb) _ 0).comp (T.tn x.e.χ x.b.χ) _ 0 sq.w.symm =
      (ψo.comp x.π₀ _ 0).comp (T.tn x.e.χ x.b.χ) _ 0 sq.w.symm
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ π' (T.tn ψe ψb) (T.tn x.e.χ x.b.χ) _ _ _ (Category.id_comp _) sq.w.symm sq.w.symm,
      ← T.tensorArrow_comp sq.w.symm (add_zero 0), we, wb, T.tensorArrow_comp rfl (add_zero 0),
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ π' _ _ (pullback.fst π i) _ _ (Category.id_comp _) rfl rfl, hπ',
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ πB _ _ π _ (Category.comp_id _) (Category.id_comp π) rfl, key,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ψo x.π₀ _ _ i _ (Category.comp_id _) (Category.id_comp i) sq.w.symm, ov₀,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ ψo x.o.χ x.π₁ _ i _ sq.w.symm (Category.comp_id i) (Category.comp_id _), wo,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ _ κo x.π₁ _ π _ rfl (Category.comp_id π) (Category.comp_id _)]
  · intro κB hκB
    have e : κB = κb := (hφ.bij π g hg 0 0 (add_zero 0) _).1 (hκB.trans hb.symm)
    subst e
    exact wb
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem czSuppInj (Λ : Type) [Field Λ] : SupportedTargetArrowInjective Λ := by
  intro X T hT M L L' d hM hd n
  obtain ⟨F, R, hR⟩ := Tri.exists_fiber d
  have hF : VanOn F T := fun x hx => (res_tri_b R x.x).1 (hR ▸ hd x hx)
  have h0 : ∀ z : DerivedArrowOver (𝟙 X) n M L, z.comp d (𝟙 X) n = 0 → z = 0 := by
    intro z hz
    rw [← hR] at hz
    obtain ⟨y, hy⟩ := R.triangle_coexact_third (𝟙 X) (n - 1) n (by omega) M z (by simpa using hz)
    have : y = 0 := DerivedArrowOver.eq_zero_of_van y hT hM hF (fun x hx => hx)
    rw [← hy, this, DerivedArrowOver.zero_comp]
  intro z₁ z₂ h
  simp only at h
  have e : (z₁ - z₂).comp d (𝟙 X) n = 0 := by
    have h1 : z₁.comp d (𝟙 X) n = (z₁ - z₂).comp d (𝟙 X) n + z₂.comp d (𝟙 X) n := by
      rw [← DerivedArrowOver.add_comp, sub_add_cancel]
    rw [h] at h1
    exact (add_eq_right.1 h1.symm)
  exact sub_eq_zero.1 (h0 _ e)
theorem czPushVan (Λ : Type) [Field Λ] : PushforwardVanishesOn Λ := by
  intro Y' Y _ p hp T A Q ψ hψ hA hv
  exact MixedExtensionPushforward.push_van hp hψ hA hv
theorem czPushCart (Λ : Type) [Field Λ] : PushforwardCartesianAt Λ := by
  intro Y' Y _ p hp T A₁ A₂ Q₁ Q₂ ψ₁ ψ₂ c d hψ₁ hψ₂ hA₁ hA₂ w hc x hx
  obtain ⟨F, R, hR⟩ := Tri.exists_fiber c
  have hF : VanOn F (p ⁻¹' T) := fun y hy => (res_tri_b R y.x).1 (hR ▸ hc y hy)
  have hFb : Bdd F := R.bdd₁ hA₂ hA₁
  obtain ⟨L₁, L₂, L₃, R', φ₁, φ₂, φ₃, hAr, p₁, p₂, p₃⟩ := R.exists_push p hFb hA₂
  have v₁ : VanOn L₁ T := MixedExtensionPushforward.push_van hp p₁ hFb hF
  obtain ⟨e₂, he₂, we₂⟩ := push_unique p₂ hψ₂
  obtain ⟨e₃, he₃, we₃⟩ := push_unique p₃ hψ₁
  have hw : e₃.comp d (𝟙 Y) 0 = R'.b.comp e₂ (𝟙 Y) 0 := by
    refine (p₃.bij (𝟙 Y) p (Category.comp_id _) 0 0 (by simp) Q₂).1 ?_
    show φ₃.comp (e₃.comp d (𝟙 Y) 0) p 0 (Category.comp_id _) = φ₃.comp (R'.b.comp e₂ (𝟙 Y) 0) p 0 (Category.comp_id _)
    rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ₃ e₃ d p (𝟙 Y) p (Category.comp_id _) (Category.comp_id _) (Category.comp_id _), we₃, w,
      ← hR, ← we₂, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ R.b φ₂ e₂ p p p (Category.id_comp _) (Category.comp_id _) (Category.comp_id _),
      hAr.b, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ₃ R'.b e₂ p (𝟙 Y) p (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
  have h1 : ((DerivedArrowOver.cartesianArrow x.x L₃).comp R'.b x.x 0).IsCartesianOfDegree := (res_tri_b R' x.x).2 (v₁ x hx)
  have h2 : ((DerivedArrowOver.cartesianArrow x.x L₃).comp (e₃.comp d (𝟙 Y) 0) x.x 0).IsCartesianOfDegree := by
    rw [hw, ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow x.x L₃) R'.b e₂ x.x (𝟙 Y) x.x (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _)]
    exact DerivedArrowOver.IsCartesianOfDegree.comp h1 he₂ (Category.comp_id _) (by norm_num)
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x Q₁).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.x L₃).comp e₃ x.x 0)
  simp only at hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _
    (hβ ▸ DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree x.x L₃) he₃ (Category.comp_id _) (by norm_num)) (DerivedArrowOver.cart_isCartesianOfDegree x.x Q₁)
  refine res_of_comp_left hβc ?_
  rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ β (DerivedArrowOver.cartesianArrow x.x Q₁) d x.x x.x x.x (Category.id_comp _) (Category.comp_id _) (Category.comp_id _), hβ,
    NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow x.x L₃) e₃ d x.x (𝟙 Y) x.x (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)]
  exact h2
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem czGeo (l : ℕ) : ZerosInSpecialFibre l := by
  intro O K _ _ _ _ _ _ _ X f Φ σ t₀ ht₀ hσ x hx
  obtain ⟨c, hc⟩ := hσ
  have h1 : x ∉ X.basicOpen (globalConstant f t₀) := by
    rw [hc, Scheme.basicOpen_mul]
    exact fun h => hx h.1
  have h2 : f.base x ∉ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀) := by
    intro h
    apply h1
    have e := Scheme.preimage_basicOpen f ((Scheme.ΓSpecIso (.of O)).inv t₀)
    have : x ∈ f ⁻¹ᵁ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀) := h
    rw [e] at this
    exact this
  rw [basicOpen_eq_of_affine] at h2
  have h3 : t₀ ∈ (f.base x).asIdeal := by
    by_contra h
    exact h2 h
  have hm : (f.base x).asIdeal = maximalIdeal O := by
    rcases Trait.two (K := K) _ (f.base x).2 with h | h
    · exact absurd (by rw [h] at h3; exact (Submodule.mem_bot O).1 h3) ht₀
    · exact h
  let pt : Sp (ResidueField O) := ⟨⊥, Ideal.isPrime_bot⟩
  have e : f.base x = (specMapOfRingHom₂ (residue O)).base pt := by
    apply PrimeSpectrum.ext
    refine hm.trans ?_
    show _ = Ideal.comap (residue O) ⊥
    rw [← RingHom.ker_eq_comap_bot, ker_residue]
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback Φ.sqS x pt e
  exact ⟨w, hw⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace OpenSubmodel
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem sepOf {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

theorem gOpen (B : IntegralModel₂ O K) : IsOpenImmersion B.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) B.sq.flip inferInstance

theorem gQc (B : IntegralModel₂ O K) : QuasiCompact B.g :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) B.sq.flip inferInstance

def openSubmodel₂ (B : IntegralModel₂ O K) (hN : TopologicalSpace.NoetherianSpace B.M) (V : B.M.Opens) : IntegralModel₂ O K where
  M := V
  f := V.ι ≫ B.f
  qs := ⟨isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (V : Set B.M)), sepOf V.ι⟩
  lft := inferInstance
  G := B.g ⁻¹ᵁ V
  g := B.g ∣_ V
  fG := (B.g ⁻¹ᵁ V).ι ≫ B.fG
  sq := (isPullback_morphismRestrict B.g V).paste_vert B.sq
  dense := by
    have ho := gOpen B
    have hd : Dense ((V.ι : (V : SmallScheme₂) ⟶ B.M) ⁻¹' Set.range B.g) :=
      B.dense.preimage V.ι.isOpenEmbedding.isOpenMap
    refine hd.mono ?_
    rintro x ⟨y, hy⟩
    have hy' : y ∈ B.g ⁻¹ᵁ V := by
      have hx : V.ι x ∈ (V : Set B.M) := by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
      show B.g y ∈ (V : Set B.M)
      rw [hy]; exact hx
    obtain ⟨z, hz⟩ : y ∈ Set.range (B.g ⁻¹ᵁ V).ι := by rw [Scheme.Opens.range_ι]; exact hy'
    refine ⟨z, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, hz, hy]

end OpenSubmodel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ClosedSubmodel
open IntegralModel₂ OpenSubmodel
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (B : IntegralModel₂ O K)

instance qcG : QuasiCompact B.g := gQc B

abbrev GenericFibreImage : Scheme := B.g.image
abbrev zi : GenericFibreImage B ⟶ B.M := B.g.imageι
abbrev tz : B.G ⟶ GenericFibreImage B := B.g.toImage
abbrev fZ : GenericFibreImage B ⟶ Sp O := zi B ≫ B.f

theorem tz_comp_zi : tz B ≫ zi B = B.g := Scheme.Hom.toImage_imageι _

instance : IsQuasiCompactSeparated (GenericFibreImage B) :=
  ⟨QuasiCompact.compactSpace_of_compactSpace (zi B), sepOf (zi B)⟩

theorem dense_z : Dense (Set.range (pullback.fst (fZ B) (specMapOfRingHom₂ (algebraMap O K)))) := by
  have := (inferInstance : Trait O K).op
  have hd : DenseRange (tz B) := (tz B).denseRange
  rw [IsOpenImmersion.range_pullbackFst]
  refine Dense.mono ?_ hd
  rintro _ ⟨u, rfl⟩
  show fZ B (tz B u) ∈ ((specMapOfRingHom₂ (algebraMap O K)).opensRange : Set _)
  rw [Scheme.Hom.coe_opensRange]
  have e : (tz B ≫ zi B ≫ B.f) u = (B.fG ≫ specMapOfRingHom₂ (algebraMap O K)) u := by
    rw [reassoc_of% (tz_comp_zi B), B.sq.w]
  exact ⟨B.fG u, e.symm⟩

abbrev ImageGenericFibre : Scheme := pullback (fZ B) (specMapOfRingHom₂ (algebraMap O K))


abbrev GenericFibreClosureModel : IntegralModel₂ O K where
  M := GenericFibreImage B
  f := fZ B
  G := ImageGenericFibre B
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := dense_z B

abbrev gz : ImageGenericFibre B ⟶ GenericFibreImage B := pullback.fst (fZ B) (specMapOfRingHom₂ (algebraMap O K))
abbrev genericFibreStructureMap : ImageGenericFibre B ⟶ Sp K := pullback.snd (fZ B) (specMapOfRingHom₂ (algebraMap O K))

def ee : ImageGenericFibre B ⟶ B.G := B.sq.lift (gz B ≫ zi B) (genericFibreStructureMap B) (by
  simp only [Category.assoc]; exact pullback.condition)

theorem comparisonMap_comp_generic : ee B ≫ B.g = gz B ≫ zi B := IsPullback.lift_fst _ _ _ _
theorem comp_eq_genericFibreStructureMap : ee B ≫ B.fG = genericFibreStructureMap B := IsPullback.lift_snd _ _ _ _

def uu : B.G ⟶ ImageGenericFibre B := pullback.lift (tz B) B.fG (by
  show tz B ≫ zi B ≫ B.f = _
  rw [reassoc_of% (tz_comp_zi B)]; exact B.sq.w)

instance isIso_comparisonMap : IsIso (ee B) := by
  refine ⟨⟨uu B, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, uu, pullback.lift_fst, Category.id_comp, ← cancel_mono (zi B), Category.assoc,
        tz_comp_zi, comparisonMap_comp_generic]
    · rw [Category.assoc, uu, pullback.lift_snd, comp_eq_genericFibreStructureMap, Category.id_comp]
  · apply B.sq.hom_ext
    · rw [Category.assoc, comparisonMap_comp_generic, uu, pullback.lift_fst_assoc, tz_comp_zi, Category.id_comp]
    · rw [Category.assoc, comp_eq_genericFibreStructureMap, uu, pullback.lift_snd, Category.id_comp]

def muZ {A : IntegralModel₂ O K} (μ : ModelModification Λ A) : ModelModification Λ A where
  B := GenericFibreClosureModel μ.B
  a := zi μ.B ≫ μ.a
  ov := by
    show (zi μ.B ≫ μ.a) ≫ A.f = zi μ.B ≫ μ.B.f
    rw [Category.assoc, μ.ov]
  pbc := UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) μ.pbc
  d := ee μ.B ≫ μ.d
  w := by
    show (ee μ.B ≫ μ.d) ≫ A.g = gz μ.B ≫ zi μ.B ≫ μ.a
    rw [Category.assoc, μ.w, reassoc_of% (comparisonMap_comp_generic μ.B)]

def ovZ {A : IntegralModel₂ O K} (μ : ModelModification Λ A) : (muZ μ).Over μ where
  r := zi μ.B
  w := rfl
  pbc := universalPushforwardBaseChange_integral (zi μ.B)
  d := ee μ.B
  wd := comparisonMap_comp_generic μ.B

end ClosedSubmodel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace FlatClosedSubmodel
open IntegralModel₂ OpenSubmodel ClosedSubmodel
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem appLE_eqv {X Y : Scheme} {h₁ h₂ : X ⟶ Y} (e : h₁ = h₂) (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ h₁ ⁻¹ᵁ U)
    (e₂ : V ≤ h₂ ⁻¹ᵁ U) (x : Γ(Y, U)) : h₁.appLE U V e₁ x = h₂.appLE U V e₂ x := by
  subst e; rfl

theorem isUnit_generic_of_ne_zero (a : O) (ha : a ≠ 0) :
    IsUnit ((specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv a)) := by
  have := (inferInstance : Trait O K).dom
  have := (inferInstance : Trait O K).fr
  have e : (specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv a) =
      (Scheme.ΓSpecIso (.of K)).inv (algebraMap O K a) := by
    have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O K))
    have h2 := congrArg (fun φ => φ.hom a) h
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h2
    exact h2.symm
  rw [e]
  have hne : algebraMap O K a ≠ 0 := fun h => ha ((IsFractionRing.injective O K) (by rw [h, map_zero]))
  exact (isUnit_iff_ne_zero.mpr hne).map _

theorem key (B : IntegralModel₂ O K) (V : (GenericFibreImage B).Opens) (x : Γ(Sp O, ⊤)) :
    (tz B).app V ((fZ B).appLE ⊤ V le_top x) =
      (B.fG ≫ specMapOfRingHom₂ (algebraMap O K)).appLE ⊤ (tz B ⁻¹ᵁ V) le_top x := by
  rw [Scheme.Hom.app_eq_appLE]
  have h := congrArg (fun φ => φ.hom x) (Scheme.Hom.appLE_comp_appLE (tz B) (fZ B) ⊤ V (tz B ⁻¹ᵁ V) le_top le_rfl)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [h]
  exact appLE_eqv (by rw [reassoc_of% (tz_comp_zi B), B.sq.w]) _ _ _ _ x

theorem tf (B : IntegralModel₂ O K) (U : B.M.affineOpens) (a : O) (ha : a ≠ 0) (s : Γ(GenericFibreImage B, zi B ⁻¹ᵁ U.1))
    (hs : (fZ B).appLE ⊤ (zi B ⁻¹ᵁ U.1) le_top ((Scheme.ΓSpecIso (.of O)).inv a) * s = 0) : s = 0 := by
  have hinj := (B.g).toImage_app_injective U
  apply hinj
  rw [map_zero]
  have h1 := congrArg ((tz B).app (zi B ⁻¹ᵁ U.1)) hs
  rw [map_mul, map_zero, key] at h1
  have h := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of O)).inv a))
    (Scheme.Hom.comp_appLE B.fG (specMapOfRingHom₂ (algebraMap O K)) ⊤ (tz B ⁻¹ᵁ zi B ⁻¹ᵁ U.1) le_top)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [h] at h1
  exact ((isUnit_generic_of_ne_zero (K := K) a ha).map _).mul_right_eq_zero.mp h1

theorem flat_closureStructureMap (ν : TraitValuation O) (B : IntegralModel₂ O K) : Flat (fZ B) := by
  have := (inferInstance : Trait O K).dom
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat)
    (fun U : B.M.affineOpens => (⟨zi B ⁻¹ᵁ U.1, U.2.preimage (zi B)⟩ : (GenericFibreImage B).affineOpens)) ?_ ?_
  · have h := congrArg (zi B ⁻¹ᵁ ·) (iSup_affineOpens_eq_top B.M)
    simpa [Scheme.Hom.preimage_iSup] using h
  · intro U
    set φ := ((fZ B).appLE ⊤ (zi B ⁻¹ᵁ U.1) le_top).hom
    have hφ : φ = (φ.comp (Scheme.ΓSpecIso (.of O)).inv.hom).comp (Scheme.ΓSpecIso (.of O)).hom.hom := by
      ext x; simp
    show φ.Flat
    rw [hφ]
    refine RingHom.Flat.comp (RingHom.Flat.of_bijective ?_) ?_
    · exact (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.bijective
    · letI := (φ.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
      exact FlatTorsionFree.flat_of_torsionFree ν _ (fun a m ha hm => tf B U a ha m hm)

end FlatClosedSubmodel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory Opposite
noncomputable section
namespace NearbyCycles
namespace SectionGluing
variable {O : Type} [CommRing O] [IsDomain O]

abbrev rT {T : Scheme} (W : T.Opens) (s : Γ(T, ⊤)) : Γ(T, W) := T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s

theorem map_restrictGlobal {T : Scheme} {W₁ W₂ : T.Opens} (i : W₂ ⟶ W₁) (s : Γ(T, ⊤)) :
    T.presheaf.map i.op (rT W₁ s) = rT W₂ s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem appLE_eq_restrictGlobal {T : Scheme} (q : T ⟶ Sp O) (W : T.Opens) (x : Γ(Sp O, ⊤)) :
    q.appLE ⊤ W le_top x = rT W (q.appTop x) := rfl

theorem torsionFree_affineOpen {T : Scheme} (q : T ⟶ Sp O) [Flat q] (W : T.Opens) (hW : IsAffineOpen W) (a : O) (ha : a ≠ 0)
    (s : Γ(T, W)) (hs : q.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a) * s = 0) : s = 0 := by
  have hf : (q.appLE ⊤ W le_top).hom.Flat :=
    HasRingHomProperty.appLE @Flat q inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  have hf2 : ((q.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).Flat :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv.bijective) hf
  letI := ((q.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra
  haveI : Module.Flat O Γ(T, W) := hf2
  exact FlatTorsionFree.torsionFree_of_flat _ a s ha hs

theorem torsionFree_open {T : Scheme} (q : T ⟶ Sp O) [Flat q] (W : T.Opens) (a : O) (ha : a ≠ 0)
    (s : Γ(T, W)) (hs : rT W (globalConstant q a) * s = 0) : s = 0 := by
  apply TopCat.Presheaf.section_ext T.sheaf W s 0
  intro x hx
  obtain ⟨W', hW', hxW', hle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens) hx
  have h0 : T.presheaf.map (homOfLE hle).op s = 0 := by
    refine torsionFree_affineOpen q W' hW' a ha _ ?_
    rw [appLE_eq_restrictGlobal, ← map_restrictGlobal (homOfLE hle), ← map_mul]
    have : rT W (q.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) = rT W (globalConstant q a) := rfl
    rw [this, hs, map_zero]
  have e1 := TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE hle) x hxW' s
  have e2 := TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE hle) x hxW' 0
  rw [h0, map_zero] at e1
  rw [map_zero]
  exact e1.symm

theorem cancel {T : Scheme} (q : T ⟶ Sp O) [Flat q] (σ : Γ(T, ⊤)) (t₀ : O) (ht₀ : t₀ ≠ 0) (hσ : σ ∣ globalConstant q t₀)
    (W : T.Opens) (a b : Γ(T, W)) (h : rT W σ * a = rT W σ * b) : a = b := by
  obtain ⟨c, hc⟩ := hσ
  rw [← sub_eq_zero]
  apply torsionFree_open q W t₀ ht₀
  have hm : rT W (σ * c) = rT W σ * rT W c := map_mul _ _ _
  rw [hc, hm, mul_comm (rT W σ), mul_assoc, mul_sub, h, sub_self, mul_zero]

theorem glue {T : Scheme} (q : T ⟶ Sp O) [Flat q] (σ : Γ(T, ⊤)) (t t₀ : O) (ht₀ : t₀ ≠ 0) (hσ : σ ∣ globalConstant q t₀)
    (hloc : ∀ x : T, ∃ W : T.Opens, x ∈ W ∧ ∃ w : Γ(T, W), rT W σ * w = rT W (globalConstant q t)) :
    ∃ τ : Γ(T, ⊤), τ * σ = globalConstant q t := by
  choose W hxW w hw using hloc
  have hcov : (⊤ : T.Opens) ≤ iSup W := fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxW x⟩
  have hcomp : TopCat.Presheaf.IsCompatible T.sheaf.1 W w := by
    intro i j
    apply cancel q σ t₀ ht₀ hσ (W i ⊓ W j)
    show rT (W i ⊓ W j) σ * T.presheaf.map (TopologicalSpace.Opens.infLELeft (W i) (W j)).op (w i) =
      rT (W i ⊓ W j) σ * T.presheaf.map (TopologicalSpace.Opens.infLERight (W i) (W j)).op (w j)
    have e1 : rT (W i ⊓ W j) σ * T.presheaf.map (TopologicalSpace.Opens.infLELeft (W i) (W j)).op (w i) =
        rT (W i ⊓ W j) (globalConstant q t) := by
      rw [← map_restrictGlobal (TopologicalSpace.Opens.infLELeft (W i) (W j)) σ, ← map_mul, hw i, map_restrictGlobal]
    have e2 : rT (W i ⊓ W j) σ * T.presheaf.map (TopologicalSpace.Opens.infLERight (W i) (W j)).op (w j) =
        rT (W i ⊓ W j) (globalConstant q t) := by
      rw [← map_restrictGlobal (TopologicalSpace.Opens.infLERight (W i) (W j)) σ, ← map_mul, hw j, map_restrictGlobal]
    exact e1.trans e2.symm
  obtain ⟨τ, hτ, -⟩ := TopCat.Sheaf.existsUnique_gluing' T.sheaf W ⊤ (fun i => homOfLE le_top) hcov w hcomp
  let τ' : Γ(T, ⊤) := τ
  refine ⟨τ', ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' T.sheaf W ⊤ (fun i => homOfLE le_top) hcov
  intro i
  show rT (W i) (τ' * σ) = rT (W i) (globalConstant q t)
  have hm : rT (W i) (τ' * σ) = rT (W i) τ' * rT (W i) σ := map_mul _ _ _
  rw [hm, mul_comm, ← hw i]
  congr 1
  exact hτ i

end SectionGluing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory Opposite IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SectionUnitAtPoint
open IntegralModel₂ FlatClosedSubmodel SectionGluing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem appTop_eqv {X Y : Scheme} {h₁ h₂ : X ⟶ Y} (e : h₁ = h₂) (x : Γ(Y, ⊤)) : h₁.appTop x = h₂.appTop x := by
  subst e; rfl

theorem appLE_top_restrictGlobal {X Y : Scheme} (f : X ⟶ Y) (W : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(Y, ⊤)) :
    f.appLE W ⊤ h (rT W s) = f.appTop s := by
  rw [rT, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  exact congrArg (fun φ => φ.hom s) (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤))

theorem v_one (ν : TraitValuation O) (h1 : (1 : O) ≠ 0) : ν.v 1 = 0 := by
  have := ν.mul 1 1 h1 h1
  rw [mul_one] at this
  linarith

theorem unitAt (ν : TraitValuation O) (A : IntegralModel₂ O K) (U : A.M.Opens) (σU : Γ(U, ⊤)) (t t₀ : O) (ht : t ≠ 0) (ht₀ : t₀ ≠ 0)
    (hσ : σU ∣ globalConstant (U.ι ≫ A.f) t₀)
    (hLC : ∀ S : Set A.M, IsLocallyClosed S → S ⊆ A.sp → S.Nonempty → ∃ y : A.Pt, y.red.pt ∈ S)
    (hPt : ∀ (U' : A.M.Opens) (y : A.Pt), y.red.pt ∈ U' → ⊤ ≤ y.1 ⁻¹ᵁ U')
    (hv : ∀ (y : A.Pt) (yU : Sp O ⟶ U), yU ≫ U.ι = y.1 →
      ν.v ((Scheme.ΓSpecIso (.of O)).hom (yU.appTop σU)) ≤ ν.v t)
    (W : (U : Scheme).Opens) (u : Γ(U, W)) (hu : rT W σU = rT W (globalConstant (U.ι ≫ A.f) t) * u)
    (x : U) (hxW : x ∈ W) : x ∈ (U : Scheme).basicOpen u := by
  have := (inferInstance : Trait O K).dom
  by_contra hx
  set q := U.ι ≫ A.f with hq
  set S : Set A.M := U.ι '' ((W : Set U) \ (U : Scheme).basicOpen u) with hS
  have slc_holds : IsLocallyClosed S := by
    refine IsLocallyClosed.image ?_ U.ι.isOpenEmbedding.isInducing U.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
    exact W.2.isLocallyClosed.inter ((U : Scheme).basicOpen u).2.isClosed_compl.isLocallyClosed
  have hSsp : S ⊆ A.sp := by
    rintro _ ⟨z, ⟨hzW, hzu⟩, rfl⟩ ⟨w, hw⟩
    apply hzu
    have hgen : q z ∈ Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
      refine ⟨A.fG w, ?_⟩
      have e : (A.fG ≫ specMapOfRingHom₂ (algebraMap O K)) w = (A.g ≫ A.f) w := by rw [A.sq.w]
      have e2 : (A.g ≫ A.f) w = q z := by
        rw [Scheme.Hom.comp_apply, hw]; rfl
      exact e.trans e2
    have hz0 : z ∈ (U : Scheme).basicOpen (globalConstant q t₀) := by
      obtain ⟨p, hp⟩ := hgen
      rw [globalConstant, ← Scheme.preimage_basicOpen_top]
      show q z ∈ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀)
      rw [← hp]
      show p ∈ specMapOfRingHom₂ (algebraMap O K) ⁻¹ᵁ (Sp O).basicOpen ((Scheme.ΓSpecIso (.of O)).inv t₀)
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ (isUnit_generic_of_ne_zero (K := K) t₀ ht₀)]
      trivial
    have hzσ : z ∈ (U : Scheme).basicOpen σU := by
      obtain ⟨c, hc⟩ := hσ
      rw [hc, Scheme.basicOpen_mul] at hz0
      exact hz0.1
    have h1 : z ∈ (U : Scheme).basicOpen (rT W σU) := by
      rw [Scheme.basicOpen_res]; exact ⟨hzW, hzσ⟩
    rw [hu, Scheme.basicOpen_mul] at h1
    exact h1.2
  obtain ⟨y, z, ⟨hzW, hzu⟩, hz⟩ := hLC S slc_holds hSsp ⟨U.ι x, x, ⟨hxW, hx⟩, rfl⟩
  have hyU : y.red.pt ∈ U := by
    rw [← hz]
    have : U.ι z ∈ Set.range U.ι := ⟨z, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have htop := hPt U y hyU
  have hr : Set.range y.1 ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; exact htop (Set.mem_univ p)
  set yU := IsOpenImmersion.lift U.ι y.1 hr
  have hyU' : yU ≫ U.ι = y.1 := IsOpenImmersion.lift_fac _ _ _
  have hWtop : ⊤ ≤ yU ⁻¹ᵁ W := by
    have hyW : y.red.pt ∈ U.ι ''ᵁ W := by rw [← hz]; exact ⟨z, hzW, rfl⟩
    have h2 := hPt _ y hyW
    intro p _
    obtain ⟨z', hz'W, hz'⟩ := h2 (Set.mem_univ p)
    have : U.ι z' = U.ι (yU p) := hz'.trans (by rw [← hyU']; rfl)
    show yU p ∈ W
    rw [← U.ι.isOpenEmbedding.injective this]; exact hz'W
  have hid : yU ≫ q = 𝟙 _ := by rw [hq, reassoc_of% hyU', y.2]
  have evT : ∀ a : O, yU.appTop (globalConstant q a) = (Scheme.ΓSpecIso (.of O)).inv a := by
    intro a
    rw [globalConstant, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, appTop_eqv hid]
    rfl
  have ev_σ : yU.appLE W ⊤ hWtop (rT W σU) = yU.appTop σU := appLE_top_restrictGlobal _ _ _ _
  have ev_t : yU.appLE W ⊤ hWtop (rT W (globalConstant q t)) = (Scheme.ΓSpecIso (.of O)).inv t := by
    rw [appLE_top_restrictGlobal, evT]
  set a := (Scheme.ΓSpecIso (.of O)).hom (yU.appTop σU) with ha
  set b := (Scheme.ΓSpecIso (.of O)).hom (yU.appLE W ⊤ hWtop u) with hb
  have hab : a = t * b := by
    have h3 := congrArg (fun s => (Scheme.ΓSpecIso (.of O)).hom (yU.appLE W ⊤ hWtop s)) hu
    simp only [map_mul, ev_σ, ev_t, Iso.inv_hom_id_apply] at h3
    exact h3
  have ha0 : a ≠ 0 := by
    obtain ⟨c, hc⟩ := hσ
    intro h0
    have h4 := congrArg (fun s => (Scheme.ΓSpecIso (.of O)).hom (yU.appTop s)) hc
    simp only [map_mul, evT, Iso.inv_hom_id_apply] at h4
    rw [← ha, h0, zero_mul] at h4
    exact ht₀ h4
  have hb0 : b ≠ 0 := by rintro h; rw [h, mul_zero] at hab; exact ha0 hab
  have hvb : ν.v b ≤ ν.v 1 := by
    have h1 := hv y yU hyU'
    rw [← ha, hab, ν.mul t b ht hb0] at h1
    rw [v_one ν one_ne_zero]; linarith
  have hbu : IsUnit b := isUnit_of_dvd_one ((ν.dvd b 1 hb0 one_ne_zero).2 hvb)
  have hunit : IsUnit (yU.appLE W ⊤ hWtop u) := by
    have e5 : yU.appLE W ⊤ hWtop u = (Scheme.ΓSpecIso (.of O)).inv b := by rw [hb, Iso.hom_inv_id_apply]
    rw [e5]; exact hbu.map _
  have hbo := Scheme.basicOpen_appLE yU ⊤ W hWtop u
  rw [Scheme.basicOpen_of_isUnit _ hunit] at hbo
  have hclosedPointMem : (specMapOfRingHom₂ (residue O)) (closedPoint (ResidueField O)) ∈ yU ⁻¹ᵁ (U : Scheme).basicOpen u := by
    have h6 : (specMapOfRingHom₂ (residue O)) (closedPoint (ResidueField O)) ∈ (⊤ : (Sp O).Opens) := trivial
    rw [hbo] at h6; exact h6.2
  apply hzu
  have e3 : U.ι (yU (specMapOfRingHom₂ (residue O) (closedPoint _))) = U.ι z := by
    rw [hz, ← Scheme.Hom.comp_apply, hyU']; rfl
  rw [← U.ι.isOpenEmbedding.injective e3]; exact hclosedPointMem

end SectionUnitAtPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory Opposite IsLocalRing
noncomputable section
namespace NearbyCycles
namespace QuotientOnOpen
open IntegralModel₂ FlatClosedSubmodel SectionGluing SectionUnitAtPoint
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem exists_mul_eq_constant (ν : TraitValuation O) (A : IntegralModel₂ O K) [Flat A.f] (U : A.M.Opens) (σU : Γ(U, ⊤)) (t t₀ : O) (ht : t ≠ 0)
    (ht₀ : t₀ ≠ 0) (hσ : σU ∣ globalConstant (U.ι ≫ A.f) t₀) (hdiv : LocallyDvdComparable (U.ι ≫ A.f) σU t)
    (hLC : ∀ S : Set A.M, IsLocallyClosed S → S ⊆ A.sp → S.Nonempty → ∃ y : A.Pt, y.red.pt ∈ S)
    (hPt : ∀ (U' : A.M.Opens) (y : A.Pt), y.red.pt ∈ U' → ⊤ ≤ y.1 ⁻¹ᵁ U')
    (hv : ∀ (y : A.Pt) (yU : Sp O ⟶ U), yU ≫ U.ι = y.1 →
      ν.v ((Scheme.ΓSpecIso (.of O)).hom (yU.appTop σU)) ≤ ν.v t) :
    ∃ τ : Γ(U, ⊤), τ * σU = globalConstant (U.ι ≫ A.f) t := by
  have := (inferInstance : Trait O K).dom
  refine glue (U.ι ≫ A.f) σU t t₀ ht₀ hσ fun x => ?_
  obtain ⟨W, hxW, hd⟩ := hdiv x
  rcases hd with ⟨u, hu⟩ | ⟨c, hc⟩
  · have hxu := unitAt ν A U σU t t₀ ht ht₀ hσ hLC hPt hv W u hu x hxW
    have hle : (U : Scheme).basicOpen u ≤ W := (U : Scheme).basicOpen_le u
    have hunit : IsUnit ((U : Scheme).presheaf.map (homOfLE hle).op u) := (U : Scheme).toRingedSpace.isUnit_res_basicOpen u
    refine ⟨(U : Scheme).basicOpen u, hxu, ↑hunit.unit⁻¹, ?_⟩
    have e1 : rT ((U : Scheme).basicOpen u) σU =
        rT ((U : Scheme).basicOpen u) (globalConstant (U.ι ≫ A.f) t) * (U : Scheme).presheaf.map (homOfLE hle).op u := by
      rw [← map_restrictGlobal (homOfLE hle) σU, ← map_restrictGlobal (homOfLE hle) (globalConstant (U.ι ≫ A.f) t), ← map_mul]
      exact congrArg _ hu
    rw [e1, mul_assoc, IsUnit.mul_val_inv, mul_one]
  · exact ⟨W, hxW, c, hc.symm⟩

end QuotientOnOpen
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SectionPullback
open IntegralModel₂ SectionGluing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem appTop_constantSection {T T' : Scheme} (g : T' ⟶ T) (p : T ⟶ Sp O) (a : O) : g.appTop (globalConstant p a) = globalConstant (g ≫ p) a := by
  rw [globalConstant, globalConstant, Scheme.Hom.comp_appTop]; rfl

theorem appLE_preimage_restrictGlobal {X Y : Scheme} (f : X ⟶ Y) (W : Y.Opens) (s : Γ(Y, ⊤)) :
    f.appLE W (f ⁻¹ᵁ W) le_rfl (rT W s) = rT (f ⁻¹ᵁ W) (f.appTop s) := by
  rw [rT, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]; rfl

theorem memU {X : Scheme} (U : X.Opens) (z : (U : Scheme)) : U.ι z ∈ U := by
  have : U.ι z ∈ Set.range U.ι := ⟨z, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

end SectionPullback
open SectionPullback SectionGluing

theorem flatZ_of_modelProperties (Λ : Type) [CommRing Λ] (l : ℕ) (hA : ModelProperties Λ l) : FlatModificationQuotientFunction Λ l := by
  intro O K _ _ _ _ _ hl hL ν A
  obtain ⟨hN, -, -, -, -, -, -, hPt, hLC⟩ := (hA O K hl hL).1 A
  refine ⟨fun μ => ⟨ClosedSubmodel.muZ μ, ClosedSubmodel.ovZ μ, FlatClosedSubmodel.flat_closureStructureMap ν μ.B⟩,
    fun U => ⟨OpenSubmodel.openSubmodel₂ A hN U, Iso.refl _, Category.id_comp _⟩, ?_⟩
  intro _ V σ t t₀ ht ht₀ hσ hdiv U h hv
  set g := A.M.homOfLE h with hg
  have hgι : g ≫ V.ι ≫ A.f = U.ι ≫ A.f := by rw [hg, Scheme.homOfLE_ι_assoc]
  have hσU : g.appTop σ ∣ globalConstant (U.ι ≫ A.f) t₀ := by
    obtain ⟨c, hc⟩ := hσ
    refine ⟨g.appTop c, ?_⟩
    rw [← map_mul, ← hc, appTop_constantSection, hgι]
  have hdivU : LocallyDvdComparable (U.ι ≫ A.f) (g.appTop σ) t := by
    intro x
    obtain ⟨W, hxW, hd⟩ := hdiv (g x)
    refine ⟨g ⁻¹ᵁ W, hxW, ?_⟩
    have e1 := appLE_preimage_restrictGlobal g W σ
    have e2 := appLE_preimage_restrictGlobal g W (globalConstant (V.ι ≫ A.f) t)
    rw [appTop_constantSection, hgι] at e2
    show rT (g ⁻¹ᵁ W) (globalConstant (U.ι ≫ A.f) t) ∣ rT (g ⁻¹ᵁ W) (g.appTop σ) ∨
      rT (g ⁻¹ᵁ W) (g.appTop σ) ∣ rT (g ⁻¹ᵁ W) (globalConstant (U.ι ≫ A.f) t)
    rw [← e1, ← e2]
    rcases hd with hd | hd
    · exact Or.inl (map_dvd (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom hd)
    · exact Or.inr (map_dvd (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom hd)
  have hvU : ∀ (y : A.Pt) (yU : Sp O ⟶ U), yU ≫ U.ι = y.1 →
      ν.v ((Scheme.ΓSpecIso (.of O)).hom (yU.appTop (g.appTop σ))) ≤ ν.v t := by
    intro y yU hyU
    have hred : y.red.pt ∈ U := by
      show (specMapOfRingHom₂ (residue O) ≫ y.1) (closedPoint _) ∈ U
      rw [← hyU]
      exact memU U _
    have h1 := hv y (yU ≫ g) (by rw [Category.assoc, hg, Scheme.homOfLE_ι, hyU]) hred
    have e : fn (yU ≫ g) σ = yU.appTop (g.appTop σ) := by
      rw [fn, Scheme.Hom.comp_appTop]; rfl
    rwa [e] at h1
  exact QuotientOnOpen.exists_mul_eq_constant ν A U (g.appTop σ) t t₀ ht ht₀ hσU hdivU hLC (fun U' y hy => (hPt U' y).mp hy) hvU

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SmoothGenericModel
open IntegralModel₂ MiddleDegreeVanishing
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

section gen
variable {B U : IntegralModel₂ O K} {V : B.M.Opens} (e : U.M ≅ V) (he : e.hom ≫ V.ι ≫ B.f = U.f)

def openGenericFibreMap : U.G ⟶ B.G := B.sq.lift (U.g ≫ e.hom ≫ V.ι) U.fG (by
  rw [Category.assoc, Category.assoc, he, U.sq.w])

theorem openGenericFibreMap_comp_g : openGenericFibreMap e he ≫ B.g = U.g ≫ e.hom ≫ V.ι := IsPullback.lift_fst _ _ _ _

theorem openGenericFibreMap_comp_structureMap : openGenericFibreMap e he ≫ B.fG = U.fG := IsPullback.lift_snd _ _ _ _

theorem isPullback_genM : IsPullback U.g (openGenericFibreMap e he) (e.hom ≫ V.ι) B.g :=
  IsPullback.of_bot (by rw [openGenericFibreMap_comp_structureMap, Category.assoc, he]; exact U.sq) (openGenericFibreMap_comp_g e he).symm B.sq

theorem isOpenImmersion_genM : IsOpenImmersion (openGenericFibreMap e he) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_genM e he) inferInstance

end gen

theorem modification_comp_structureMap {A : IntegralModel₂ O K} (μ : ModelModification Λ A) : μ.d ≫ A.fG = μ.B.fG := by
  have := (inferInstance : Trait O K).op
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, ← Category.assoc, μ.w, Category.assoc,
    μ.ov, μ.B.sq.w]

theorem smooth_U {A U : IntegralModel₂ O K} (μ : ModelModification Λ A) {V : μ.B.M.Opens} (e : U.M ≅ V) (he : e.hom ≫ V.ι ≫ μ.B.f = U.f)
    (n : ℕ) (h : SmoothOfRelativeDimension n A.fG) : SmoothOfRelativeDimension n U.fG := by
  rw [← openGenericFibreMap_comp_structureMap e he, ← modification_comp_structureMap μ]
  haveI := isOpenImmersion_genM e he
  have := smoothOfRelativeDimension_comp (n := 0) (m := n) (openGenericFibreMap e he ≫ μ.d) A.fG
  rwa [zero_add, Category.assoc] at this

end SmoothGenericModel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PreimageSubmodel
open IntegralModel₂ MiddleDegreeVanishing SmoothGenericModel ModificationOverBasic
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A U : IntegralModel₂ O K} {μ μ' : ModelModification Λ A} (o : μ'.Over μ) (V : μ.B.M.Opens) (e : U.M ≅ V)
  (he : e.hom ≫ V.ι ≫ μ.B.f = U.f) (hN : TopologicalSpace.NoetherianSpace μ'.B.M)

abbrev submodelOnPreimage : IntegralModel₂ O K where
  M := o.r ⁻¹ᵁ V
  f := (o.r ⁻¹ᵁ V).ι ≫ μ'.B.f
  qs := (OpenSubmodel.openSubmodel₂ μ'.B hN (o.r ⁻¹ᵁ V)).qs
  lft := inferInstance
  G := μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)
  g := μ'.B.g ∣_ (o.r ⁻¹ᵁ V)
  fG := (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι ≫ μ'.B.fG
  sq := (OpenSubmodel.openSubmodel₂ μ'.B hN (o.r ⁻¹ᵁ V)).sq
  dense := (OpenSubmodel.openSubmodel₂ μ'.B hN (o.r ⁻¹ᵁ V)).dense

def preimageRestrictedMap : (submodelOnPreimage o V hN).M ⟶ U.M := (o.r ∣_ V) ≫ e.inv

include he in
theorem resA_comp_f : preimageRestrictedMap o V e hN ≫ U.f = (submodelOnPreimage o V hN).f := by
  show ((o.r ∣_ V) ≫ e.inv) ≫ U.f = (o.r ⁻¹ᵁ V).ι ≫ μ'.B.f
  rw [← he, Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, morphismRestrict_ι, Category.assoc, over_comp_structureMap o]

theorem preimageRestrictedMap_comp_hom : preimageRestrictedMap o V e hN ≫ e.hom = o.r ∣_ V := by
  show ((o.r ∣_ V) ≫ e.inv) ≫ e.hom = o.r ∣_ V
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

include he in
def preimageGenericMap : (submodelOnPreimage o V hN).G ⟶ U.G := U.sq.lift ((submodelOnPreimage o V hN).g ≫ preimageRestrictedMap o V e hN) (submodelOnPreimage o V hN).fG (by
  rw [Category.assoc, resA_comp_f o V e he hN, (submodelOnPreimage o V hN).sq.w])

theorem genD_comp_g : preimageGenericMap o V e he hN ≫ U.g = (submodelOnPreimage o V hN).g ≫ preimageRestrictedMap o V e hN := IsPullback.lift_fst _ _ _ _

instance isIso_d : IsIso o.d := d_iso o

theorem key_r : (inv o.d ≫ μ'.B.g) ≫ o.r = μ.B.g := by
  rw [Category.assoc, ← o.wd, IsIso.inv_hom_id_assoc]

theorem g_incl : (submodelOnPreimage o V hN).g ≫ (o.r ⁻¹ᵁ V).ι = (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι ≫ μ'.B.g := morphismRestrict_ι _ _

theorem memι {X : SmallScheme₂} (W : X.Opens) (x : (W : SmallScheme₂)) : W.ι x ∈ W := by
  have : W.ι x ∈ Set.range W.ι := ⟨x, rfl⟩
  rwa [Scheme.Opens.range_ι] at this

theorem range_openGenericFibreMap_subset : Set.range (openGenericFibreMap e he ≫ inv o.d) ⊆ Set.range (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  show o.r (μ'.B.g ((openGenericFibreMap e he ≫ inv o.d) x)) ∈ V
  have h : (openGenericFibreMap e he ≫ inv o.d) ≫ μ'.B.g ≫ o.r = U.g ≫ e.hom ≫ V.ι := by
    rw [Category.assoc, ← Category.assoc (inv o.d), key_r o, openGenericFibreMap_comp_g]
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact memι V _

include e he in
def genI : U.G ⟶ (submodelOnPreimage o V hN).G :=
  show U.G ⟶ (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V) : Scheme) from
    IsOpenImmersion.lift (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι (openGenericFibreMap e he ≫ inv o.d) (range_openGenericFibreMap_subset o V e he)

theorem genI_comp_inclusion : genI o V e he hN ≫ (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι = openGenericFibreMap e he ≫ inv o.d := by
  exact IsOpenImmersion.lift_fac (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι _ _

end PreimageSubmodel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictedModification
open IntegralModel₂ MiddleDegreeVanishing SmoothGenericModel PreimageSubmodel ModificationOverBasic
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A U : IntegralModel₂ O K} {μ μ' : ModelModification Λ A} (o : μ'.Over μ) (V : μ.B.M.Opens) (e : U.M ≅ V)
  (he : e.hom ≫ V.ι ≫ μ.B.f = U.f) (hN : TopologicalSpace.NoetherianSpace μ'.B.M)

theorem genD_comp_chain : preimageGenericMap o V e he hN ≫ U.g ≫ e.hom ≫ V.ι =
    (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι ≫ μ'.B.g ≫ o.r := by
  rw [reassoc_of% (genD_comp_g o V e he hN), reassoc_of% (preimageRestrictedMap_comp_hom o V e hN), morphismRestrict_ι,
    reassoc_of% (g_incl o V hN)]

theorem genI_comp_chain : genI o V e he hN ≫ (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι ≫ μ'.B.g ≫ o.r = U.g ≫ e.hom ≫ V.ι := by
  rw [reassoc_of% (genI_comp_inclusion o V e he hN), ← Category.assoc (inv o.d), key_r o, openGenericFibreMap_comp_g]

theorem isIso_genD : IsIso (preimageGenericMap o V e he hN) := by
  have hU := OpenSubmodel.gOpen U
  have hB := OpenSubmodel.gOpen μ.B
  refine ⟨⟨genI o V e he hN, ?_, ?_⟩⟩
  · rw [← cancel_mono ((μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι ≫ o.d ≫ μ.B.g), Category.id_comp, o.wd, Category.assoc,
      reassoc_of% (genI_comp_inclusion o V e he hN), ← Category.assoc (inv o.d), key_r o, openGenericFibreMap_comp_g, genD_comp_chain]
  · rw [← cancel_mono (U.g ≫ e.hom ≫ V.ι), Category.id_comp, Category.assoc, genD_comp_chain, genI_comp_chain]

theorem isProper_resA : IsProper (preimageRestrictedMap o V e hN) := by
  have : IsProper (o.r ∣_ V) :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict o.r V).flip (r_proper o)
  show IsProper ((o.r ∣_ V) ≫ e.inv)
  infer_instance

theorem pbc_resA : UniversalPushforwardBaseChange Λ (preimageRestrictedMap o V e hN) :=
  (o.pbc.bc (isPullback_morphismRestrict o.r V).flip).comp (universalPushforwardBaseChange_integral e.inv)

abbrev restrictModification : ModelModification Λ U where
  B := submodelOnPreimage o V hN
  a := preimageRestrictedMap o V e hN
  ov := resA_comp_f o V e he hN
  pr := isProper_resA o V e hN
  pbc := pbc_resA o V e hN
  d := preimageGenericMap o V e he hN
  w := genD_comp_g o V e he hN
  iso := isIso_genD o V e he hN

end RestrictedModification
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing SmoothGenericModel PreimageSubmodel RestrictedModification ModificationOverBasic

theorem resMd (Λ : Type) [CommRing Λ] (l : ℕ) (N : ModuleCat.{0} Λ) (hA : ModelProperties Λ l) : ModelRestrictionToOpen Λ l N := by
  intro O K _ _ _ _ _ hl hL A μ V U e he
  obtain ⟨hM1, -⟩ := hA O K hl hL
  refine ⟨fun n hn => smooth_U μ e he n hn, fun μ' o => ?_⟩
  have hN := (hM1 μ'.B).1
  refine ⟨restrictModification o V e he hN, Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · rw [Iso.refl_hom, Category.id_comp]
    exact preimageRestrictedMap_comp_hom o V e hN
  · intro hf
    show Flat ((o.r ⁻¹ᵁ V).ι ≫ μ'.B.f)
    infer_instance
  · intro T S hT
    refine ⟨hT.1.preimage (Scheme.Hom.continuous _), ?_, fun y => ?_⟩
    · rintro x hx ⟨z, rfl⟩
      apply hT.2.1 hx
      refine ⟨(μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι z, ?_⟩
      show μ'.B.g ((μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι z) = (o.r ⁻¹ᵁ V).ι ((μ'.B.g ∣_ (o.r ⁻¹ᵁ V)) z)
      have h := congrArg (fun f : (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V) : Scheme) ⟶ μ'.B.M => f z) (morphismRestrict_ι μ'.B.g (o.r ⁻¹ᵁ V))
      simpa only [Scheme.Hom.comp_apply] using h.symm
    · let y' : μ'.B.Pt := ⟨y.1 ≫ (o.r ⁻¹ᵁ V).ι, by rw [Category.assoc]; exact y.2⟩
      have key := hT.2.2 y'
      have hx1 : (y'.map o.r (over_comp_structureMap o)).1 = (y.map (restrictModification o V e he hN).a (restrictModification o V e he hN).ov).1 ≫ e.hom ≫ V.ι := by
        show (y.1 ≫ (o.r ⁻¹ᵁ V).ι) ≫ o.r = (y.1 ≫ preimageRestrictedMap o V e hN) ≫ e.hom ≫ V.ι
        rw [Category.assoc, Category.assoc, reassoc_of% (preimageRestrictedMap_comp_hom o V e hN), morphismRestrict_ι]
      have hm : (y'.map o.r (over_comp_structureMap o)).map μ.a μ.ov = y'.map μ'.a μ'.ov := map_map _ _ _ _ _ _ _ o.w
      change y'.red.pt ∈ T ↔ _
      rw [key]
      constructor
      · intro h
        exact ⟨_, hx1, by rw [hm]; exact h⟩
      · rintro ⟨x, hx, hxS⟩
        have : x = y'.map o.r (over_comp_structureMap o) := Subtype.ext (hx.trans hx1.symm)
        subst this
        rwa [hm] at hxS
  · intro K' φ hφ
    have sq : IsPullback (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι (μ'.B.g ∣_ (o.r ⁻¹ᵁ V)) μ'.B.g (o.r ⁻¹ᵁ V).ι :=
      (isPullback_morphismRestrict _ _).flip
    obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cst (μ'.B.g ⁻¹ᵁ (o.r ⁻¹ᵁ V)).ι N) (DerivedArrowOver.cartesianArrow (o.r ⁻¹ᵁ V).ι K')
      (DerivedArrowOver.cst_isCartesianOfDegree N) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    rw [Iso.refl_hom, Category.id_comp]
    exact ⟨_, φ', _, baseChangeAlong_etale _ _ φ' φ _ _ hbc (bounded_single₂ _) hφ, DerivedArrowOver.cart_isCartesianOfDegree _ _⟩

end NearbyCycles
end
end

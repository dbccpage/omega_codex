import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace IsoRestrictionSchemeImage
variable {X Y Z P : Scheme}

theorem isoSub (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have h' : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := by intro x hx; exact h hx
  have s := isPullback_morphismRestrict f V
  rw [← Scheme.homOfLE_ι _ h', ← Scheme.homOfLE_ι _ h] at s
  have sq := IsPullback.of_bot s (morphismRestrict_homOfLE f V U h) (isPullback_morphismRestrict f U)
  exact sq.isIso_fst_of_isIso

theorem isIso_morphismRestrict_of_isPullback {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback fst snd f g) (W : Z.Opens)
    [IsIso (g ∣_ W)] : IsIso (fst ∣_ f ⁻¹ᵁ W) := by
  have hr : Set.range ((fst ⁻¹ᵁ f ⁻¹ᵁ W).ι ≫ snd) ⊆ Set.range (g ⁻¹ᵁ W).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : (snd ≫ g) x.1 = (fst ≫ f) x.1 := by rw [sq.w]
    show g (snd x.1) ∈ W
    have e' : g (snd x.1) = f (fst x.1) := e
    rw [e']; exact x.2
  set k := IsOpenImmersion.lift (g ⁻¹ᵁ W).ι ((fst ⁻¹ᵁ f ⁻¹ᵁ W).ι ≫ snd) hr
  have hk : k ≫ (g ⁻¹ᵁ W).ι = (fst ⁻¹ᵁ f ⁻¹ᵁ W).ι ≫ snd := IsOpenImmersion.lift_fac _ _ _
  have s := (isPullback_morphismRestrict fst (f ⁻¹ᵁ W)).paste_vert sq
  rw [← hk, ← morphismRestrict_ι] at s
  have p : fst ∣_ f ⁻¹ᵁ W ≫ f ∣_ W = k ≫ g ∣_ W := by
    rw [← cancel_mono W.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc]
    rw [reassoc_of% hk, sq.w]
  exact (IsPullback.of_bot s p (isPullback_morphismRestrict g W)).isIso_fst_of_isIso

theorem imIso (U : P.Opens) {V : P.Opens} (hV : V ≤ U) : IsIso (U.ι.imageι ∣_ V) := by
  suffices IsIso (U.ι.imageι ∣_ U) from isoSub _ hV
  have hr : Set.range U.ι.toImage ⊆ Set.range (U.ι.imageι ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : (U.ι.toImage ≫ U.ι.imageι) x = U.ι x := by rw [Scheme.Hom.toImage_imageι]
    show U.ι.imageι (U.ι.toImage x) ∈ U
    have e' : U.ι.imageι (U.ι.toImage x) = U.ι x := e
    rw [e']; exact x.2
  set s := IsOpenImmersion.lift (U.ι.imageι ⁻¹ᵁ U).ι U.ι.toImage hr
  have hs : s ≫ U.ι.imageι ∣_ U = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
      Scheme.Hom.toImage_imageι, Category.id_comp]
  have : Mono (U.ι.imageι ∣_ U) := by
    have : Mono (U.ι.imageι ∣_ U ≫ U.ι) := by rw [morphismRestrict_ι]; infer_instance
    exact mono_of_mono _ U.ι
  have : IsSplitEpi (U.ι.imageι ∣_ U) := IsSplitEpi.mk' ⟨s, hs⟩
  exact isIso_of_mono_of_isSplitEpi _

theorem imRange (U : P.Opens) [QuasiCompact U.ι] : Set.range U.ι.imageι = closure (U : Set P) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, Scheme.Opens.range_ι]

end IsoRestrictionSchemeImage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ModificationFibreProduct
open IntegralModel₂ IsoRestrictionSchemeImage
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A A₀ : IntegralModel₂ O K} (p : Cov A A₀) (μ₀ : ModelModification Λ A₀) (μ : ModelModification Λ A)

abbrev modificationFibreProduct₂ : Scheme := pullback (μ.a ≫ p.π) μ₀.a
abbrev fibreProductFst₂ : modificationFibreProduct₂ p μ₀ μ ⟶ μ.B.M := pullback.fst _ _
abbrev fibreProductSnd₂ : modificationFibreProduct₂ p μ₀ μ ⟶ μ₀.B.M := pullback.snd _ _
abbrev fibreProductStructureMap : modificationFibreProduct₂ p μ₀ μ ⟶ Sp O := fibreProductFst₂ p μ₀ μ ≫ μ.B.f
def fibreProductGenericSet : Set (modificationFibreProduct₂ p μ₀ μ) := fibreProductStructureMap p μ₀ μ ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K))
def isoLocusUnion : Set A.M := ⋃ (Y : A.M.Opens) (_ : ∃ Y₀ : A₀.M.Opens, Y ≤ p.π ⁻¹ᵁ Y₀ ∧ IsIso (μ₀.a ∣_ Y₀) ∧ IsIso (μ.a ∣_ Y)),
  (Y : Set A.M)

theorem isPullback_modificationFibreProduct : IsPullback (fibreProductFst₂ p μ₀ μ) (fibreProductSnd₂ p μ₀ μ) (μ.a ≫ p.π) μ₀.a := IsPullback.of_hasPullback _ _

instance : IsProper (fibreProductFst₂ p μ₀ μ) := MorphismProperty.of_isPullback (isPullback_modificationFibreProduct p μ₀ μ).flip inferInstance
instance : IsProper (fibreProductSnd₂ p μ₀ μ) := MorphismProperty.of_isPullback (isPullback_modificationFibreProduct p μ₀ μ) inferInstance

theorem isOpen_range : IsOpen (Set.range (specMapOfRingHom₂ (algebraMap O K))) := by
  have := (inferInstance : Trait O K).op
  exact (specMapOfRingHom₂ (algebraMap O K)).isOpenEmbedding.isOpen_range

theorem isOpen_fibreProductGenericSet : IsOpen (fibreProductGenericSet p μ₀ μ) := (isOpen_range (O := O) (K := K)).preimage (fibreProductStructureMap p μ₀ μ).continuous

theorem isOpen_isoLocusUnion : IsOpen (isoLocusUnion p μ₀ μ) := isOpen_biUnion fun Y _ => Y.2

def genericUnionIsoOpen : (modificationFibreProduct₂ p μ₀ μ).Opens := ⟨fibreProductGenericSet p μ₀ μ ∪ (fibreProductFst₂ p μ₀ μ ≫ μ.a) ⁻¹' isoLocusUnion p μ₀ μ,
  (isOpen_fibreProductGenericSet p μ₀ μ).union ((isOpen_isoLocusUnion p μ₀ μ).preimage (fibreProductFst₂ p μ₀ μ ≫ μ.a).continuous)⟩

theorem sepOf {X Y : Scheme} (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

instance : (modificationFibreProduct₂ p μ₀ μ).IsSeparated := sepOf (fibreProductFst₂ p μ₀ μ)

abbrev closureIncl : (genericUnionIsoOpen p μ₀ μ).ι.image ⟶ modificationFibreProduct₂ p μ₀ μ := (genericUnionIsoOpen p μ₀ μ).ι.imageι
abbrev closureStructureMap : (genericUnionIsoOpen p μ₀ μ).ι.image ⟶ Sp O := closureIncl p μ₀ μ ≫ fibreProductStructureMap p μ₀ μ

instance : IsQuasiCompactSeparated (genericUnionIsoOpen p μ₀ μ).ι.image :=
  ⟨QuasiCompact.compactSpace_of_compactSpace (closureIncl p μ₀ μ), sepOf (closureIncl p μ₀ μ)⟩

theorem isCompact_genericUnionIsoOpen (hN : TopologicalSpace.NoetherianSpace A.M) : IsCompact (genericUnionIsoOpen p μ₀ μ : Set (modificationFibreProduct₂ p μ₀ μ)) := by
  refine IsCompact.union ?_ ?_
  · exact QuasiCompact.isCompact_preimage (f := fibreProductStructureMap p μ₀ μ) _ isOpen_range
      (isCompact_range (specMapOfRingHom₂ (algebraMap O K)).continuous)
  · exact QuasiCompact.isCompact_preimage (f := fibreProductFst₂ p μ₀ μ ≫ μ.a) _ (isOpen_isoLocusUnion p μ₀ μ)
      (TopologicalSpace.NoetherianSpace.isCompact _)

theorem qcU (hN : TopologicalSpace.NoetherianSpace A.M) : QuasiCompact (genericUnionIsoOpen p μ₀ μ).ι := by
  have : CompactSpace (genericUnionIsoOpen p μ₀ μ) := isCompact_iff_compactSpace.mp (isCompact_genericUnionIsoOpen p μ₀ μ hN)
  exact (quasiCompact_iff_compactSpace _).mpr this

theorem genPt (w : μ.B.G) : μ.B.f (μ.B.g w) ∈ Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
  have e : (μ.B.fG ≫ specMapOfRingHom₂ (algebraMap O K)) w = (μ.B.g ≫ μ.B.f) w := by rw [μ.B.sq.w]
  exact ⟨μ.B.fG w, e⟩

theorem sub_cl : (genericUnionIsoOpen p μ₀ μ : Set (modificationFibreProduct₂ p μ₀ μ)) ⊆ closure (fibreProductGenericSet p μ₀ μ) := by
  rintro x (hx | hx)
  · exact subset_closure hx
  · simp only [isoLocusUnion, Set.mem_preimage, Set.mem_iUnion] at hx
    obtain ⟨Y, ⟨Y₀, hYY, h₀, h₁⟩, hxY⟩ := hx
    have i1 : IsIso (fibreProductFst₂ p μ₀ μ ∣_ (μ.a ≫ p.π) ⁻¹ᵁ Y₀) := isIso_morphismRestrict_of_isPullback (isPullback_modificationFibreProduct p μ₀ μ) Y₀
    have hle : μ.a ⁻¹ᵁ Y ≤ (μ.a ≫ p.π) ⁻¹ᵁ Y₀ := fun z hz => hYY hz
    have i2 : IsIso (fibreProductFst₂ p μ₀ μ ∣_ μ.a ⁻¹ᵁ Y) := isoSub _ hle
    have hj : IsOpenImmersion ((fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι ≫ fibreProductFst₂ p μ₀ μ) := by
      rw [← morphismRestrict_ι]; infer_instance
    rw [mem_closure_iff]
    intro N hN hxN
    have hxV : x ∈ fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y := hxY
    have hS : IsOpen (((fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι ≫ fibreProductFst₂ p μ₀ μ) '' ((fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι ⁻¹' N)) :=
      ((fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι ≫ fibreProductFst₂ p μ₀ μ).isOpenEmbedding.isOpenMap _
        (hN.preimage (fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι.continuous)
    obtain ⟨z, ⟨v, hvN, rfl⟩, ⟨w, hw⟩⟩ := μ.B.dense.inter_open_nonempty _ hS ⟨_, ⟨⟨x, hxV⟩, hxN, rfl⟩⟩
    refine ⟨v.1, hvN, ?_⟩
    show μ.B.f (fibreProductFst₂ p μ₀ μ v.1) ∈ Set.range (specMapOfRingHom₂ (algebraMap O K))
    have e1 : ((fibreProductFst₂ p μ₀ μ ⁻¹ᵁ μ.a ⁻¹ᵁ Y).ι ≫ fibreProductFst₂ p μ₀ μ) v = fibreProductFst₂ p μ₀ μ v.1 := rfl
    rw [← e1, ← hw]
    exact genPt μ w

theorem dense_g (hN : TopologicalSpace.NoetherianSpace A.M) :
    Dense (Set.range (pullback.fst (closureStructureMap p μ₀ μ) (specMapOfRingHom₂ (algebraMap O K)))) := by
  have := qcU p μ₀ μ hN
  have := (inferInstance : Trait O K).op
  have hd := (genericUnionIsoOpen p μ₀ μ).ι.toImage.denseRange
  rw [IsOpenImmersion.range_pullbackFst]
  rw [← dense_closure]
  refine Dense.mono ?_ hd
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ closure {u' : (genericUnionIsoOpen p μ₀ μ : Scheme) | u'.1 ∈ fibreProductGenericSet p μ₀ μ} := by
    rw [(genericUnionIsoOpen p μ₀ μ).ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    have h1 : u.1 ∈ closure ((genericUnionIsoOpen p μ₀ μ : Set (modificationFibreProduct₂ p μ₀ μ)) ∩ fibreProductGenericSet p μ₀ μ) :=
      (genericUnionIsoOpen p μ₀ μ).2.inter_closure ⟨u.2, sub_cl p μ₀ μ u.2⟩
    refine closure_mono ?_ h1
    rintro y ⟨hyU, hyG⟩
    exact ⟨⟨y, hyU⟩, hyG, rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (genericUnionIsoOpen p μ₀ μ).ι.toImage.continuous ⟨u, hu, rfl⟩)
  rintro _ ⟨u', hu', rfl⟩
  show closureStructureMap p μ₀ μ ((genericUnionIsoOpen p μ₀ μ).ι.toImage u') ∈ ((specMapOfRingHom₂ (algebraMap O K)).opensRange : Set _)
  rw [Scheme.Hom.coe_opensRange]
  have e : ((genericUnionIsoOpen p μ₀ μ).ι.toImage ≫ closureIncl p μ₀ μ ≫ fibreProductStructureMap p μ₀ μ) u' = ((genericUnionIsoOpen p μ₀ μ).ι ≫ fibreProductStructureMap p μ₀ μ) u' := by
    rw [Scheme.Hom.toImage_imageι_assoc]
  show ((genericUnionIsoOpen p μ₀ μ).ι.toImage ≫ closureIncl p μ₀ μ ≫ fibreProductStructureMap p μ₀ μ) u' ∈ _
  rw [e]; exact hu'

end ModificationFibreProduct
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ClosureGenericFibre
open IntegralModel₂ IsoRestrictionSchemeImage ModificationFibreProduct
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A A₀ : IntegralModel₂ O K} (p : Cov A A₀) (μ₀ : ModelModification Λ A₀) (μ : ModelModification Λ A)

abbrev closureGenericFibre₂ : SmallScheme₂ := pullback (closureStructureMap p μ₀ μ) (specMapOfRingHom₂ (algebraMap O K))
abbrev closureGenericIncl : closureGenericFibre₂ p μ₀ μ ⟶ (genericUnionIsoOpen p μ₀ μ).ι.image := pullback.fst _ _
abbrev closureGenericStructureMap : closureGenericFibre₂ p μ₀ μ ⟶ Sp K := pullback.snd _ _

def closureGenericFibreMap : closureGenericFibre₂ p μ₀ μ ⟶ μ.B.G := μ.B.sq.lift (closureGenericIncl p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ) (closureGenericStructureMap p μ₀ μ) (by
  simp only [Category.assoc]; exact pullback.condition)

theorem closureGenericFibreMap_comp_g : closureGenericFibreMap p μ₀ μ ≫ μ.B.g = closureGenericIncl p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ := IsPullback.lift_fst _ _ _ _
theorem closureGenericFibreMap_comp_structure : closureGenericFibreMap p μ₀ μ ≫ μ.B.fG = closureGenericStructureMap p μ₀ μ := IsPullback.lift_snd _ _ _ _

def genericFibreSndCoord : μ.B.G ⟶ μ₀.B.M := μ.d ≫ p.d ≫ inv μ₀.d ≫ μ₀.B.g

theorem genericFibreSndCoord_comm : μ.B.g ≫ μ.a ≫ p.π = genericFibreSndCoord p μ₀ μ ≫ μ₀.a := by
  rw [← reassoc_of% μ.w, ← p.w, genericFibreSndCoord]
  simp only [Category.assoc, ← μ₀.w, IsIso.inv_hom_id_assoc]

def liftQ : μ.B.G ⟶ modificationFibreProduct₂ p μ₀ μ := pullback.lift μ.B.g (genericFibreSndCoord p μ₀ μ) (genericFibreSndCoord_comm p μ₀ μ)

theorem range_lift_subset_genericUnionIsoOpen : Set.range (liftQ p μ₀ μ) ⊆ Set.range (genericUnionIsoOpen p μ₀ μ).ι := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  left
  show μ.B.f (fibreProductFst₂ p μ₀ μ (liftQ p μ₀ μ z)) ∈ Set.range (specMapOfRingHom₂ (algebraMap O K))
  have e : (liftQ p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ) z = μ.B.g z := by rw [liftQ, pullback.lift_fst]
  rw [show fibreProductFst₂ p μ₀ μ (liftQ p μ₀ μ z) = (liftQ p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ) z from rfl, e]
  exact genPt μ z

def liftM : μ.B.G ⟶ (genericUnionIsoOpen p μ₀ μ).ι.image :=
  IsOpenImmersion.lift (genericUnionIsoOpen p μ₀ μ).ι (liftQ p μ₀ μ) (range_lift_subset_genericUnionIsoOpen p μ₀ μ) ≫ (genericUnionIsoOpen p μ₀ μ).ι.toImage

theorem lift_comp_closureIncl : liftM p μ₀ μ ≫ closureIncl p μ₀ μ = liftQ p μ₀ μ := by
  rw [liftM, Category.assoc, Scheme.Hom.toImage_imageι, IsOpenImmersion.lift_fac]

def toClosureGenericFibre : μ.B.G ⟶ closureGenericFibre₂ p μ₀ μ := pullback.lift (liftM p μ₀ μ) μ.B.fG (by
  show liftM p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.B.f = _
  rw [reassoc_of% (lift_comp_closureIncl p μ₀ μ), liftQ, pullback.lift_fst_assoc]
  exact μ.B.sq.w)

theorem projections_comm_structure_map : fibreProductSnd₂ p μ₀ μ ≫ μ₀.B.f = fibreProductFst₂ p μ₀ μ ≫ μ.B.f := by
  rw [← μ₀.ov, ← μ.ov, ← p.ov]
  have e := pullback.condition (f := μ.a ≫ p.π) (g := μ₀.a)
  rw [reassoc_of% e]

theorem closureGenericFibreMap_comp_eq : closureGenericFibreMap p μ₀ μ ≫ genericFibreSndCoord p μ₀ μ = closureGenericIncl p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A₀.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A₀.sq.flip inferInstance
  have hx : (closureGenericIncl p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ) ≫ μ₀.B.f = closureGenericStructureMap p μ₀ μ ≫ specMapOfRingHom₂ (algebraMap O K) := by
    simp only [Category.assoc, projections_comm_structure_map]; exact pullback.condition
  have h1 : (μ₀.B.sq.lift _ _ hx ≫ μ₀.d) ≫ A₀.g = (closureGenericFibreMap p μ₀ μ ≫ μ.d ≫ p.d) ≫ A₀.g := by
    simp only [Category.assoc, μ₀.w, p.w, reassoc_of% μ.w, reassoc_of% (closureGenericFibreMap_comp_g p μ₀ μ), IsPullback.lift_fst_assoc]
    rw [← pullback.condition (f := μ.a ≫ p.π) (g := μ₀.a)]
  have h2 := (cancel_mono A₀.g).mp h1
  have h3 : μ₀.B.sq.lift _ _ hx = (closureGenericFibreMap p μ₀ μ ≫ μ.d ≫ p.d) ≫ inv μ₀.d := (IsIso.eq_comp_inv μ₀.d).mpr h2
  calc closureGenericFibreMap p μ₀ μ ≫ genericFibreSndCoord p μ₀ μ = μ₀.B.sq.lift _ _ hx ≫ μ₀.B.g := by rw [h3, genericFibreSndCoord]; simp only [Category.assoc]
    _ = _ := IsPullback.lift_fst _ _ _ _

theorem closureGenericFibreMap_comp_liftM : closureGenericFibreMap p μ₀ μ ≫ liftM p μ₀ μ = closureGenericIncl p μ₀ μ := by
  rw [← cancel_mono (closureIncl p μ₀ μ), Category.assoc, lift_comp_closureIncl]
  apply pullback.hom_ext
  · rw [Category.assoc, liftQ, pullback.lift_fst, closureGenericFibreMap_comp_g, Category.assoc]
  · rw [Category.assoc, liftQ, pullback.lift_snd, closureGenericFibreMap_comp_eq, Category.assoc]

instance isIso_comparisonMap : IsIso (closureGenericFibreMap p μ₀ μ) := by
  refine ⟨⟨toClosureGenericFibre p μ₀ μ, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, toClosureGenericFibre, pullback.lift_fst, Category.id_comp, ← cancel_mono (closureIncl p μ₀ μ), Category.assoc,
        lift_comp_closureIncl]
      apply pullback.hom_ext
      · rw [Category.assoc, liftQ, pullback.lift_fst, closureGenericFibreMap_comp_g, Category.assoc]
      · rw [Category.assoc, liftQ, pullback.lift_snd, closureGenericFibreMap_comp_eq, Category.assoc]
    · rw [Category.assoc, toClosureGenericFibre, pullback.lift_snd, closureGenericFibreMap_comp_structure, Category.id_comp]
  · apply μ.B.sq.hom_ext
    · rw [Category.assoc, closureGenericFibreMap_comp_g, toClosureGenericFibre, pullback.lift_fst_assoc, reassoc_of% (lift_comp_closureIncl p μ₀ μ), liftQ, pullback.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, closureGenericFibreMap_comp_structure, toClosureGenericFibre, pullback.lift_snd, Category.id_comp]

abbrev modelB (hN : TopologicalSpace.NoetherianSpace A.M) : IntegralModel₂ O K where
  M := (genericUnionIsoOpen p μ₀ μ).ι.image
  f := closureStructureMap p μ₀ μ
  G := μ.B.G
  g := liftM p μ₀ μ
  fG := μ.B.fG
  sq := (IsPullback.of_hasPullback (closureStructureMap p μ₀ μ) (specMapOfRingHom₂ (algebraMap O K))).of_iso (asIso (closureGenericFibreMap p μ₀ μ))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, asIso_hom, closureGenericFibreMap_comp_liftM])
    (by rw [Iso.refl_hom, Category.comp_id, asIso_hom, closureGenericFibreMap_comp_structure])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  dense := (dense_g p μ₀ μ hN).mono (by
    rintro _ ⟨x, rfl⟩
    have e : (closureGenericFibreMap p μ₀ μ ≫ liftM p μ₀ μ) x = closureGenericIncl p μ₀ μ x := by rw [closureGenericFibreMap_comp_liftM]
    exact ⟨closureGenericFibreMap p μ₀ μ x, e⟩)

def modMu (hN : TopologicalSpace.NoetherianSpace A.M) : ModelModification Λ A where
  B := modelB p μ₀ μ hN
  a := closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a
  ov := by
    show (closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a) ≫ A.f = closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.B.f
    rw [Category.assoc, Category.assoc, μ.ov]
  pr := by show IsProper (closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a); infer_instance
  pbc := UniversalPushforwardBaseChange.comp (p := closureIncl p μ₀ μ) (q := fibreProductFst₂ p μ₀ μ ≫ μ.a) (universalPushforwardBaseChange_integral (closureIncl p μ₀ μ))
    (UniversalPushforwardBaseChange.comp (p := fibreProductFst₂ p μ₀ μ) (q := μ.a) (μ₀.pbc.bc (isPullback_modificationFibreProduct p μ₀ μ).flip) μ.pbc)
  d := μ.d
  iso := μ.iso
  w := by
    show μ.d ≫ A.g = liftM p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a
    rw [μ.w, reassoc_of% (lift_comp_closureIncl p μ₀ μ), liftQ, pullback.lift_fst_assoc]

def overMu (hN : TopologicalSpace.NoetherianSpace A.M) : (modMu p μ₀ μ hN).Over μ where
  r := closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ
  w := Category.assoc _ _ _
  pbc := UniversalPushforwardBaseChange.comp (p := closureIncl p μ₀ μ) (q := fibreProductFst₂ p μ₀ μ) (universalPushforwardBaseChange_integral (closureIncl p μ₀ μ)) (μ₀.pbc.bc (isPullback_modificationFibreProduct p μ₀ μ).flip)
  d := 𝟙 _
  wd := by
    show 𝟙 _ ≫ μ.B.g = liftM p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ
    rw [Category.id_comp, reassoc_of% (lift_comp_closureIncl p μ₀ μ), liftQ, pullback.lift_fst]

def covMu (hN : TopologicalSpace.NoetherianSpace A.M) : Cov (modMu p μ₀ μ hN).B μ₀.B where
  π := closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ
  ov := by
    show (closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ) ≫ μ₀.B.f = closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.B.f
    rw [Category.assoc, projections_comm_structure_map]
  pr := by show IsProper (closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ); infer_instance
  d := μ.d ≫ p.d ≫ inv μ₀.d
  fin := (inferInstance : IsFinite (μ.d ≫ p.d ≫ inv μ₀.d))
  et := (inferInstance : Etale (μ.d ≫ p.d ≫ inv μ₀.d))
  w := by
    show (μ.d ≫ p.d ≫ inv μ₀.d) ≫ μ₀.B.g = liftM p μ₀ μ ≫ closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ
    rw [reassoc_of% (lift_comp_closureIncl p μ₀ μ), liftQ, pullback.lift_snd, genericFibreSndCoord]
    simp only [Category.assoc]

end ClosureGenericFibre
open IsoRestrictionSchemeImage ModificationFibreProduct ClosureGenericFibre
theorem fibCl2 (Λ : Type) [CommRing Λ] (l : ℕ) (h : ModelProperties Λ l) : FibCl2 Λ l := by
  intro O K _ _ _ _ _ hl hL A A₀ p μ₀ μ
  have hN := ((h O K hl hL).1 A).1
  refine ⟨modMu p μ₀ μ hN, overMu p μ₀ μ hN, covMu p μ₀ μ hN, ?_, ?_, ?_⟩
  · show (closureIncl p μ₀ μ ≫ fibreProductSnd₂ p μ₀ μ) ≫ μ₀.a = (closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a) ≫ p.π
    simp only [Category.assoc]
    rw [← pullback.condition (f := μ.a ≫ p.π) (g := μ₀.a)]
  · intro hp
    exact UniversalPushforwardBaseChange.comp (p := closureIncl p μ₀ μ) (q := fibreProductSnd₂ p μ₀ μ) (universalPushforwardBaseChange_integral (closureIncl p μ₀ μ)) ((UniversalPushforwardBaseChange.comp μ.pbc hp).bc (isPullback_modificationFibreProduct p μ₀ μ))
  · intro Y Y₀ hY h₀ h₁
    show IsIso ((closureIncl p μ₀ μ ≫ fibreProductFst₂ p μ₀ μ ≫ μ.a) ∣_ Y)
    rw [morphismRestrict_comp, morphismRestrict_comp]
    have i1 : IsIso (fibreProductFst₂ p μ₀ μ ∣_ (μ.a ≫ p.π) ⁻¹ᵁ Y₀) := isIso_morphismRestrict_of_isPullback (isPullback_modificationFibreProduct p μ₀ μ) Y₀
    have hle : μ.a ⁻¹ᵁ Y ≤ (μ.a ≫ p.π) ⁻¹ᵁ Y₀ := fun z hz => hY hz
    have i2 : IsIso (fibreProductFst₂ p μ₀ μ ∣_ μ.a ⁻¹ᵁ Y) := isoSub _ hle
    have hle' : (fibreProductFst₂ p μ₀ μ ≫ μ.a) ⁻¹ᵁ Y ≤ genericUnionIsoOpen p μ₀ μ := fun x hx =>
      Or.inr (Set.mem_iUnion₂.mpr ⟨Y, ⟨Y₀, hY, h₀, h₁⟩, hx⟩)
    have i3 : IsIso (closureIncl p μ₀ μ ∣_ (fibreProductFst₂ p μ₀ μ ≫ μ.a) ⁻¹ᵁ Y) := imIso _ hle'
    exact IsIso.comp_isIso' i3 (IsIso.comp_isIso' i2 h₁)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CoverOverIdentity
open IntegralModel₂ MiddleDegreeVanishing RepresentativeMonotonicity
variable {Λ : Type} [CommRing Λ]

theorem pre_pre_le {X Y Z : SmallScheme₂} (g : Y ⟶ X) (h : Z ⟶ Y) (k : Z ⟶ X) (e : ∀ z, g (h z) = k z) (s : TruncationPiece X) :
    ((s.pre g).pre h).TruncationPieceLeOver k s := by
  intro z
  refine ⟨fun hz => ?_, fun hy _ => ⟨?_, fun hz => ?_, fun hz => ?_⟩⟩
  · show k z ∈ s.F; rw [← e]; exact hz
  · show k z ∈ s.Y; rw [← e]; exact hy
  · show k z ∈ s.t.T; rw [← e]; exact hz
  · show k z ∈ s.t.T'; rw [← e]; exact hz

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def covId (A : IntegralModel₂ O K) : Cov A A where
  π := 𝟙 _
  ov := Category.id_comp _
  d := 𝟙 _
  w := by simp

def overOfCover {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (p : Cov μ'.B μ.B) (h : p.π ≫ μ.a = μ'.a) (hp : UniversalPushforwardBaseChange Λ p.π) : μ'.Over μ where
  r := p.π
  w := h
  pbc := hp
  d := p.d
  wd := p.w

theorem leS {A : IntegralModel₂ O K} {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (μ μ' : ModelModification Λ A)
    (R : μ'.B.M ⟶ μ.B.M) (hR : R ≫ μ.a = μ'.a)
    (hpt : ∀ T : Set μ'.B.M, IsLocallyClosed T → T ⊆ μ'.B.sp → T.Nonempty → ∃ y : μ'.B.Pt, y.red.pt ∈ T)
    (hsp : ∀ x, R x ∈ μ.B.sp → x ∈ μ'.B.sp) (s s₀ : TruncationPiece μ.B.M) (hF : s₀.F = s.F) (hY : s₀.Y ≤ s.Y)
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    {c : ℚ} (hc : 0 < c) {T : Set μ'.B.M} (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y})
    (σ₀ σ : TruncationPiece μ'.B.M) (e₀F : ∀ y, y ∈ σ₀.F → R y ∈ s₀.F) (eF : ∀ y, R y ∈ s.F → y ∈ σ.F)
    (e₀Y : ∀ y, y ∈ σ₀.Y → R y ∈ s₀.Y) (eY : ∀ y, R y ∈ s.Y → y ∈ σ.Y)
    (e₀T : ∀ y, y ∈ σ₀.t.T → R y ∈ μ.B.sp) (e₀T' : ∀ y, y ∉ σ₀.t.T') (eT : ∀ y, y ∈ T → y ∈ σ.t.T) :
    σ₀.TruncationPieceLeOver (𝟙 _) σ :=
  le_id σ₀ σ (fun y h => eF y (hF ▸ e₀F y h)) (fun y h _ => eY y (hY (e₀Y y h)))
    (fun y hy _ hT' => eT y (rep_in Δ S d μ μ' R hR hpt hsp s s₀ hY hdeg hc hT y (e₀Y y hy) (e₀T y hT')))
    (fun y _ _ h => absurd h (e₀T' y))

end CoverOverIdentity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LimitSurjectivity₂
open IntegralModel₂ MiddleDegreeVanishing RepresentativeMonotonicity CoverOverIdentity
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem surj (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hOv : ModificationOverProperties Λ l) (hFib : FibCl2 Λ l) (hPul : ModificationPullbackUnique Λ l)
    (hTop : ModificationOverAgreeOnPoints Λ l) (hE : CohomologyLimitExistential Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
    (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M) (hCut : ∀ j ∈ S, μ.Cut Δ j (d j)) (hspc : μ.B.spᶜ ⊆ s₀.Y)
    (hF : s₀.F = s.F) (hY : s₀.Y ≤ s.Y) (ht : s₀.t = spP μ.B)
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) (b : ℤ) (z : HS Λ μ.B s₀ b) :
    ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (c : ℚ) (T : Set μ'.B.M)
      (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y}), 0 < c → c ≤ c₀ →
      o.pul s₀ (s₀.pre o.r) b z ∈ Set.range (dgo Λ μ'.B ((s.pre o.r).wt (ClosedPair.cl T hT.1)) (s₀.pre o.r) b) := by
  obtain ⟨μ₁, o₁, c₀, T₁, hT₁, hc₀, w, hw⟩ := (hE O K hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg b).1 z
  refine ⟨c₀, hc₀, fun μ' o c T hT hc hcc => ?_⟩
  obtain ⟨h1, -, -, h4, -⟩ := hMd O K hl hL
  have hpt : ∀ (B : IntegralModel₂ O K) (T : Set B.M), IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T :=
    fun B => (h1 B).2.2.2.2.2.2.2.2
  have hbdd : ∀ B : IntegralModel₂ O K, Bdd (B.Ψ Λ) := fun B => ⟨0, (h1 B).2.2.1⟩
  have hspO : ∀ {μ' : ModelModification Λ A} (o : μ'.Over μ) (x : μ'.B.M), o.r x ∈ μ.B.sp → x ∈ μ'.B.sp := by
    intro μ' o x hx
    have hRf : o.r ≫ μ.B.f = μ'.B.f := by rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]
    rw [← ((h4 μ'.B μ.B o.r o.d o.wd).2 hRf).2]; exact hx
  have hT0 : s₀.t.T = μ.B.sp := by rw [ht]; rfl
  have hT0' : s₀.t.T' = ∅ := by rw [ht]; rfl
  obtain ⟨μ'', a, p', hpw, hpp, -⟩ := hFib O K hl hL A A (covId A) μ₁ μ'
  let b' : μ''.Over μ₁ := overOfCover p' (by simpa [covId] using hpw) (hpp (universalPushforwardBaseChange_integral (Λ := Λ) (𝟙 A.M)))
  have hO := hOv O K hl hL ν A J Δ
  obtain ⟨-, -, -, -, hcompo, -, -⟩ := hO.1 μ' μ o
  obtain ⟨-, -, -, hrepa, -, hbija, -⟩ := hO.1 μ'' μ' a
  obtain ⟨-, -, -, -, hcomp1, -, -⟩ := hO.1 μ₁ μ o₁
  obtain ⟨-, -, -, hrepb, -, -, -⟩ := hO.1 μ'' μ₁ b'
  obtain ⟨o₂, ho₂r, ho₂⟩ := hcompo μ'' a
  obtain ⟨o₃, ho₃r, ho₃⟩ := hcomp1 μ'' b'
  have E2 : ∀ y, o.r (a.r y) = o₂.r y := fun y => by rw [ho₂r]; simp
  have E3 : ∀ y, o₁.r (b'.r y) = o₃.r y := fun y => by rw [ho₃r]; simp
  have E : ∀ y, o.r (a.r y) = o₁.r (b'.r y) := fun y => by
    rw [E2, E3]; exact hTop O K hl hL A μ'' μ o₂ o₃ y
  have hTa := hrepa T _ hT
  have hTb := hrepb T₁ _ hT₁
  have leV : (s₀.pre o.r).TruncationPieceLeOver (𝟙 _) ((s.pre o.r).wt (ClosedPair.cl T hT.1)) :=
    leS Δ S d μ μ' o.r o.w (hpt _) (hspO o) s s₀ hF hY hdeg hc hT _ _ (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h)
      (fun y h => by have h' : o.r y ∈ s₀.t.T := h; rwa [hT0] at h')
      (fun y h => by have h' : o.r y ∈ s₀.t.T' := h; rw [hT0'] at h'; exact h') (fun _ h => h)
  have leX : (s₀.pre o₁.r).TruncationPieceLeOver (𝟙 _) ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) :=
    leS Δ S d μ μ₁ o₁.r o₁.w (hpt _) (hspO o₁) s s₀ hF hY hdeg hc₀ hT₁ _ _ (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (fun _ h => h)
      (fun y h => by have h' : o₁.r y ∈ s₀.t.T := h; rwa [hT0] at h')
      (fun y h => by have h' : o₁.r y ∈ s₀.t.T' := h; rw [hT0'] at h'; exact h') (fun _ h => h)
  have leW : ((s₀.pre o.r).pre a.r).TruncationPieceLeOver (𝟙 _) (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) :=
    leS Δ S d μ μ'' o₂.r o₂.w (hpt _) (hspO o₂) s s₀ hF hY hdeg hc hTa _ _
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.F := h; rwa [E2] at h')
      (fun y h => by show o.r (a.r y) ∈ s.F; rwa [E2])
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.Y := h; rwa [E2] at h')
      (fun y h => by show o.r (a.r y) ∈ s.Y; rwa [E2])
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.t.T := h; rwa [hT0, E2] at h')
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.t.T' := h; rw [hT0'] at h'; exact h') (fun _ h => h)
  have leY : ((s₀.pre o.r).pre a.r).TruncationPieceLeOver (𝟙 _) (((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)).pre b'.r) :=
    leS Δ S d μ μ'' o₃.r o₃.w (hpt _) (hspO o₃) s s₀ hF hY hdeg hc₀ hTb _ _
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.F := h; rwa [E, E3] at h')
      (fun y h => by show o₁.r (b'.r y) ∈ s.F; rwa [E3])
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.Y := h; rwa [E, E3] at h')
      (fun y h => by show o₁.r (b'.r y) ∈ s.Y; rwa [E3])
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.t.T := h; rwa [hT0, E, E3] at h')
      (fun y h => by have h' : o.r (a.r y) ∈ s₀.t.T' := h; rw [hT0'] at h'; exact h') (fun _ h => h)
  have leZ : (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r).TruncationPieceLeOver (𝟙 _) (((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)).pre b'.r) := by
    refine le_id _ _ (fun y h => ?_) (fun y h _ => ?_) (fun y _ _ h => ?_) (fun y _ _ h => False.elim h)
    · have h' : o.r (a.r y) ∈ s.F := h; rw [E] at h'; exact h'
    · have h' : o.r (a.r y) ∈ s.Y := h; rw [E] at h'; exact h'
    · refine rep_mono μ'' (hpt _) hTa hTb (fun x hx j hj => ?_) h
      have : (c : ℝ) ≤ c₀ := by exact_mod_cast hcc
      have := hx j hj
      linarith
  have le2 : ((s₀.pre o.r).pre a.r).TruncationPieceLeOver o₂.r s₀ := pre_pre_le o.r a.r o₂.r E2 s₀
  have le3 : ((s₀.pre o.r).pre a.r).TruncationPieceLeOver o₃.r s₀ := pre_pre_le o.r a.r o₃.r (fun y => (E y).trans (E3 y)) s₀
  have le4 : ((s₀.pre o.r).pre a.r).TruncationPieceLeOver b'.r (s₀.pre o₁.r) := pre_pre_le_pre o.r a.r b'.r o₁.r E s₀
  have c1 : a.pul (s₀.pre o.r) ((s₀.pre o.r).pre a.r) b (o.pul s₀ (s₀.pre o.r) b z) =
      o₂.pul s₀ ((s₀.pre o.r).pre a.r) b z := by
    rw [ho₂ s₀ (s₀.pre o.r) ((s₀.pre o.r).pre a.r) (le_pre o.r s₀) (le_pre a.r _) b]; rfl
  have c2 := hPul O K hl hL A μ'' μ o₂ o₃ s₀ ((s₀.pre o.r).pre a.r) le2 le3 b
  have c3 : o₃.pul s₀ ((s₀.pre o.r).pre a.r) b z =
      b'.pul (s₀.pre o₁.r) ((s₀.pre o.r).pre a.r) b (o₁.pul s₀ (s₀.pre o₁.r) b z) := by
    rw [ho₃ s₀ (s₀.pre o₁.r) _ (le_pre o₁.r s₀) le4 b]; rfl
  rw [← hw] at c3
  have c4 := NaturalityComposition.nat_lo hPc b'.r (psi Λ b'.r b'.d b'.wd) (hbdd _) (hbdd _)
    (le_pre b'.r ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1))) le4 leX leY b w
  have c5 := NaturalityComposition.comp_lo hPc (hbdd μ''.B) leZ leW b
    ((TruncationPiece.lo (((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)).pre b'.r) ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1))
      (psi Λ b'.r b'.d b'.wd)).act w b)
  refine AnnihilationDescent.desc hPc a.r (psi Λ a.r a.d a.wd) (hbdd _) (hbdd _) leV leW b (hbija _ b).2 (hbija _ b).1 _
    ⟨(TruncationPiece.lo (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) (((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)).pre b'.r)
      (DerivedArrowOver.id _)).act ((TruncationPiece.lo (((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)).pre b'.r) ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1))
      (psi Λ b'.r b'.d b'.wd)).act w b) b, ?_⟩
  change (TruncationPiece.lo ((s₀.pre o.r).pre a.r) (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) (DerivedArrowOver.id _)).act _ b = _
  rw [c5, ← c4]
  change b'.pul (s₀.pre o₁.r) ((s₀.pre o.r).pre a.r) b (dgo Λ μ₁.B _ _ b w) = _
  rw [← c3, ← c2, ← c1]; rfl

end LimitSurjectivity₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace LimitInjectivity
open IntegralModel₂ MiddleDegreeVanishing RepresentativeMonotonicity CoverOverIdentity
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem le_wt {X Y : SmallScheme₂} (R : Y ⟶ X) (s : TruncationPiece X) {T : Set Y} (hT : IsClosed T) (hTs : ∀ y ∈ T, R y ∈ s.t.T) :
    ((s.pre R).wt (ClosedPair.cl T hT)).TruncationPieceLeOver R s :=
  fun y => ⟨id, fun hy _ => ⟨hy, hTs y, fun h => False.elim h⟩⟩

theorem pre_wt_pre_le {X Y Z : SmallScheme₂} (R : Y ⟶ X) (h : Z ⟶ Y) (k : Z ⟶ X) (e : ∀ z, R (h z) = k z) (s : TruncationPiece X) {T : Set Y}
    (hT : IsClosed T) (hTs : ∀ y ∈ T, R y ∈ s.t.T) : (((s.pre R).wt (ClosedPair.cl T hT)).pre h).TruncationPieceLeOver k s := by
  intro z
  refine ⟨fun hz => ?_, fun hy _ => ⟨?_, fun hz => ?_, fun hz => False.elim hz⟩⟩
  · show k z ∈ s.F; rw [← e]; exact hz
  · show k z ∈ s.Y; rw [← e]; exact hy
  · show k z ∈ s.t.T; rw [← e]; exact hTs _ hz

theorem inj (hMd : ModelProperties Λ l) (hOv : ModificationOverProperties Λ l) (hFib : FibCl2 Λ l) (hPul : ModificationPullbackUnique Λ l)
    (hTop : ModificationOverAgreeOnPoints Λ l) (hE : CohomologyLimitExistential Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
    (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M) (hCut : ∀ j ∈ S, μ.Cut Δ j (d j)) (hspc : μ.B.spᶜ ⊆ s₀.Y)
    (hF : s₀.F = s.F) (hY : s₀.Y ≤ s.Y) (ht : s₀.t = spP μ.B)
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) (b : ℤ) (c₁ : ℚ) (hc₁ : 0 < c₁)
    (hs' : s.t.T' = ∅) (hs : μ.Rep s.t.T {y | ∀ j ∈ S, (d j : ℝ) - c₁ < Δ.deg j y})
    (x : HS Λ μ.B s b) (hx : dgo Λ μ.B s s₀ b x = 0) :
    ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (c : ℚ) (T : Set μ'.B.M)
      (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y}), 0 < c → c ≤ c₀ →
      o.pul s ((s.pre o.r).wt (ClosedPair.cl T hT.1)) b x = 0 := by
  obtain ⟨μ₁, o₁, c₀, T₁, hT₁, hc₀, hc₀₁, hk⟩ :=
    (hE O K hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg b).2 c₁ hc₁ hs' hs x hx
  refine ⟨c₀, hc₀, fun μ' o c T hT hc hcc => ?_⟩
  obtain ⟨h1, -⟩ := hMd O K hl hL
  have hpt : ∀ (B : IntegralModel₂ O K) (T : Set B.M), IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T :=
    fun B => (h1 B).2.2.2.2.2.2.2.2
  have hcc' : (c : ℝ) ≤ c₀ := by exact_mod_cast hcc
  have hc01 : (c₀ : ℝ) ≤ c₁ := by exact_mod_cast hc₀₁
  obtain ⟨μ'', a, p', hpw, hpp, -⟩ := hFib O K hl hL A A (covId A) μ₁ μ'
  let b' : μ''.Over μ₁ := overOfCover p' (by simpa [covId] using hpw) (hpp (universalPushforwardBaseChange_integral (Λ := Λ) (𝟙 A.M)))
  have hO := hOv O K hl hL ν A J Δ
  obtain ⟨-, -, -, hrepo, hcompo, -, -⟩ := hO.1 μ' μ o
  obtain ⟨-, -, -, hrepa, -, hbija, -⟩ := hO.1 μ'' μ' a
  obtain ⟨-, -, -, hrep1, hcomp1, -, -⟩ := hO.1 μ₁ μ o₁
  obtain ⟨-, -, -, hrepb, -, -, -⟩ := hO.1 μ'' μ₁ b'
  obtain ⟨o₂, ho₂r, ho₂⟩ := hcompo μ'' a
  obtain ⟨o₃, ho₃r, ho₃⟩ := hcomp1 μ'' b'
  have E2 : ∀ y, o.r (a.r y) = o₂.r y := fun y => by rw [ho₂r]; simp
  have E3 : ∀ y, o₁.r (b'.r y) = o₃.r y := fun y => by rw [ho₃r]; simp
  have E : ∀ y, o.r (a.r y) = o₁.r (b'.r y) := fun y => by
    rw [E2, E3]; exact hTop O K hl hL A μ'' μ o₂ o₃ y
  have hTa := hrepa T _ hT
  have hTb := hrepb T₁ _ hT₁
  have hTo : ∀ y ∈ T, o.r y ∈ s.t.T := fun y hy =>
    rep_mono μ' (hpt _) hT (hrepo _ _ hs) (fun z hz j hj => by have := hz j hj; linarith) hy
  have hT1 : ∀ y ∈ T₁, o₁.r y ∈ s.t.T := fun y hy =>
    rep_mono μ₁ (hpt _) hT₁ (hrep1 _ _ hs) (fun z hz j hj => by have := hz j hj; linarith) hy
  have leA := le_wt o.r s hT.1 hTo
  have le1 := le_wt o₁.r s hT₁.1 hT1
  have le2 := pre_wt_pre_le o.r a.r o₂.r E2 s hT.1 hTo
  have le3 := pre_wt_pre_le o.r a.r o₃.r (fun y => (E y).trans (E3 y)) s hT.1 hTo
  have le4 : (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r).TruncationPieceLeOver b'.r ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) := by
    intro y
    refine ⟨fun h => ?_, fun hy _ => ⟨?_, fun h => ?_, fun h => False.elim h⟩⟩
    · show o₁.r (b'.r y) ∈ s.F; rw [← E]; exact h
    · show o₁.r (b'.r y) ∈ s.Y; rw [← E]; exact hy
    · exact rep_mono μ'' (hpt _) hTa hTb (fun z hz j hj => by have := hz j hj; linarith) h
  apply (hbija _ b).1
  rw [map_zero]
  have c1 : a.pul ((s.pre o.r).wt (ClosedPair.cl T hT.1)) (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) b
      (o.pul s ((s.pre o.r).wt (ClosedPair.cl T hT.1)) b x) = o₂.pul s (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) b x := by
    rw [ho₂ s _ _ leA (le_pre a.r _) b]; rfl
  have c2 := hPul O K hl hL A μ'' μ o₂ o₃ s (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) le2 le3 b
  have c3 : o₃.pul s (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) b x =
      b'.pul ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) (((s.pre o.r).wt (ClosedPair.cl T hT.1)).pre a.r) b
        (o₁.pul s ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) b x) := by
    rw [ho₃ s _ _ le1 le4 b]; rfl
  rw [c1, c2, c3, hk, map_zero]

end LimitInjectivity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem modificationLimitVanishing_of_cohomologyLimitExistential (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hOv : ModificationOverProperties Λ l) (hFib : FibCl2 Λ l) (hPul : ModificationPullbackUnique Λ l)
    (hTop : ModificationOverAgreeOnPoints Λ l) (hE : CohomologyLimitExistential Λ l) : ModificationLimitVanishing Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg b
  exact ⟨fun z => LimitSurjectivity₂.surj hPc hMd hOv hFib hPul hTop hE hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg b z,
    fun c₁ hc₁ hs' hs x hx => LimitInjectivity.inj hMd hOv hFib hPul hTop hE hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg
      b c₁ hc₁ hs' hs x hx⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

structure ModificationTower (ν : TraitValuation O) {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (μ : ModelModification Λ A) where
  μs : ℕ → ModelModification Λ A
  os : ∀ m, (μs m).Over μ
  st : ∀ m m', m ≤ m' → (μs m').Over (μs m)
  st_r : ∀ m m' (h : m ≤ m'), (st m m' h).r ≫ (os m).r = (os m').r
  st_comp : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), (st m' m'' h').r ≫ (st m m' h).r = (st m m'' (h.trans h')).r
  cs : ℕ → ℚ
  pos : ∀ m, 0 < cs m
  anti : Antitone cs
  lim : ∀ ε : ℚ, 0 < ε → ∃ m, cs m < ε
  Ts : ∀ m, Set (μs m).B.M
  rep : ∀ m, (μs m).Rep (Ts m) {y | ∀ j ∈ S, (d j : ℝ) - cs m < Δ.deg j y}
  flat : ∀ m, Flat (μs m).B.f
  cut : ∀ m, ∀ j ∈ S, 0 ≤ d j - cs m → (μs m).Cut Δ j (d j - cs m)
  univ : ∀ m (T : SmallScheme₂) (q : T ⟶ μ.B.M), Flat (q ≫ μ.B.f) →
    (∀ m' ≤ m, ∀ j ∈ S, 0 ≤ d j - cs m' → DegreeFunctionLocallyComparable ν Δ (q ≫ μ.a) j (d j - cs m')) →
    ∃! q' : T ⟶ (μs m).B.M, q' ≫ (os m).r = q

namespace ModificationTower
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ)
def P (s : TruncationPiece μ.B.M) (m : ℕ) : TruncationPiece (tw.μs m).B.M := (s.pre (tw.os m).r).wt (ClosedPair.cl (tw.Ts m) (tw.rep m).1)
def W (s : TruncationPiece μ.B.M) (m : ℕ) : D Λ μ.B.M := chosenDerivedPush (tw.os m).r ((tw.P s m).ob ((tw.μs m).B.Ψ Λ))
def φ (s : TruncationPiece μ.B.M) (m : ℕ) : DerivedArrowOver (tw.os m).r 0 ((tw.P s m).ob ((tw.μs m).B.Ψ Λ)) (tw.W s m) := derivedPushArrow _ _
def β (s s₀ : TruncationPiece μ.B.M) (m : ℕ) : DerivedArrowOver (𝟙 μ.B.M) 0 (s₀.ob (μ.B.Ψ Λ)) (tw.W s m) :=
  Classical.epsilon fun β => (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp β
    (tw.os m).r 0 = (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0
def ρ (s : TruncationPiece μ.B.M) (m m' : ℕ) (h : m ≤ m') : DerivedArrowOver (𝟙 μ.B.M) 0 (tw.W s m') (tw.W s m) :=
  Classical.epsilon fun ρ => (tw.φ s m').comp ρ (tw.os m').r 0 =
    (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
      (tw.os m').r 0 (tw.st_r m m' h)
end ModificationTower
end
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def StalkColimitOfSystem : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ (tw : ModificationTower ν Δ S d μ) (x : GPt μ.B.M),
  IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) x.x
def TwEx : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A), (∀ j ∈ S, μ.Cut Δ j (d j)) → ∀ c : ℚ, 0 < c → ∃ tw : ModificationTower ν Δ S d μ, tw.cs 0 ≤ c
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OverAsModification
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem psi_comp (hMd4 : ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
      (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w)
    {A'' A' A : IntegralModel₂ O K} (hpush : (A''.φΨ Λ).IsPush) (a' : A''.M ⟶ A'.M) (d' : A''.G ⟶ A'.G)
    (w' : d' ≫ A'.g = A''.g ≫ a') (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a) (gg : A''.M ⟶ A.M)
    (hg : a' ≫ a = gg) (dd : A''.G ⟶ A.G) (ww : dd ≫ A.g = A''.g ≫ gg) (hd : d' ≫ d = dd) :
    (psi Λ a' d' w').ce ≫ (psi Λ a d w).ce = (psi Λ gg dd ww).ce := by
  have e1 := congrArg DerivedArrowOver.ce (hMd4 _ _ a' d' w')
  have e2 := congrArg DerivedArrowOver.ce (hMd4 _ _ a d w)
  have e3 := congrArg DerivedArrowOver.ce (hMd4 _ _ gg dd ww)
  simp only [DerivedArrowOver.comp_ce] at e1 e2 e3
  have : (psi Λ a' d' w').comp (psi Λ a d w) gg 0 hg = psi Λ gg dd ww := by
    apply hpush.cancel
    rw [DerivedArrowOver.comp_ce, ← Category.assoc, e1, Category.assoc, e2, ← Category.assoc, DerivedArrowOver.ce_u_comp_eq _ _ hd, e3]
  rw [← this, DerivedArrowOver.comp_ce]

theorem d_eq {A' A : IntegralModel₂ O K} {r : A'.M ⟶ A.M} {d₁ d₂ : A'.G ⟶ A.G} (w₁ : d₁ ≫ A.g = A'.g ≫ r)
    (w₂ : d₂ ≫ A.g = A'.g ≫ r) : d₁ = d₂ := by
  have := EtaleBaseChangeModel.g_open A
  exact (cancel_mono A.g).1 (w₁.trans w₂.symm)

def overAsModification₂ {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (hpr : IsProper o.r) (hiso : IsIso o.d) : ModelModification Λ μ.B where
  B := μ'.B
  a := o.r
  ov := by rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]
  pr := hpr
  pbc := o.pbc
  d := o.d
  w := o.wd
  iso := hiso

theorem pre_le_pre_of_factor {X Y Z : SmallScheme₂} (g : Y ⟶ X) (g' : Z ⟶ X) (k : Y ⟶ Z) (e : ∀ y, g' (k y) = g y) (s : TruncationPiece X) :
    (s.pre g).TruncationPieceLeOver k (s.pre g') := by
  intro y
  refine ⟨fun hz => ?_, fun hy _ => ⟨?_, fun hz => ?_, fun hz => ?_⟩⟩
  · show g' (k y) ∈ s.F; rw [e]; exact hz
  · show g' (k y) ∈ s.Y; rw [e]; exact hy
  · show g' (k y) ∈ s.t.T; rw [e]; exact hz
  · show g' (k y) ∈ s.t.T'; rw [e]; exact hz

end OverAsModification
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace DirectSystemTransitionMaps
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}

theorem β_spec (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M) (m : ℕ)
    (hπ : (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).IsPush) :
    (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp (tw.β s s₀ m) (tw.os m).r 0 =
      (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0 := by
  obtain ⟨ψ, hψ⟩ := (hπ.bij (𝟙 _) (tw.os m).r (by simp) 0 0 (by simp) (tw.W s m)).2
    ((TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0)
  exact Classical.epsilon_spec (p := fun β => (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀
    (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp β (tw.os m).r 0 =
      (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).comp (tw.φ s m) (tw.os m).r 0) ⟨ψ, hψ⟩

theorem ρ_spec (tw : ModificationTower ν Δ S d μ) (s : TruncationPiece μ.B.M) (m m' : ℕ) (h : m ≤ m') (hφ : (tw.φ s m').IsPush) :
    (tw.φ s m').comp (tw.ρ s m m' h) (tw.os m').r 0 =
    (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
      (tw.os m').r 0 (tw.st_r m m' h) := by
  obtain ⟨ψ, hψ⟩ := (hφ.bij (𝟙 _) (tw.os m').r (by simp) 0 0 (by simp) (tw.W s m)).2
    ((TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
      (tw.os m').r 0 (tw.st_r m m' h))
  exact Classical.epsilon_spec (p := fun ρ => (tw.φ s m').comp ρ (tw.os m').r 0 =
    (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (tw.φ s m)
      (tw.os m').r 0 (tw.st_r m m' h)) ⟨ψ, hψ⟩

theorem hβ (hPc : PieceCalculus Λ) (tw : ModificationTower ν Δ S d μ) (s s₀ : TruncationPiece μ.B.M)
    (hπ : ∀ m, (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).IsPush)
    (hφ : ∀ m, (tw.φ s m).IsPush) (hb0 : Bdd (μ.B.Ψ Λ)) (hb : ∀ m, Bdd ((tw.μs m).B.Ψ Λ))
    (L1 : ∀ m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m))
    (L2 : ∀ m, (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m))
    (hpc : ∀ m m' (h : m ≤ m'), (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd).comp
      (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd) (tw.os m').r 0 (tw.st_r m m' h) =
      psi Λ (tw.os m').r (tw.os m').d (tw.os m').wd)
    (m m' : ℕ) (h : m ≤ m') : (tw.β s s₀ m').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.β s s₀ m := by
  have L3 : (s₀.pre (tw.os m').r).TruncationPieceLeOver (tw.st m m' h).r (s₀.pre (tw.os m).r) :=
    OverAsModification.pre_le_pre_of_factor _ _ _ (fun y => by rw [← tw.st_r m m' h]; simp) s₀
  apply (hπ m').cancel
  have B' := congrArg DerivedArrowOver.ce (β_spec tw s s₀ m' (hπ m'))
  have B := congrArg DerivedArrowOver.ce (β_spec tw s s₀ m (hπ m))
  have R := congrArg DerivedArrowOver.ce (ρ_spec tw s m m' h (hφ m'))
  simp only [DerivedArrowOver.comp_ce] at B' B R
  have P := hPc.comp (tw.os m').r (tw.st_r m m' h) (add_zero 0)
    (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)
    L3 (RepresentativeMonotonicity.le_pre _ s₀) (hb m') (hb m) hb0
  rw [hpc m m' h] at P
  have P' := congrArg DerivedArrowOver.ce P
  rw [DerivedArrowOver.comp_ce] at P'
  have E1 := hPc.comp (tw.st m m' h).r (Category.id_comp _) (add_zero 0) (DerivedArrowOver.id _)
    (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (L2 m') (L1 m m' h) (hb m') (hb m') (hb m)
  rw [DerivedArrowOver.id_comp] at E1
  have E1' := congrArg DerivedArrowOver.ce E1
  rw [DerivedArrowOver.comp_ce] at E1'
  have E2 := hPc.comp (tw.st m m' h).r (Category.comp_id _) (add_zero 0)
    (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (DerivedArrowOver.id _) L3 (L2 m) (hb m') (hb m) (hb m)
  rw [DerivedArrowOver.comp_id] at E2
  have E2' := congrArg DerivedArrowOver.ce E2
  rw [DerivedArrowOver.comp_ce] at E2'
  rw [DerivedArrowOver.comp_ce, reassoc_of% B', R, reassoc_of% E1', ← P', Category.assoc, B, reassoc_of% E2']

theorem hρ (hPc : PieceCalculus Λ) (tw : ModificationTower ν Δ S d μ) (s : TruncationPiece μ.B.M)
    (hφ : ∀ m, (tw.φ s m).IsPush) (hb : ∀ m, Bdd ((tw.μs m).B.Ψ Λ))
    (L1 : ∀ m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m))
    (hpc2 : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''),
      (psi Λ (tw.st m' m'' h').r (tw.st m' m'' h').d (tw.st m' m'' h').wd).comp
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (tw.st m m'' (h.trans h')).r 0
        (tw.st_comp m m' m'' h h') =
      psi Λ (tw.st m m'' (h.trans h')).r (tw.st m m'' (h.trans h')).d (tw.st m m'' (h.trans h')).wd)
    (m m' m'' : ℕ) (h : m ≤ m') (h' : m' ≤ m'') :
    (tw.ρ s m' m'' h').comp (tw.ρ s m m' h) (𝟙 _) 0 = tw.ρ s m m'' (Nat.le_trans h h') := by
  apply (hφ m'').cancel
  have R1 := congrArg DerivedArrowOver.ce (ρ_spec tw s m' m'' h' (hφ m''))
  have R2 := congrArg DerivedArrowOver.ce (ρ_spec tw s m m' h (hφ m'))
  have R3 := congrArg DerivedArrowOver.ce (ρ_spec tw s m m'' (Nat.le_trans h h') (hφ m''))
  simp only [DerivedArrowOver.comp_ce] at R1 R2 R3
  have E := hPc.comp (tw.st m m'' (h.trans h')).r (tw.st_comp m m' m'' h h') (add_zero 0)
    (psi Λ (tw.st m' m'' h').r (tw.st m' m'' h').d (tw.st m' m'' h').wd)
    (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (L1 m' m'' h') (L1 m m' h) (hb m'') (hb m') (hb m)
  rw [hpc2 m m' m'' h h'] at E
  have E' := congrArg DerivedArrowOver.ce E
  rw [DerivedArrowOver.comp_ce] at E'
  rw [DerivedArrowOver.comp_ce, reassoc_of% R1, R2, reassoc_of% E', R3]

end DirectSystemTransitionMaps
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing RepresentativeMonotonicity CoverOverIdentity
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem cohomologyLimitExistential_of (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hOv : ModificationOverProperties Λ l) (hPul : ModificationPullbackUnique Λ l) (hStk : StalkwiseColimitIsGlobal Λ)
    (hS : StalkColimitOfSystem Λ l) (hTw : TwEx Λ l) : CohomologyLimitExistential Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg b
  obtain ⟨h1, -, h3, h4, -⟩ := hMd O K hl hL
  have hpt : ∀ (B : IntegralModel₂ O K) (T : Set B.M), IsLocallyClosed T → T ⊆ B.sp → T.Nonempty → ∃ y : B.Pt, y.red.pt ∈ T :=
    fun B => (h1 B).2.2.2.2.2.2.2.2
  have hge : ∀ B : IntegralModel₂ O K, (B.Ψ Λ).IsGE 0 := fun B => (h1 B).2.2.1
  have hbdd : ∀ B : IntegralModel₂ O K, Bdd (B.Ψ Λ) := fun B => ⟨0, hge B⟩
  have hφΨ : ∀ B : IntegralModel₂ O K, (B.φΨ Λ).IsPush := fun B => (h1 B).2.2.2.1
  have hMd4 : ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
      (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w :=
    fun A' A a d w => (h4 A' A a d w).1
  have hspO : ∀ {μ' : ModelModification Λ A} (o : μ'.Over μ) (x : μ'.B.M), o.r x ∈ μ.B.sp → x ∈ μ'.B.sp := by
    intro μ' o x hx
    have hRf : o.r ≫ μ.B.f = μ'.B.f := by rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]
    rw [← ((h4 μ'.B μ.B o.r o.d o.wd).2 hRf).2]; exact hx
  have hO := hOv O K hl hL ν A J Δ
  have hprO : ∀ {μ' μ₀ : ModelModification Λ A} (o : μ'.Over μ₀), (psi Λ o.r o.d o.wd).IsPush := fun o => by
    obtain ⟨hpr, hiso, -⟩ := hO.1 _ _ o
    exact (h3 _ (OverAsModification.overAsModification₂ o hpr hiso)).2.2
  have hT0 : s₀.t.T = μ.B.sp := by rw [ht]; rfl
  have hT0' : s₀.t.T' = ∅ := by rw [ht]; rfl
  have hπ : ∀ (tw : ModificationTower ν Δ S d μ) m,
      (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).IsPush :=
    fun tw m => hPc.push s₀ _ (tw.os m).pbc (hbdd _) (hprO _)
  have hbP : ∀ (tw : ModificationTower ν Δ S d μ) m, ((tw.P s m).ob ((tw.μs m).B.Ψ Λ)).IsGE 0 :=
    fun tw m => (hPc.bdd (tw.P s m) 0 (hge _)).1
  have hφ : ∀ (tw : ModificationTower ν Δ S d μ) m, (tw.φ s m).IsPush := fun tw m => derivedPushArrow_push _ ⟨0, hbP tw m⟩
  have hgeW : ∀ (tw : ModificationTower ν Δ S d μ) m, (tw.W s m).IsGE 0 := fun tw m => by
    have := hbP tw m; exact push_isGE (hφ tw m) 0
  have L1 : ∀ (tw : ModificationTower ν Δ S d μ) m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m) := by
    intro tw m m' h y
    have Er : (tw.os m).r ((tw.st m m' h).r y) = (tw.os m').r y := by rw [← tw.st_r m m' h]; simp
    have hcm : (tw.cs m' : ℝ) ≤ tw.cs m := by exact_mod_cast tw.anti h
    refine ⟨fun hz => ?_, fun hy _ => ⟨?_, fun hz => ?_, fun hz => False.elim hz⟩⟩
    · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.F; rw [Er]; exact hz
    · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.Y; rw [Er]; exact hy
    · exact rep_mono (tw.μs m') (hpt _) (tw.rep m') ((hO.1 _ _ (tw.st m m' h)).2.2.2.1 _ _ (tw.rep m))
        (fun z hz j hj => by have := hz j hj; linarith) hz
  have L2 : ∀ (tw : ModificationTower ν Δ S d μ) m, (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m) := fun tw m =>
    leS Δ S d μ (tw.μs m) (tw.os m).r (tw.os m).w (hpt _) (hspO (tw.os m)) s s₀ hF hY hdeg (tw.pos m) (tw.rep m) _ _
      (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun y h => by have h' : (tw.os m).r y ∈ s₀.t.T := h; rwa [hT0] at h')
      (fun y h => by have h' : (tw.os m).r y ∈ s₀.t.T' := h; rw [hT0'] at h'; exact h') (fun _ h => h)
  have hpc : ∀ (tw : ModificationTower ν Δ S d μ) m m' (h : m ≤ m'),
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd).comp
        (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd) (tw.os m').r 0 (tw.st_r m m' h) =
      psi Λ (tw.os m').r (tw.os m').d (tw.os m').wd := by
    intro tw m m' h
    apply DerivedArrowOver.eq_of_ce_eq
    rw [DerivedArrowOver.comp_ce]
    refine OverAsModification.psi_comp hMd4 (hφΨ _) _ _ _ _ _ _ _ (tw.st_r m m' h) _ _ (OverAsModification.d_eq ?_ (tw.os m').wd)
    rw [Category.assoc, (tw.os m).wd, ← Category.assoc, (tw.st m m' h).wd, Category.assoc, tw.st_r m m' h]
  have hpc2 : ∀ (tw : ModificationTower ν Δ S d μ) m m' m'' (h : m ≤ m') (h' : m' ≤ m''),
      (psi Λ (tw.st m' m'' h').r (tw.st m' m'' h').d (tw.st m' m'' h').wd).comp
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) (tw.st m m'' (h.trans h')).r 0
        (tw.st_comp m m' m'' h h') =
      psi Λ (tw.st m m'' (h.trans h')).r (tw.st m m'' (h.trans h')).d (tw.st m m'' (h.trans h')).wd := by
    intro tw m m' m'' h h'
    apply DerivedArrowOver.eq_of_ce_eq
    rw [DerivedArrowOver.comp_ce]
    refine OverAsModification.psi_comp hMd4 (hφΨ _) _ _ _ _ _ _ _ (tw.st_comp m m' m'' h h') _ _
      (OverAsModification.d_eq ?_ (tw.st m m'' (h.trans h')).wd)
    rw [Category.assoc, (tw.st m m' h).wd, ← Category.assoc, (tw.st m' m'' h').wd, Category.assoc,
      tw.st_comp m m' m'' h h']
  have eβ := fun tw => DirectSystemTransitionMaps.hβ hPc tw s s₀ (hπ tw) (hφ tw) (hbdd _) (fun _ => hbdd _) (L1 tw) (L2 tw) (hpc tw)
  have eρ := fun tw => DirectSystemTransitionMaps.hρ hPc tw s (hφ tw) (fun _ => hbdd _) (L1 tw) (hpc2 tw)
  have hCI : ∀ (tw : ModificationTower ν Δ S d μ) n,
      (⟨tw.W s, s₀.ob (μ.B.Ψ Λ), tw.ρ s, tw.β s s₀, eβ tw, eρ tw⟩ : AbelianDirectSystem.DerivedDirectSystem Λ μ.B.M).IsColimitInDegree n := by
    intro tw n
    have hat := hStk (X := μ.B.M) (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) 0 (hgeW tw)
      (hPc.bdd s₀ 0 (hge _)).1 (eβ tw) (eρ tw) (fun x => hS O K hl hL ν A J Δ S d μ s s₀ hCut hspc hF hY ht hdeg tw x)
    exact ((AbelianDirectSystem.idM _).ci_iff (fun _ => DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) n n (zero_add n)).2
      ((AbelianDirectSystem.isCohomologyColimitAt_iff _ (𝟙 _)).1 hat n)
  refine ⟨fun z => ?_, fun c₁ hc₁ hs' hs x hx => ?_⟩
  · obtain ⟨tw, -⟩ := hTw O K hl hL ν A J Δ S d μ hCut 1 one_pos
    obtain ⟨m, y, hy⟩ := (hCI tw b).1 z
    change EtaleHypercohomology (tw.W s m) b at y
    refine ⟨tw.μs m, tw.os m, tw.cs m, tw.Ts m, tw.rep m, tw.pos m, (tw.φ s m).act y b, ?_⟩
    rw [← hy]
    change (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id _)).act ((tw.φ s m).act y b) b =
      (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).act
        ((tw.β s s₀ m).comp y (𝟙 _) b) b
    rw [← DerivedArrowOver.act_id_map (tw.β s s₀ m) y (zero_add b),
      DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0),
      DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0),
      DirectSystemTransitionMaps.β_spec tw s s₀ m (hπ tw m)]
  · obtain ⟨tw, htw⟩ := hTw O K hl hL ν A J Δ S d μ hCut c₁ hc₁
    have hc0 : ∀ m, (tw.cs m : ℝ) ≤ c₁ := fun m => by
      have := tw.anti (Nat.zero_le m); exact_mod_cast this.trans htw
    have hTo : ∀ m, ∀ y ∈ tw.Ts m, (tw.os m).r y ∈ s.t.T := fun m y hy =>
      rep_mono (tw.μs m) (hpt _) (tw.rep m) ((hO.1 _ _ (tw.os m)).2.2.2.1 _ _ hs)
        (fun z hz j hj => by have := hz j hj; have := hc0 m; linarith) hy
    have leP : ∀ m, (tw.P s m).TruncationPieceLeOver (tw.os m).r s := fun m => LimitInjectivity.le_wt _ s (tw.rep m).1 (hTo m)
    have leS0 : s₀.TruncationPieceLeOver (𝟙 _) s :=
      leS Δ S d μ μ (𝟙 _) (Category.id_comp _) (hpt _) (fun _ h => h) s s₀ hF hY hdeg hc₁ hs _ _
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun y h => by rw [← hT0]; exact h)
        (fun y h => by rw [hT0'] at h; exact h) (fun _ h => h)
    obtain ⟨y₀, hy₀⟩ := ((hφ tw 0).acyc b b (zero_add b)).2
      ((TruncationPiece.lo (tw.P s 0) s (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd)).act x b)
    have hy₀' : (tw.φ s 0).act y₀ b =
        (TruncationPiece.lo (tw.P s 0) s (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd)).act x b := hy₀
    have hβ0 : (tw.β s s₀ 0).comp y₀ (𝟙 _) b = 0 := by
      apply ((hπ tw 0).acyc b b (zero_add b)).1
      change (TruncationPiece.lo (s₀.pre (tw.os 0).r) s₀ (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd)).act
        ((tw.β s s₀ 0).comp y₀ (𝟙 _) b) b =
        (TruncationPiece.lo (s₀.pre (tw.os 0).r) s₀ (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd)).act 0 b
      rw [← DerivedArrowOver.act_id_map (tw.β s s₀ 0) y₀ (zero_add b),
        DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0),
        DirectSystemTransitionMaps.β_spec tw s s₀ 0 (hπ tw 0),
        ← DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (zero_add b) (zero_add b) (add_zero 0)]
      change (TruncationPiece.lo (s₀.pre (tw.os 0).r) (tw.P s 0) (DerivedArrowOver.id _)).act ((tw.φ s 0).act y₀ b) b = _
      rw [hy₀', ← NaturalityComposition.nat_lo hPc (tw.os 0).r (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd) (hbdd _) (hbdd _)
        (leP 0) (le_pre _ s₀) leS0 (L2 tw 0) b x]
      have hx' : (TruncationPiece.lo s₀ s (DerivedArrowOver.id (μ.B.Ψ Λ))).act x b = 0 := hx
      rw [hx']
    obtain ⟨m', hm', hρ0⟩ := (hCI tw b).2 0 y₀ hβ0
    have hρ0' : (tw.ρ s 0 m' hm').comp y₀ (𝟙 _) b = 0 := hρ0
    refine ⟨tw.μs m', tw.os m', tw.cs m', tw.Ts m', tw.rep m', tw.pos m', (tw.anti (Nat.zero_le m')).trans htw, ?_⟩
    obtain ⟨o'', ho''r, ho''⟩ := (hO.1 _ _ (tw.os 0)).2.2.2.2.1 (tw.μs m') (tw.st 0 m' hm')
    have leP'' : (tw.P s m').TruncationPieceLeOver o''.r s := by rw [ho''r, tw.st_r]; exact leP m'
    have e1 := hPul O K hl hL A (tw.μs m') μ o'' (tw.os m') s (tw.P s m') leP'' (leP m') b
    change (tw.os m').pul s (tw.P s m') b x = 0
    rw [← e1, ho'' s (tw.P s 0) (tw.P s m') (leP 0) (L1 tw 0 m' hm') b, LinearMap.comp_apply]
    change (TruncationPiece.lo (tw.P s m') (tw.P s 0) (psi Λ (tw.st 0 m' hm').r (tw.st 0 m' hm').d (tw.st 0 m' hm').wd)).act
      ((TruncationPiece.lo (tw.P s 0) s (psi Λ (tw.os 0).r (tw.os 0).d (tw.os 0).wd)).act x b) b = 0
    rw [← hy₀', DerivedArrowOver.act_act _ _ _ (tw.st_r 0 m' hm') (zero_add b) (zero_add b) (add_zero 0),
      ← DirectSystemTransitionMaps.ρ_spec tw s 0 m' hm' (hφ tw m'),
      ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add b) (zero_add b) (add_zero 0),
      DerivedArrowOver.act_id_map _ _ (zero_add b), hρ0']
    exact DerivedArrowOver.act_zero _ _
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem modificationLimitVanishing_of_stalks (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hOv : ModificationOverProperties Λ l) (hFib : FibCl2 Λ l) (hPul : ModificationPullbackUnique Λ l)
    (hTop : ModificationOverAgreeOnPoints Λ l) (hStk : StalkwiseColimitIsGlobal Λ) (hS : StalkColimitOfSystem Λ l) (hTw : TwEx Λ l) : ModificationLimitVanishing Λ l :=
  modificationLimitVanishing_of_cohomologyLimitExistential hPc hMd hOv hFib hPul hTop (cohomologyLimitExistential_of hPc hMd hOv hPul hStk hS hTw)

end NearbyCycles
end
end

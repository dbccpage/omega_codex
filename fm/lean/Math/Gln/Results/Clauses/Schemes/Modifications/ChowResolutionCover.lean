import Gln.Results.Clauses.Schemes.Modifications.Steps
import Gln.Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.SchemeModifications

namespace Cover

theorem isIntegral_image {X P : Scheme.{0}} (g : X ⟶ P) [QuasiCompact g] [IsIntegral X] : IsIntegral g.image := by
  have := GoodModelAlmostAllPrimes.dominant_toImage g
  have := IsSchemeTheoreticallyDominant.isReduced g.toImage
  have irr := ((IrreducibleSpace.isIrreducible_univ X).image _ g.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, g.toImage.denseRange.closure_eq] at irr
  have : IrreducibleSpace g.image := (irreducibleSpace_def _).mpr irr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem isIso_pullback {X Y Z : Scheme.{0}} (σ : Y ⟶ Z) (t : X ⟶ Z) (V : Z.Opens) [IsIso (σ ∣_ V)] :
    IsIso (pullback.snd σ t ∣_ t ⁻¹ᵁ V) := by
  have a := (isPullback_morphismRestrict (pullback.snd σ t) (t ⁻¹ᵁ V)).paste_vert (IsPullback.of_hasPullback σ t).flip
  have c : IsPullback (𝟙 _) (t ∣_ V ≫ inv (σ ∣_ V)) (t ∣_ V) (σ ∣_ V) := .of_horiz_isIso ⟨by simp⟩
  have b := c.paste_vert (isPullback_morphismRestrict σ V)
  rw [morphismRestrict_ι] at b
  rw [← IsPullback.isoIsPullback_hom_fst _ _ a b]
  infer_instance

theorem isIso_of_le {X Y : Scheme.{0}} (π : Y ⟶ X) {U V : X.Opens} (le : U ≤ V) [IsIso (π ∣_ V)] : IsIso (π ∣_ U) := by
  have s := isPullback_morphismRestrict π U
  rw [← X.homOfLE_ι le] at s
  exact (IsPullback.of_bot' s (isPullback_morphismRestrict π V)).isIso_fst_of_isIso

theorem surjective {Y Z : Scheme.{0}} [IsIntegral Z] (σ : Y ⟶ Z) [IsProper σ] (V : Z.Opens) (ne : (V : Set Z).Nonempty) [IsIso (σ ∣_ V)] :
    Surjective σ := by
  have : IsDominant V.ι := ⟨by
    rw [DenseRange, V.range_ι]
    exact V.2.dense ne⟩
  have : IsDominant ((σ ⁻¹ᵁ V).ι ≫ σ) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have : IsDominant σ := .of_comp (σ ⁻¹ᵁ V).ι σ
  exact surjective_of_isDominant_of_isClosed_range _ σ.isClosedMap.isClosed_range

theorem exists_open {X Y : Scheme.{0}} (ρ : Y ⟶ X) (U : X.Opens) [IsIso (ρ ∣_ U)] (V : Y.Opens) (y : Y) (hU : y ∈ ρ ⁻¹ᵁ U) (hV : y ∈ V) :
    ∃ W : X.Opens, (W : Set X).Nonempty ∧ W ≤ U ∧ ρ ⁻¹ᵁ W ≤ V := by
  have key (z : (ρ ⁻¹ᵁ U).toScheme) : (ρ ∣_ U ≫ U.ι) z = ρ z.1 := by
    rw [morphismRestrict_ι]
    rfl
  have le : (ρ ∣_ U ≫ U.ι) ''ᵁ ((ρ ⁻¹ᵁ U).ι ⁻¹ᵁ V) ≤ U := by
    rintro _ ⟨z, -, rfl⟩
    exact (key z).symm ▸ z.2
  refine ⟨(ρ ∣_ U ≫ U.ι) ''ᵁ ((ρ ⁻¹ᵁ U).ι ⁻¹ᵁ V), ⟨_, ⟨y, hU⟩, hV, rfl⟩, le, fun x hx => ?_⟩
  have m : x ∈ ρ ⁻¹ᵁ U := le hx
  obtain ⟨z, hz, e⟩ := hx
  obtain rfl : z = ⟨x, m⟩ := (ρ ∣_ U ≫ U.ι).isOpenEmbedding.injective (e.trans (key ⟨x, m⟩).symm)
  exact hz

end Cover

theorem st_cover (chow : FlatteningTheory.HeadChowNoeth.{0}) (res : St_Resolution) : St_cover := fun κ _ _ X f _ _ _ _ => by
  obtain ⟨X', ρ, ⟨-, _, _, ⟨n, i, _, hi⟩, -⟩, ⟨U, -, dense, _⟩, -, -, int⟩ := chow _ X f
  have := int inferInstance
  obtain ⟨e, he⟩ := exists_iso_space κ n
  obtain ⟨ι, _, base⟩ : ∃ ι : X' ⟶ Space κ n, IsImmersion ι ∧ ι ≫ Space.π κ n = ρ ≫ f :=
    ⟨i ≫ e.inv, inferInstance, by rw [← he, Category.assoc, e.inv_hom_id_assoc, hi]⟩
  have := Space.isProper κ n
  have : QuasiCompact (ι ≫ Space.π κ n) := by
    rw [base]
    infer_instance
  have : QuasiCompact ι := .of_comp ι (Space.π κ n)
  have := Cover.isIntegral_image ι
  obtain ⟨d, Y, σ, V, _, var, ne, _⟩ := res κ _ (ι.imageι ≫ Space.π κ n) this ⟨n, _, inferInstance, rfl⟩
  have := var.isProper
  have : IsProper σ := .of_comp σ (ι.imageι ≫ Space.π κ n)
  have := Cover.surjective σ V ne
  have := Cover.isIso_pullback σ ι.toImage V
  obtain ⟨y, hU, hV⟩ := dense.exists_mem_open (ι.toImage ⁻¹ᵁ V).2 (ι.toImage.denseRange.exists_mem_open V.2 ne)
  obtain ⟨W, neW, le, le'⟩ := Cover.exists_open ρ U (ι.toImage ⁻¹ᵁ V) y hU hV
  have : Nonempty ↥(pullback σ ι.toImage) := ⟨((pullback.snd σ ι.toImage).surjective y).choose⟩
  refine ⟨d, Y, _, _, pullback.fst σ ι.toImage, pullback.snd σ ι.toImage ≫ ρ, W, var, inferInstance,
    isIntegral_of_isOpenImmersion (pullback.fst σ ι.toImage), inferInstance, ?_, neW, inferInstance, inferInstance, ?_, fun _ => ?_⟩
  · rw [pullback.condition_assoc, ι.toImage_imageι_assoc, base, Category.assoc]
  · rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Cover.isIso_of_le _ le') (Cover.isIso_of_le ρ le)
  · have : IsProper (ι ≫ Space.π κ n) := by
      rw [base]
      infer_instance
    have : IsProper ι := .of_comp ι (Space.π κ n)
    have : IsIso ι.toImage := (isIso_iff_isOpenImmersion_and_surjective _).2
      ⟨inferInstance, surjective_of_isDominant_of_isClosed_range _ ι.toImage.isClosedMap.isClosed_range⟩
    infer_instance

end MainClauses.ArithmeticGeometry.SchemeModifications

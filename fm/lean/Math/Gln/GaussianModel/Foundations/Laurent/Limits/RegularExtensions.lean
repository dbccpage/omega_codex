import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic

namespace GaussianFoundations.Laurent.OpHom
open Set Function AlgClosure
variable {K L E : Type} [OpField K] [OpField L] [OpField E] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {φ : K →ₒ L} {x : L} {Y Z : Cover K G} {Γ : Subgroup G}

def algebraic (φ : K →ₒ L) : Set L := emb L ⁻¹' range φ.toClosure

def Regular (φ : K →ₒ L) : Prop := φ.algebraic ⊆ range φ

theorem exists_toClosure_comp (σ : L →ₒ E) (φ : K →ₒ L) : ∃ d, ∀ y, σ.toClosure (φ.toClosure y) = (σ.comp φ).toClosure (action K d y) :=
  ((galois K).conjugate (σ.comp φ).toClosure (σ.toClosure.comp φ.toClosure) (by ext; simp)).imp fun _ => OpHom.ext_iff.1

theorem algebraic_comp (σ : L →ₒ E) : σ x ∈ (σ.comp φ).algebraic ↔ x ∈ φ.algebraic := by
  obtain ⟨d, e⟩ := exists_toClosure_comp σ φ
  refine ((action K).surjective d).exists.trans (exists_congr fun y => ?_)
  rw [← e, ← toClosure_emb, σ.toClosure.injective.eq_iff]

theorem exists_conjugates (h : x ∈ φ.algebraic) (χ : K →ₒ E) : ∃ S ⊆ χ.algebraic, IsCompact S ∧ ∀ σ : L →ₒ E, σ.comp φ = χ → σ x ∈ S := by
  obtain ⟨y, h⟩ := h
  refine ⟨emb E ⁻¹' range (χ.toClosure ∘ (action K · y)), preimage_mono (range_comp_subset_range ..),
    (emb E).isometry.isClosedEmbedding.isCompact_preimage (isCompact_range (χ.toClosure.continuous.comp ((action K).continuous y))), ?_⟩
  rintro σ rfl
  exact (exists_toClosure_comp σ φ).imp fun d e => by simp [← e, h]

namespace Regular
variable (h : φ.Regular)
include h

theorem surjective : Surjective φ.toGal := fun d =>
  (galois K).mem_of_fixes (faithful K) (H := (φ.toGal : AbsGal L →* AbsGal K).range) (isCompact_range φ.toGal.continuous).isClosed fun y k => by
    obtain ⟨x, e⟩ := (galois L).mem_range.2 fun d => (φ.act_toClosure d y).trans (congrArg _ (k _ ⟨d, rfl⟩))
    obtain ⟨x, rfl⟩ := h ⟨y, e.symm⟩
    rw [← φ.toClosure.injective ((φ.toClosure_emb x).trans e), (galois K).fixes]

theorem reduces_iff : (Y.image φ).Reduces Γ ↔ Y.Reduces Γ := by
  obtain ⟨f, k⟩ := Y.exists_hom
  rw [k.hasGroup.reduces_iff, (k.image φ).hasGroup.reduces_iff]
  congr! 2; exact SetLike.ext' (h.surjective.range_comp f)

theorem hasGroup_iff : (Y.image φ).HasGroup Γ ↔ Y.HasGroup Γ := Cover.hasGroup_image_iff fun _ => h.reduces_iff.1
theorem connected_iff : (Y.image φ).Connected ↔ Y.Connected := h.hasGroup_iff

theorem iso_iff : Y.image φ ≋ Z.image φ ↔ Y ≋ Z := by
  obtain ⟨⟨f, k⟩, g, l⟩ := And.intro Y.exists_hom Z.exists_hom
  simp [k.iso_iff l, (k.image φ).iso_iff (l.image φ), DFunLike.ext_iff, h.surjective.forall]

theorem iso_one_iff : Y.image φ ≋ 1 ↔ Y ≋ 1 := by simpa using h.iso_iff (Y := Y) (Z := 1)

end Regular
end GaussianFoundations.Laurent.OpHom

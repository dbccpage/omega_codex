import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace MainClauses.ArithmeticGeometry.Chow.Graph

variable {X Y P S T : Scheme.{0}}

theorem isPullback_le (f : X ⟶ Y) {U V : Y.Opens} (e : U ≤ V) :
    IsPullback (f ∣_ U) (X.homOfLE (f.preimage_mono e)) (Y.homOfLE e) (f ∣_ V) :=
  IsPullback.of_bot (by simpa using isPullback_morphismRestrict f U) (morphismRestrict_homOfLE f U V e)
    (isPullback_morphismRestrict f V)

theorem restrict_le (Q : MorphismProperty Scheme.{0}) [Q.IsStableUnderBaseChange] (f : X ⟶ Y) {U V : Y.Opens} (e : U ≤ V)
    (h : Q (f ∣_ V)) : Q (f ∣_ U) :=
  MorphismProperty.of_isPullback (isPullback_le f e).flip h

theorem isIso_le (f : X ⟶ Y) {U V : Y.Opens} (e : U ≤ V) (h : IsIso (f ∣_ V)) : IsIso (f ∣_ U) :=
  restrict_le (MorphismProperty.isomorphisms _) f e h

theorem isPullback_section (p : X ⟶ Y) [IsSeparated p] (U : Y.Opens) (s : U.toScheme ⟶ X) [IsOpenImmersion s] (hs : DenseRange s)
    (w : s ≫ p = U.ι) : IsPullback s (𝟙 _) p U.ι := by
  let l : U.toScheme ⟶ pullback p U.ι := pullback.lift s (𝟙 _) (by rw [w, Category.id_comp])
  have fst : l ≫ pullback.fst _ _ = s := pullback.lift_fst _ _ _
  have snd : l ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion (l ≫ pullback.snd _ _) := by rw [snd]; infer_instance
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l (pullback.snd _ _)
  have : IsOpenImmersion (l ≫ pullback.fst _ _) := by rwa [fst]
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l (pullback.fst _ _)
  have : IsDominant (l ≫ pullback.fst _ _) := by rw [fst]; exact ⟨hs⟩
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst _ _)
  have : IsIso l := (isIso_iff_isOpenImmersion_and_surjective l).mpr ⟨inferInstance, ⟨by
    rw [← Set.range_eq_univ, ← l.isClosedEmbedding.isClosed_range.closure_eq]
    exact l.denseRange.closure_eq⟩⟩
  exact IsPullback.of_iso_pullback ⟨by rw [w, Category.id_comp]⟩ (asIso l) fst snd

theorem exists_factor (c : X ⟶ Y) [IsClosedImmersion c] [IsIntegral T] (g : T ⟶ Y) (O : T.Opens) (ne : Nonempty O)
    (h : ∀ x ∈ O, g x ∈ Set.range c) : ∃ g' : T ⟶ X, g' ≫ c = g := by
  have : Surjective (pullback.fst g c) := ⟨by
    rw [← Set.range_eq_univ, ← (pullback.fst g c).isClosedEmbedding.isClosed_range.closure_eq, Scheme.Pullback.range_fst]
    obtain ⟨x⟩ := ne
    exact ((O.isOpen.dense ⟨x.1, x.2⟩).mono h).closure_eq⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst g c)
  exact ⟨inv (pullback.fst g c) ≫ pullback.snd g c, by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem exists_closure (y : Y ⟶ S) (π : P ⟶ S) [IsLocallyNoetherian Y] [IsSeparated π] (U : Y.Opens) (σ : U.toScheme ⟶ P)
    (w : σ ≫ π = U.ι ≫ y) : ∃ (B : Scheme.{0}) (c : B ⟶ pullback y π) (s : U.toScheme ⟶ B), IsClosedImmersion c ∧ IsOpenImmersion s ∧
      DenseRange s ∧ IsPullback s (𝟙 _) (c ≫ pullback.fst _ _) U.ι ∧ s ≫ c ≫ pullback.snd _ _ = σ ∧ (IsReduced U.toScheme → IsReduced B) := by
  let G : U.toScheme ⟶ pullback y π := pullback.lift U.ι σ w.symm
  have fst : G ≫ pullback.fst _ _ = U.ι := pullback.lift_fst _ _ _
  have snd : G ≫ pullback.snd _ _ = σ := pullback.lift_snd _ _ _
  have : IsImmersion (G ≫ pullback.fst _ _) := by rw [fst]; infer_instance
  have : IsImmersion G := IsImmersion.of_comp G (pullback.fst _ _)
  have : QuasiCompact (G ≫ pullback.fst _ _) := by rw [fst]; infer_instance
  have : QuasiCompact G := QuasiCompact.of_comp G (pullback.fst _ _)
  have := ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodModelAlmostAllPrimes.dominant_toImage G
  refine ⟨G.image, G.imageι, G.toImage, inferInstance, inferInstance, G.toImage.denseRange,
    isPullback_section _ U _ G.toImage.denseRange ?_, ?_, fun _ => IsSchemeTheoreticallyDominant.isReduced G.toImage⟩
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, fst]
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, snd]

theorem restrict_section {p : X ⟶ Y} {U : Y.Opens} {s : U.toScheme ⟶ X} (h : IsPullback s (𝟙 _) p U.ι) :
    IsIso (p ∣_ U) ∧ p ∣_ U ≫ s = (p ⁻¹ᵁ U).ι := by
  have H := (isPullback_morphismRestrict p U).flip
  have e : (H.isoIsPullback _ _ h).hom = p ∣_ U :=
    (Category.comp_id _).symm.trans (H.isoIsPullback_hom_snd _ _ h)
  exact ⟨e ▸ inferInstance, (congrArg (· ≫ s) e).symm.trans (H.isoIsPullback_hom_fst _ _ h)⟩

theorem quasiFinite_of_etale (f : X ⟶ Y) [h : Etale f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  have := h.1 hU hV e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite _ _)

theorem exists_avoid [IrreducibleSpace T] [IrreducibleSpace P] (ψ : T ⟶ P) [IsProper ψ] (V : P.Opens) (O : T.Opens) (hV : Nonempty V)
    (hO : Nonempty O) (h : Etale (ψ ∣_ V)) : ∃ V' ≤ V, Nonempty V' ∧ ψ ⁻¹ᵁ V' ≤ O := by
  have cl : IsClosed (ψ '' (O : Set T)ᶜ) := ψ.isClosedMap _ O.isOpen.isClosed_compl
  obtain ⟨v⟩ := hV
  obtain ⟨o⟩ := hO
  have ηV : genericPoint P ∈ V := (genericPoint_specializes v.1).mem_open V.isOpen v.2
  have ξO : genericPoint T ∈ O := (genericPoint_specializes o.1).mem_open O.isOpen o.2
  refine ⟨V ⊓ ⟨_, cl.isOpen_compl⟩, inf_le_left, ⟨⟨genericPoint P, ηV, ?_⟩⟩, fun t ht => ?_⟩
  · rintro ⟨t, ht, e⟩
    have sp := genericPoint_specializes t
    have e' : ψ (genericPoint T) = genericPoint P :=
      ((e ▸ sp.map ψ.continuous).antisymm (genericPoint_specializes _)).eq
    have := quasiFinite_of_etale (ψ ∣_ V)
    have q : LocallyQuasiFinite ((ψ ⁻¹ᵁ V).ι ≫ ψ) := by rw [← morphismRestrict_ι]; infer_instance
    have disc := (((ψ ⁻¹ᵁ V).ι ≫ ψ).isDiscrete_preimage_singleton (genericPoint P)).to_subtype
    let a : (((ψ ⁻¹ᵁ V).ι ≫ ψ) ⁻¹' {genericPoint P} : Set _) := ⟨⟨genericPoint T, show ψ _ ∈ V from e' ▸ ηV⟩, e'⟩
    let b : (((ψ ⁻¹ᵁ V).ι ≫ ψ) ⁻¹' {genericPoint P} : Set _) := ⟨⟨t, show ψ _ ∈ V from e ▸ ηV⟩, e⟩
    have ab : a ⤳ b := (subtype_specializes_iff a b).mpr (((ψ ⁻¹ᵁ V).ι.isOpenEmbedding.isInducing.specializes_iff).mp sp)
    have : genericPoint T = t := congrArg (fun x => (ψ ⁻¹ᵁ V).ι x.1) ab.eq
    exact ht (this ▸ ξO)
  · by_contra n
    exact ht.2 ⟨t, n, rfl⟩

theorem existsUnique_lift (ρ : X ⟶ Y) (U : Y.Opens) [IsIso (ρ ∣_ U)] (x : T ⟶ Y) (h : Set.range x ⊆ U) : ∃! x' : T ⟶ X, x' ≫ ρ = x := by
  have H := isPullback_morphismRestrict ρ U
  obtain ⟨w, rfl⟩ : ∃ w : T ⟶ U.toScheme, w ≫ U.ι = x := ⟨IsOpenImmersion.lift U.ι x (by simpa using h), IsOpenImmersion.lift_fac _ _ _⟩
  refine ⟨w ≫ inv (ρ ∣_ U) ≫ (ρ ⁻¹ᵁ U).ι, ?_, fun x' hx => ?_⟩
  · simp only [Category.assoc, ← H.w, IsIso.inv_hom_id_assoc]
  · rw [← H.lift_snd w x' hx.symm, ← Category.assoc]
    congr 1
    rw [IsIso.eq_comp_inv, H.lift_fst]

end MainClauses.ArithmeticGeometry.Chow.Graph

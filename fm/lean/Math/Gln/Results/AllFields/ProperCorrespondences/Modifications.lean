import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Schemes.Modifications.ChowResolutionCover
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Resolution
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.ProjectiveModification
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DisjointUnion
import Gln.Results.Clauses.Schemes.ProjectiveSpace.ComponentsAndSheets
import Gln.Results.Clauses.Motives.TraceMap.Naturality

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ bcMap)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (component)
open Chow.Natural (map_fst map_snd)
open Proper (IsSmoothProper)
open SchemeModifications.Cover (isIso_of_le)

namespace ProperModifications

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {d : ℕ}

theorem isIso_comp (c : Z ⟶ Y) (a : Y ⟶ X) (W : X.Opens) (h : IsIso (c ∣_ a ⁻¹ᵁ W)) (h' : IsIso (a ∣_ W)) : IsIso ((c ≫ a) ∣_ W) := by
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h h'

theorem isIso_cancel (c : Z ⟶ Y) (a : Y ⟶ X) (W : X.Opens) (h : IsIso ((c ≫ a) ∣_ W)) (h' : IsIso (a ∣_ W)) : IsIso (c ∣_ a ⁻¹ᵁ W) := by
  rw [morphismRestrict_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h' h

theorem isOpenImmersion (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] : IsOpenImmersion ((π ⁻¹ᵁ W).ι ≫ π) := by
  rw [← morphismRestrict_ι]
  infer_instance

theorem range_eq (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] : Set.range ((π ⁻¹ᵁ W).ι ≫ π) = W := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact y.2
  · obtain ⟨y, hy⟩ := (π ∣_ W).surjective ⟨x, hx⟩
    exact ⟨y, by rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hy]; rfl⟩

theorem exists_mem (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] {x : X} (hx : x ∈ W) : ∃ y, π y = x := by
  obtain ⟨y, hy⟩ := (range_eq π W).ge hx
  exact ⟨y.1, hy⟩

theorem denseRange (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] (h : Dense (W : Set X)) : DenseRange π :=
  h.mono fun _ hx => exists_mem π W hx

theorem dense_preimage (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] (h : Dense ((π ⁻¹ᵁ W : Y.Opens) : Set Y)) {S : Set X} (hS : Dense S) : Dense (π ⁻¹' S) := by
  have := isOpenImmersion π W
  have r : DenseRange (π ⁻¹ᵁ W).ι := by rwa [DenseRange, Scheme.Opens.range_ι]
  refine (r.dense_image (π ⁻¹ᵁ W).ι.continuous (hS.preimage ((π ⁻¹ᵁ W).ι ≫ π).isOpenEmbedding.isOpenMap)).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem exists_open (π : Y ⟶ X) (W : X.Opens) [IsIso (π ∣_ W)] (V : Y.Opens) : ∃ W' ≤ W, π ⁻¹ᵁ W' = π ⁻¹ᵁ W ⊓ V := by
  have := isOpenImmersion π W
  have le : ((π ⁻¹ᵁ W).ι ≫ π) ''ᵁ ((π ⁻¹ᵁ W).ι ⁻¹ᵁ V) ≤ W := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  refine ⟨_, le, le_antisymm (fun x hx => ⟨le hx, ?_⟩) fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have m : x ∈ π ⁻¹ᵁ W := le hx
  obtain ⟨y, hy, e⟩ := hx
  obtain rfl : y = ⟨x, m⟩ := ((π ⁻¹ᵁ W).ι ≫ π).isOpenEmbedding.injective e
  exact hy

theorem comp (ρ : Z ⟶ Y) (π : Y ⟶ X) : IsModification ρ → IsModification π → IsModification (ρ ≫ π) := by
  rintro ⟨V, hV, hV', _⟩ ⟨W, hW, hW', _⟩
  obtain ⟨W', le, e⟩ := exists_open π W V
  have dense : Dense ((π ⁻¹ᵁ W' : Y.Opens) : Set Y) := by
    rw [e]
    exact hW'.inter_of_isOpen_right hV V.2
  refine ⟨W', ((denseRange π W hW).dense_image π.continuous dense).mono ?_, dense_preimage ρ V hV' dense,
    isIso_comp ρ π W' (isIso_of_le ρ (e.trans_le inf_le_right)) (isIso_of_le π le)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy

theorem surjective (π : Y ⟶ X) [IsProper π] : IsModification π → Surjective π := by
  rintro ⟨W, hW, -, _⟩
  have : IsDominant π := ⟨denseRange π W hW⟩
  exact surjective_of_isDominant_of_isClosed_range _ π.isClosedMap.isClosed_range

theorem smooth_preimage {z : Z ⟶ Sp K} (π : Y ⟶ Z) {W U : Z.Opens} (le : W ≤ U) [IsIso (π ∣_ W)] (h : SmoothOfRelativeDimension d (U.ι ≫ z)) :
    SmoothOfRelativeDimension d ((π ⁻¹ᵁ W).ι ≫ π ≫ z) := by
  have := smoothOfRelativeDimension_comp 0 d (π ∣_ W ≫ Z.homOfLE le) (U.ι ≫ z)
  rwa [zero_add, Category.assoc, Scheme.homOfLE_ι_assoc, morphismRestrict_ι_assoc] at this

theorem isReduced {z : Z ⟶ Sp K} {W U : Z.Opens} (le : W ≤ U) (h : SmoothOfRelativeDimension d (U.ι ≫ z)) : IsReduced W.toScheme := by
  have := SmoothOfRelativeDimension.smooth d (U.ι ≫ z)
  have (x : U.toScheme) : _root_.IsReduced (U.toScheme.presheaf.stalk x) := by
    have := PerfectRingCohomology.T.stalk_dom (U.ι ≫ z) x
    infer_instance
  have := isReduced_of_isReduced_stalk U.toScheme
  exact isReduced_of_isOpenImmersion (Z.homOfLE le)

theorem isIso_of_subset (i : Y ⟶ X) [IsClosedImmersion i] (W : X.Opens) [IsReduced W.toScheme] (h : (W : Set X) ⊆ Set.range i) : IsIso (i ∣_ W) := by
  have : Surjective (i ∣_ W) := ⟨fun x => by
    obtain ⟨y, hy⟩ := h x.2
    refine ⟨⟨y, ?_⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hy)⟩
    change i y ∈ W
    rw [hy]
    exact x.2⟩
  exact isIso_of_isClosedImmersion_of_surjective _

theorem noetherian (z : Z ⟶ Sp K) [IsProper z] : NoetherianSpace Z := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian z }
  infer_instance

theorem finite (z : Z ⟶ Sp K) [IsProper z] : Finite (irreducibleComponents Z) :=
  have := noetherian z
  NoetherianSpace.finite_irreducibleComponents

theorem isProper {z : Z ⟶ Sp K} (h : Chow.IsProjective z) : IsProper z := by
  obtain ⟨n, i, _, rfl⟩ := h
  have := Space.isProper K n
  infer_instance

section cover

open Proper.Cover (forall_coprod desc_inl desc_inr range_desc isOpenImmersion_desc)

def HasCover (z : Z ⟶ Sp K) (d : ℕ) (V : Set Z) : Prop := ∃ (Y T : Scheme.{0}) (π : Y ⟶ Z) (t : T ⟶ Y), IsVariety d (π ≫ z) ∧ IsOpenImmersion t ∧ IsOpenImmersion (t ≫ π) ∧
  (∀ y, y ∈ closure (Set.range t)) ∧ Set.range (t ≫ π) = V ∧ ∀ y, π y ∈ V → y ∈ Set.range t

variable {z : Z ⟶ Sp K}

theorem empty : HasCover z d ∅ :=
  ⟨∅, ∅, Scheme.emptyTo Z, 𝟙 _, Scheme.eq_emptyTo (Scheme.emptyTo Z ≫ z) ▸ (Proper.union K d).1, inferInstance, inferInstance, isEmptyElim, Set.range_eq_empty _, isEmptyElim⟩

theorem mem_closure {T : Scheme.{0}} (t : T ⟶ Y) (π : Y ⟶ Z) {y : Y} (h : y ∈ closure (Set.range t)) : π y ∈ closure (Set.range (t ≫ π)) :=
  map_mem_closure π.continuous h (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)

theorem union {V V' : Set Z} (dis : Disjoint V V') : HasCover z d V → HasCover z d V' → HasCover z d (V ∪ V') := by
  rintro ⟨Y, T, π, t, var, _, _, dense, rfl, sat⟩ ⟨Y', T', π', t', var', _, _, dense', rfl, sat'⟩
  have e : coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr) ≫ coprod.desc π π' = coprod.desc (t ≫ π) (t' ≫ π') := by simp
  refine ⟨Y ⨿ Y', T ⨿ T', coprod.desc π π', coprod.desc (t ≫ coprod.inl) (t' ≫ coprod.inr), coprod.desc_comp z π π' ▸ (Proper.union K d).2 _ _ var var',
    isOpenImmersion_desc _ _ fun _ _ => inl_ne_inr _ _ _ _, e ▸ isOpenImmersion_desc _ _ fun _ _ => dis.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩, ?_, by rw [e, range_desc], ?_⟩
  · rw [range_desc]
    exact forall_coprod (fun y => closure_mono Set.subset_union_left (mem_closure t _ (dense y))) fun y => closure_mono Set.subset_union_right (mem_closure t' _ (dense' y))
  · rw [range_desc]
    refine forall_coprod (fun y h => .inl ?_) fun y h => .inr ?_
    · rw [desc_inl] at h
      obtain ⟨x, rfl⟩ := sat y (h.resolve_right (Set.disjoint_left.1 (dis.closure_left (t' ≫ π').isOpenEmbedding.isOpen_range) (mem_closure t π (dense y))))
      exact ⟨x, rfl⟩
    · rw [desc_inr] at h
      obtain ⟨x, rfl⟩ := sat' y (h.resolve_left (Set.disjoint_left.1 (dis.symm.closure_left (t ≫ π).isOpenEmbedding.isOpen_range) (mem_closure t' π' (dense' y))))
      exact ⟨x, rfl⟩

theorem exists_le [CharZero K] (h : IsPure d z) (N : Z.Opens) (ne : (N : Set Z).Nonempty) : ∃ V ≤ N, (V : Set Z).Nonempty ∧ HasCover z d V := by
  obtain ⟨_, U, dense, smooth⟩ := h
  have := finite z
  obtain ⟨x, hU, hN⟩ := dense.exists_mem_open N.2 ne
  obtain ⟨C, hC⟩ := Chow.Sheets.exists_mem x
  have own : x ∈ Chow.Sheets.complOtherComponents C := Chow.Sheets.mem_complOtherComponents.2 fun C' m => Chow.Sheets.eq_of_mem (Chow.Sheets.isDomain smooth hU) m hC
  obtain ⟨O, hO, leN, leU, sub⟩ : ∃ O : Z.Opens, x ∈ O ∧ O ≤ N ∧ O ≤ U ∧ (O : Set Z) ⊆ Set.range (component C) :=
    ⟨N ⊓ U ⊓ Chow.Sheets.complOtherComponents C, ⟨⟨hN, hU⟩, own⟩, fun _ m => m.1.1, fun _ m => m.1.2, fun _ m => (Chow.Sheets.range_component C).ge (Chow.Sheets.mem_component_of_mem_own m.2)⟩
  obtain ⟨A, a, _, _, sub⟩ : ∃ (A : Scheme.{0}) (a : A ⟶ Z), IsIntegral A ∧ IsClosedImmersion a ∧ (O : Set Z) ⊆ Set.range a :=
    ⟨_, component C, Chow.Sheets.isIntegral C, inferInstance, sub⟩
  have := isReduced leU smooth
  have := isIso_of_subset a O sub
  obtain ⟨e, P, Y, g, j, ρ, W, ⟨_, n, c, _, hc⟩, -, _, -, w, neW, -, -, _, iso⟩ := SchemeModifications.st_cover BlowUps.chow Proper.resolution K A (a ≫ z)
  have := iso inferInstance
  obtain ⟨y, rfl⟩ := sub hO
  obtain ⟨y', h₁, h₂⟩ := nonempty_preirreducible_inter (a ⁻¹ᵁ O).2 W.2 ⟨y, hO⟩ neW
  obtain ⟨V, neV, le, le'⟩ := SchemeModifications.Cover.exists_open a O W y' h₁ h₂
  have := isIso_comp ρ a V (isIso_of_le ρ le') (isIso_of_le a le)
  have neY : (((ρ ≫ a) ⁻¹ᵁ V : Y.Opens) : Set Y).Nonempty := by
    obtain ⟨v, hv⟩ := neV
    obtain ⟨u, rfl⟩ := exists_mem (ρ ≫ a) V hv
    exact ⟨u, hv⟩
  have sm : SmoothOfRelativeDimension e ((ρ ≫ a) ≫ z) := by
    rw [Category.assoc, ← w]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + e) (j ≫ g))
  obtain rfl : e = d := by
    have h₁ := Proper.Dimension.smooth _ d (smooth_preimage (ρ ≫ a) (le.trans leU) smooth) neY.to_subtype
    rw [Proper.Dimension.smooth (((ρ ≫ a) ⁻¹ᵁ V).ι ≫ (ρ ≫ a) ≫ z) (0 + e) inferInstance neY.to_subtype, zero_add] at h₁
    exact_mod_cast h₁
  refine ⟨V, le.trans leN, neV, Y, _, ρ ≫ a, ((ρ ≫ a) ⁻¹ᵁ V).ι, ⟨sm, n, j ≫ c, inferInstance, ?_⟩, inferInstance, isOpenImmersion _ V, ?_, range_eq _ V, fun u hu => ⟨⟨u, hu⟩, rfl⟩⟩
  · rw [Category.assoc, hc, w, Category.assoc]
  · rw [Scheme.Opens.range_ι]
    exact ((ρ ≫ a) ⁻¹ᵁ V).2.dense neY

theorem exists_dense [CharZero K] (h : IsPure d z) : ∃ V : Set Z, Dense V ∧ HasCover z d V := by
  have := h.1
  have := noetherian z
  obtain ⟨V, hV, max⟩ := (wellFounded_gt (α := Opens Z)).has_min {V | HasCover z d V} ⟨⊥, empty⟩
  refine ⟨V, fun x => by_contra fun hx => ?_, hV⟩
  obtain ⟨V', le, ⟨y, hy⟩, hV'⟩ := exists_le h ⟨(closure (V : Set Z))ᶜ, isClosed_closure.isOpen_compl⟩ ⟨x, hx⟩
  exact max ⟨V ∪ V', V.2.union V'.2⟩ (union (Set.disjoint_left.2 fun a h₁ h₂ => le h₂ (subset_closure h₁)) hV hV')
    (lt_of_le_not_ge (fun a ha => .inl ha) fun g => le hy (subset_closure (g (.inr hy))))

theorem cover [CharZero K] (h : IsPure d z) : ∃ (Y : Scheme.{0}) (π : Y ⟶ Z), IsVariety d (π ≫ z) ∧ IsModification π := by
  obtain ⟨_, hV, Y, T, π, t, var, _, _, dense, rfl, sat⟩ := exists_dense h
  have e : π ⁻¹ᵁ (t ≫ π).opensRange = t.opensRange := le_antisymm (fun y m => sat y m) fun y ⟨x, m⟩ => ⟨x, congrArg π m⟩
  refine ⟨Y, π, var, (t ≫ π).opensRange, hV, by rw [e]; exact dense, ?_⟩
  have sq := IsOpenImmersion.isPullback (t ≫ π).isoOpensRange.hom t (t ≫ π).opensRange.ι π (t ≫ π).isoOpensRange_hom_ι.symm (by rw [Scheme.Opens.opensRange_ι, e])
  rw [← (isPullback_morphismRestrict π _).isoIsPullback_hom_fst _ _ sq]
  infer_instance

end cover

theorem isIso_of_isPullback {P : Scheme.{0}} {p : P ⟶ Y} {q : P ⟶ X} {σ : Y ⟶ Z} {t : X ⟶ Z} (sq : IsPullback p q σ t) (V : Z.Opens) [IsIso (σ ∣_ V)] :
    IsIso (q ∣_ t ⁻¹ᵁ V) := by
  have a := (isPullback_morphismRestrict q (t ⁻¹ᵁ V)).paste_vert sq.flip
  have c : IsPullback (𝟙 _) (t ∣_ V ≫ inv (σ ∣_ V)) (t ∣_ V) (σ ∣_ V) := .of_horiz_isIso ⟨by simp⟩
  have b := c.paste_vert (isPullback_morphismRestrict σ V)
  rw [morphismRestrict_ι] at b
  rw [← IsPullback.isoIsPullback_hom_fst _ _ a b]
  infer_instance

section baseChange

variable {L : Type} [Field L] (φ : K →+* L) {f : X ⟶ Sp K} {g : Y ⟶ Sp K}

theorem isOpenMap (f : X ⟶ Sp K) : IsOpenMap (pullback.fst f (spectrumMap₂ φ)) := by
  have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : UniversallyOpen (spectrumMap₂ φ) := inferInstance
  exact (pullback.fst f (spectrumMap₂ φ)).isOpenMap

theorem isPure_baseChange (h : IsPure d f) : IsPure d (pullback.snd f (spectrumMap₂ φ)) := by
  obtain ⟨_, U, dense, smooth⟩ := h
  exact ⟨inferInstance, pullback.fst f (spectrumMap₂ φ) ⁻¹ᵁ U, dense.preimage (isOpenMap φ f), (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback
    ((isPullback_morphismRestrict (pullback.fst f (spectrumMap₂ φ)) U).paste_vert (IsPullback.of_hasPullback f (spectrumMap₂ φ))) smooth⟩

theorem isSmoothProper_baseChange (h : IsSmoothProper d f) : IsSmoothProper d (pullback.snd f (spectrumMap₂ φ)) :=
  have := h.2
  ⟨(smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback (IsPullback.of_hasPullback f (spectrumMap₂ φ)) h.1, inferInstance⟩

variable (π : Y ⟶ X) (h : π ≫ f = g)

theorem isPullback_baseChangeMap₂ : IsPullback (pullback.fst g (spectrumMap₂ φ)) (bcMap φ π h) π (pullback.fst f (spectrumMap₂ φ)) := by
  refine IsPullback.of_bot ?_ (map_fst h).symm (IsPullback.of_hasPullback f _)
  rw [map_snd, h]
  exact IsPullback.of_hasPullback g _

theorem range_baseChangeMap : Set.range (bcMap φ π h) = pullback.fst f (spectrumMap₂ φ) ⁻¹' Set.range π := by
  have := Scheme.image_preimage_eq_of_isPullback (isPullback_baseChangeMap₂ φ π h) Set.univ
  rwa [Set.preimage_univ, Set.image_univ, Set.image_univ] at this

theorem preimage_baseChangeMap (S : Set X) : bcMap φ π h ⁻¹' (pullback.fst f (spectrumMap₂ φ) ⁻¹' S) = pullback.fst g (spectrumMap₂ φ) ⁻¹' (π ⁻¹' S) :=
  congrArg (fun t : UnitarySimilitudeShimura.bc g φ ⟶ X => t ⁻¹' S) (map_fst h)

theorem isClosedImmersion_baseChangeMap [c : IsClosedImmersion π] : IsClosedImmersion (bcMap φ π h) := MorphismProperty.of_isPullback (isPullback_baseChangeMap₂ φ π h) c

theorem exists_dense_open_isIso_baseChange (W : X.Opens) (dense : Dense (W : Set X)) (dense' : Dense ((π ⁻¹ᵁ W : Y.Opens) : Set Y)) [IsIso (π ∣_ W)] :
    ∃ W' : (UnitarySimilitudeShimura.bc f φ).Opens, (W' : Set (UnitarySimilitudeShimura.bc f φ)) = pullback.fst f (spectrumMap₂ φ) ⁻¹' W ∧ Dense (W' : Set (UnitarySimilitudeShimura.bc f φ)) ∧
      Dense ((bcMap φ π h ⁻¹ᵁ W' : (UnitarySimilitudeShimura.bc g φ).Opens) : Set (UnitarySimilitudeShimura.bc g φ)) ∧ IsIso (bcMap φ π h ∣_ W') :=
  ⟨pullback.fst f (spectrumMap₂ φ) ⁻¹ᵁ W, rfl, dense.preimage (isOpenMap φ f), (dense'.preimage (isOpenMap φ g)).mono (preimage_baseChangeMap φ π h W).ge,
    isIso_of_isPullback (isPullback_baseChangeMap₂ φ π h) W⟩

theorem isModification_baseChangeMap : IsModification π → IsModification (bcMap φ π h) := by
  rintro ⟨W, dense, dense', _⟩
  obtain ⟨W', -, H⟩ := exists_dense_open_isIso_baseChange φ π h W dense dense'
  exact ⟨W', H⟩

theorem isStep_baseChange {β : Y ⟶ X} {n : ℕ} {Z E : Fin n → Scheme.{0}} {e z y} {i : ∀ a, Z a ⟶ X} {j : ∀ a, E a ⟶ Y} {ρ : ∀ a, E a ⟶ Z a} (S : IsStep d f g β e z y i j ρ) :
    IsStep (K := L) d (X := UnitarySimilitudeShimura.bc f φ) (X' := UnitarySimilitudeShimura.bc g φ) (pullback.snd _ _) (pullback.snd _ _) (bcMap _ β S.hβ)
      (Z := fun a => UnitarySimilitudeShimura.bc (z a) φ) (E := fun a => UnitarySimilitudeShimura.bc (y a) φ) e (fun _ => pullback.snd _ _) (fun _ => pullback.snd _ _)
      (fun a => bcMap _ (i a) (S.hi a)) (fun a => bcMap _ (j a) (S.hj a)) fun a => bcMap _ (ρ a) (S.hρ a) where
  hβ := map_snd _
  hi _ := map_snd _
  hj _ := map_snd _
  hρ _ := map_snd _
  w a := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, map_fst, map_fst, ← Category.assoc, ← Category.assoc, map_fst, map_fst, Category.assoc, Category.assoc, S.w]
    · rw [Category.assoc, Category.assoc, map_snd, map_snd, map_snd, map_snd]
  base := isSmoothProper_baseChange φ S.base
  top := isSmoothProper_baseChange φ S.top
  centre a := ⟨isSmoothProper_baseChange φ (S.centre a).1, (S.centre a).2.1, isClosedImmersion_baseChangeMap φ _ _ (c := (S.centre a).2.2)⟩
  divisor a := ⟨isSmoothProper_baseChange φ (S.divisor a).1, isClosedImmersion_baseChangeMap φ _ _ (c := (S.divisor a).2.1), by rw [range_baseChangeMap, range_baseChangeMap, preimage_baseChangeMap, (S.divisor a).2.2]⟩
  disjoint a b ne := by
    rw [range_baseChangeMap, range_baseChangeMap]
    exact (S.disjoint a b ne).preimage _
  iso := by
    obtain ⟨W, eq, dense, dense', _⟩ := S.iso
    obtain ⟨W', eq', H⟩ := exists_dense_open_isIso_baseChange φ β S.hβ W dense dense'
    refine ⟨W', ?_, H⟩
    rw [eq', eq, Set.preimage_compl, Set.preimage_iUnion]
    exact congrArg compl (Set.iUnion_congr fun a => (range_baseChangeMap φ _ _).symm)

end baseChange

theorem pure_of_smooth {z : Z ⟶ Sp K} (h : IsSmoothProper d z) : IsPure d z := by
  refine ⟨h.2, ⊤, dense_univ, ?_⟩
  have := h.1
  have key : SmoothOfRelativeDimension (0 + d) ((⊤ : Z.Opens).ι ≫ z) := inferInstance
  rwa [zero_add] at key

end ProperModifications

theorem geo : St_Geo where
  cover _ _ _ _ _ _ h := ProperModifications.cover h
  id _ := ⟨⊤, dense_univ, dense_univ, inferInstance⟩
  comp := ProperModifications.comp
  surjective π _ := ProperModifications.surjective π
  pure _ _ := ⟨fun h => ⟨ProperModifications.isProper h.1, h.2⟩, ProperModifications.pure_of_smooth⟩
  bc _ _ := ⟨ProperModifications.isPure_baseChange _, ProperModifications.isSmoothProper_baseChange _⟩
  baseChangeModification := ProperModifications.isModification_baseChangeMap _
  bcStep := ProperModifications.isStep_baseChange _
  subvariety z e p _ h := ⟨p, Chow.Dimension.exists_dense_smooth z e h⟩

end MainClauses.ArithmeticGeometry.ProperChow

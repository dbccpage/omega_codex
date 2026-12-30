import Gln.Results.AllFields.ProperCorrespondences.GenericallyEtale
import Gln.Results.Clauses.Motives.Correspondences.ChowSpreadingOut
import Gln.Results.Clauses.Motives.ChowGeometry.DegreeOnFibre
import Gln.Results.Clauses.Schemes.ProjectiveSpace.LinearSegreMaps
import Gln.Results.Clauses.Motives.ChowGeometry.SchemeDimension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Multi

open Projector.Model (factor isPullback_map)

variable {W X X' Y Z P P' : Scheme.{0}}

theorem Generic.baseChange {s : X' ⟶ X} {φ' : X' ⟶ P'} {φ : X ⟶ P} {m : P' ⟶ P} [Surjective m] [UniversallyOpen m] (g : Generic φ)
    (h : IsPullback s φ' φ m) : Generic φ' := by
  obtain ⟨V, ⟨x, hx⟩, et, dense⟩ := g
  obtain ⟨y, rfl⟩ := m.surjective x
  obtain ⟨_, -, restrict⟩ := factor (isPullback_morphismRestrict φ V).flip
    ((isPullback_morphismRestrict φ' (m ⁻¹ᵁ V)).flip.paste_horiz h) (m ∣_ V) (morphismRestrict_ι _ _)
  have : UniversallyOpen s := MorphismProperty.of_isPullback (P := @UniversallyOpen) h.flip inferInstance
  refine ⟨m ⁻¹ᵁ V, ⟨⟨y, hx⟩⟩, MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) restrict et,
    (dense.preimage s.isOpenMap).mono fun t ht => ?_⟩
  have e : φ (s t) ∈ V := ht
  rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply] at e
  exact e

theorem etale {K : Type} [Field K] [PerfectField K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsReduced X] [Finite X] : Etale f := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have : Smooth f := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    exact Opens.ext (dense_discrete.1 f.dense_smoothLocus_of_perfectField)
  refine (Etale.iff_smoothOfRelativeDimension_zero f).2 ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ : ∃ n, RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom := by
    let := (f.appLE U V e).hom.toAlgebra
    obtain ⟨_, _, _, _, ⟨P⟩⟩ := hs
    exact ⟨_, P.isStandardSmoothOfRelativeDimension rfl⟩
  have h := hV.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans (topologicalKrullDim_zero_of_discreteTopology X)
  rw [Chow.Dimension.topologicalKrullDim_spec, Chow.Dimension.ringKrullDim_of_appLE f n hx e hn] at h
  obtain rfl : n = 0 := Nat.le_zero.1 (by exact_mod_cast h)
  exact ⟨U, hU, V, hV, hx, e, hn⟩

theorem isReduced (S : Closeds X) : IsReduced (Scheme.IdealSheafData.vanishingIdeal S).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  have (U : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X U) :=
    (affine_isReduced_iff _).2 ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  exact IsReduced.of_openCover _ I.subschemeCover.openCover

theorem exists_generic (P : Scheme.{0}) [IsIntegral P] : ∃ (K : Type) (_ : Field K) (j : Spec (.of K) ⟶ P),
    Flat j ∧ IsPreimmersion j ∧ ∀ x, j x = genericPoint P := by
  have e := P.fromSpecResidueField_apply (genericPoint P)
  have fl : Flat (P.fromSpecResidueField (genericPoint P)) := Flat.of_stalkMap _ fun x => RingHom.Flat.of_isField
    (isField_stalk_of_closure_mem_irreducibleComponents P _ (by rw [e]; simp [irreducibleComponents_eq_singleton])) _
  exact ⟨IsLocalRing.ResidueField (P.presheaf.stalk (genericPoint P)), inferInstance, P.fromSpecResidueField (genericPoint P), fl,
    inferInstanceAs (IsPreimmersion (P.fromSpecResidueField (genericPoint P))), e⟩

theorem Generic.dense [IsIntegral P] {φ : X ⟶ P} (g : Generic φ) : Dense (φ ⁻¹' {genericPoint P}) := by
  obtain ⟨V, -, et, dense⟩ := g
  have := (Chow.DegreeAt.etale_iff φ V).1 et
  refine dense_iff_inter_open.2 fun O hO ne => ?_
  obtain ⟨x, h₁, h₂⟩ := dense.inter_open_nonempty O hO ne
  obtain ⟨y, hy, e⟩ := ((genericPoint_spec P).mem_open_set_iff
    (((φ ⁻¹ᵁ V).ι ≫ φ).isOpenMap _ (hO.preimage (φ ⁻¹ᵁ V).ι.continuous))).2 ⟨_, trivial, ⟨x, h₂⟩, h₁, rfl⟩
  rw [Scheme.Hom.comp_apply] at e
  exact ⟨_, hy, e⟩

theorem exists_section {κ : Type} [Field κ] [CharZero κ] [IsIntegral P] (p : P ⟶ Spec (.of κ)) [LocallyOfFiniteType p] {φ : X ⟶ P} [IsFinite φ]
    (g : Generic φ) (q : W ⟶ X) [IsProper q] [Surjective q] :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ W), IsClosedImmersion ι ∧ Surjective (ι ≫ q) ∧ Generic (ι ≫ q ≫ φ) := by
  obtain ⟨K, _, j, _, _, hj⟩ := exists_generic P
  obtain ⟨ρ, -⟩ := Spec.map_surjective (j ≫ p)
  have : CharZero K := charZero_of_injective_ringHom (R := κ) (A := K) (f := ρ.hom) (RingHom.injective _)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨F, m, c, sq⟩ : ∃ (F : Scheme.{0}) (m : F ⟶ W) (c : F ⟶ Spec (.of K)), IsPullback m c (q ≫ φ) j := ⟨_, _, _, .of_hasPullback _ _⟩
  have : IsProper c := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : Flat m := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : IsPreimmersion m := MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip inferInstance
  have := LocallyOfFiniteType.jacobsonSpace c
  have ex (y : φ ⁻¹' {genericPoint P}) : ∃ x : F, IsClosed {x} ∧ q (m x) = y := by
    obtain ⟨U, hU, e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 (φ.isDiscrete_preimage_singleton (genericPoint P)) y.1 y.2
    obtain ⟨w, hw⟩ := q.surjective y.1
    obtain ⟨x₀, rfl, -⟩ := Scheme.exists_preimage_of_isPullback sq w (IsLocalRing.closedPoint K) (by
      rw [Scheme.Hom.comp_apply, hw]
      exact Eq.trans y.2 (hj _).symm)
    obtain ⟨x, hx, cl⟩ := nonempty_inter_closedPoints (Z := m ⁻¹' (q ⁻¹' U)) ⟨x₀, (e.ge hw).1⟩
      ((hU.preimage q.continuous).preimage m.continuous).isLocallyClosed
    refine ⟨x, cl, e.le ⟨hx, ?_⟩⟩
    change φ (q (m x)) = _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hj]
  choose s cl hs using ex
  have : Finite (φ ⁻¹' {genericPoint P}) := φ.finite_preimage_singleton _
  obtain ⟨S, e, _, _, range⟩ : ∃ (S : Scheme.{0}) (e : S ⟶ F), IsClosedImmersion e ∧ IsReduced S ∧ Set.range e = ⋃ y, {s y} :=
    ⟨_, (Scheme.IdealSheafData.vanishingIdeal ⟨⋃ y, {s y}, isClosed_iUnion_of_finite cl⟩).subschemeι, inferInstance, isReduced _, by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl⟩
  rw [Set.iUnion_singleton_eq_range] at range
  have : Finite S := (Set.finite_range_iff e.isEmbedding.injective).1 (range ▸ Set.finite_range s)
  have := etale (e ≫ c)
  have square := (GoodModelAlmostAllPrimes.isPullback_toImage e m).paste_vert sq
  obtain ⟨V, et, mem⟩ := Chow.Model.exists_etale square
  refine ⟨_, (e ≫ m).imageι, inferInstance, ⟨Set.range_eq_univ.1 ?_⟩, V, ⟨⟨_, mem (IsLocalRing.closedPoint K)⟩⟩, et,
    (e ≫ m).toImage.denseRange.mono ?_⟩
  · rw [← ((e ≫ m).imageι ≫ q).isClosedMap.isClosed_range.closure_eq]
    refine (g.dense.mono fun y hy => ?_).closure_eq
    obtain ⟨x, hx⟩ := range.ge ⟨⟨y, hy⟩, rfl⟩
    refine ⟨(e ≫ m).toImage x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, Scheme.Hom.toImage_imageι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx, hs]
  · rintro _ ⟨x, rfl⟩
    have h := mem ((e ≫ c) x)
    rw [← Scheme.Hom.comp_apply, ← square.w, Scheme.Hom.comp_apply] at h
    exact h

theorem projective {κ : Type} [Field κ] {B : Scheme.{0}} (g : B ⟶ Sp κ) [IsSeparated g] {π : Y ⟶ B} {t : X ⟶ B} (hy : Chow.IsProjective (π ≫ g))
    (hx : Chow.IsProjective (t ≫ g)) (ι : Z ⟶ pullback π t) [IsClosedImmersion ι] : Chow.IsProjective ((ι ≫ pullback.snd π t) ≫ t ≫ g) := by
  obtain ⟨n, e, _, he⟩ := Chow.Model.product Chow.st_maps hy hx
  refine ⟨n, ι ≫ pullback.mapDesc π t g ≫ e, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, he, pullback.lift_snd_assoc, Category.comp_id, Category.assoc]

end Multi

end MainClauses.ArithmeticGeometry.ProperChow

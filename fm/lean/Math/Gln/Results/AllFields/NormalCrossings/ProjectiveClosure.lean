import Gln.Results.AllFields.NormalCrossings.Statement
import Gln.Reciprocity.AllWeights.Schemes.Bertini.GoodModels

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Resolution

namespace MainClauses.ArithmeticGeometry.SchemeModifications

namespace Chart

attribute [local instance] MvPolynomial.gradedAlgebra

theorem preimage {X Y : Scheme.{0}} (f : X ⟶ Y) {O : Y.Opens} (h : IsPrincipalOpen O) : IsPrincipalOpen (f ⁻¹ᵁ O) := fun x => by
  obtain ⟨U, s, hx, e⟩ := h (f x)
  exact ⟨f ⁻¹ᵁ U, f.app U s, hx, by rw [← Scheme.preimage_basicOpen, e, Scheme.Hom.preimage_inf]⟩

abbrev chart (R : Type) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :=
  Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) (X_mem i) one_pos

theorem principal_chart (R : Type) [CommRing R] (n : ℕ) (l : Fin (n + 1)) : IsPrincipalOpen (chart R n l).opensRange := fun x => by
  obtain ⟨i, hi⟩ := HomogeneousCoordinates.exists_chart x
  rw [← Proj.opensRange_awayι _ _ (X_mem i) one_pos, ← Scheme.Hom.image_top_eq_opensRange] at hi
  refine ⟨chart R n i ''ᵁ ⊤, ((chart R n i).appIso ⊤).inv ((Scheme.ΓSpecIso (.of _)).inv
    (HomogeneousLocalization.Away.isLocalizationElem (X_mem i) (X_mem l))), hi, ?_⟩
  rw [← Scheme.image_basicOpen, basicOpen_eq_of_affine, Scheme.Hom.image_top_eq_opensRange, ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    Proj.opensRange_awayι, Proj.awayι_preimage_basicOpen _ (X_mem i) one_pos (X_mem l) one_pos]

theorem isIntegral_image {X P : Scheme.{0}} (g : X ⟶ P) [QuasiCompact g] [IsIntegral X] : IsIntegral g.image := by
  have := GoodModelAlmostAllPrimes.dominant_toImage g
  have := IsSchemeTheoreticallyDominant.isReduced g.toImage
  have irr := ((IrreducibleSpace.isIrreducible_univ X).image _ g.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, g.toImage.denseRange.closure_eq] at irr
  have : IrreducibleSpace g.image := (irreducibleSpace_def _).mpr irr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem opensRange_toImage {A V P : Scheme.{0}} (c : A ⟶ V) (v : V ⟶ P) [IsClosedImmersion c] [IsOpenImmersion v] [QuasiCompact (c ≫ v)] :
    (c ≫ v).toImage.opensRange = (c ≫ v).imageι ⁻¹ᵁ v.opensRange := by
  have comp (z : A) : (c ≫ v).imageι ((c ≫ v).toImage z) = v (c z) := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, Scheme.Hom.comp_apply]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨c z, (comp z).symm⟩
  · rintro ⟨y, hy⟩
    have mem : (c ≫ v).imageι x ∈ closure (v '' Set.range c) :=
      map_mem_closure (c ≫ v).imageι.continuous ((c ≫ v).toImage.denseRange x) (by
        rintro _ ⟨z, rfl⟩
        exact ⟨c z, ⟨z, rfl⟩, (comp z).symm⟩)
    have mem' : y ∈ closure (Set.range c) := by
      rw [v.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, hy]
      exact mem
    rw [c.isClosedEmbedding.isClosed_range.closure_eq] at mem'
    obtain ⟨z, rfl⟩ := mem'
    exact ⟨z, (c ≫ v).imageι.isClosedEmbedding.injective ((comp z).trans hy)⟩

theorem exists_closed {R : Type} [CommRing R] {B : CommRingCat.{0}} (s : Spec B ⟶ Spec (.of R)) [h : LocallyOfFiniteType s] :
    ∃ (n : ℕ) (c : Spec B ⟶ _), IsClosedImmersion c ∧ (c ≫ chart R n 0) ≫ Space.π R n = s := by
  obtain ⟨ρ, rfl⟩ := HomogeneousCoordinates.exists_base s
  have fin : ρ.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  let := ρ.toAlgebra
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (show Algebra.FiniteType R B from fin)
  let a : Fin (n + 1) → B := Fin.cons 1 fun i => F (MvPolynomial.X i)
  have unit : IsUnit (a 0) := isUnit_one
  obtain ⟨g, hg, base⟩ := exists_of_coords (R := R) (Spec.map (CommRingCat.ofHom ρ)) unit
  have surj : Function.Surjective (HomogeneousCoordinates.lift (MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X 0) (HomogeneousCoordinates.unit_eval ρ unit)) := by
    intro b
    obtain ⟨p, rfl⟩ := hF b
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨_, ((HomogeneousCoordinates.lift_const _ r).trans (MvPolynomial.eval₂Hom_C _ _ _)).trans (F.commutes r).symm⟩
    | add p q hp hq =>
      obtain ⟨x, hx⟩ := hp
      obtain ⟨y, hy⟩ := hq
      exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    | mul_X p l hp =>
      obtain ⟨x, hx⟩ := hp
      have e := (mul_one _).symm.trans (HomogeneousCoordinates.lift_ratio ρ unit l.succ)
      exact ⟨x * ratio 0 l.succ, by rw [map_mul, map_mul, hx, e]; rfl⟩
  exact ⟨n, Spec.map (CommRingCat.ofHom _), IsClosedImmersion.spec_of_surjective _ surj,
    (congrArg (· ≫ Space.π R n) (HomogeneousCoordinates.eq_chart hg base unit)).symm.trans base⟩

theorem exists_closure {κ : Type} [Field κ] {A : Scheme.{0}} (a : A ⟶ Spec (.of κ)) [IsAffine A] [IsIntegral A] [LocallyOfFiniteType a] :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of κ)) (j : A ⟶ X) (_ : IsOpenImmersion j),
      IsIntegral X ∧ IsProjective f ∧ j ≫ f = a ∧ IsPrincipalOpen j.opensRange := by
  obtain ⟨n, c, _, base⟩ := exists_closed (A.isoSpec.inv ≫ a)
  have base' : ((A.isoSpec.hom ≫ c) ≫ chart κ n 0) ≫ Space.π κ n = a := by
    rw [Category.assoc A.isoSpec.hom, Category.assoc A.isoSpec.hom, base, Iso.hom_inv_id_assoc]
  have := Space.isProper κ n
  have : QuasiCompact (((A.isoSpec.hom ≫ c) ≫ chart κ n 0) ≫ Space.π κ n) := inferInstance
  have : QuasiCompact ((A.isoSpec.hom ≫ c) ≫ chart κ n 0) := .of_comp _ (Space.π κ n)
  refine ⟨_, ((A.isoSpec.hom ≫ c) ≫ chart κ n 0).imageι ≫ Space.π κ n, ((A.isoSpec.hom ≫ c) ≫ chart κ n 0).toImage, inferInstance,
    isIntegral_image _, ⟨n, _, inferInstance, rfl⟩, ?_, ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, base']
  · rw [opensRange_toImage]
    exact preimage _ (principal_chart κ n 0)

end Chart

theorem st_chart : St_chart := by
  intro κ _ A a N t h
  obtain ⟨b, ⟨base, coord⟩, -⟩ := h _ (𝔸(Fin N; Spec (.of κ)) ↘ Spec (.of κ)) (AffineSpace.coord _)
  have : IsIso (AffineSpace.homOfVector a t) := ⟨b, (h A a t).unique ⟨by simp [base], fun i => by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coord, AffineSpace.homOfVector_appTop_coord]⟩ ⟨by simp, fun i => by simp⟩,
    AffineSpace.hom_ext (by simp [base]) fun i => by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, coord]
      simp⟩
  have : IsAffine A := .of_isIso (AffineSpace.homOfVector a t)
  have : IsIntegral 𝔸(Fin N; Spec (.of κ)) := isIntegral_of_irreducibleSpace_of_isReduced _
  have int : IsIntegral A := .of_isIso (inv (AffineSpace.homOfVector a t))
  have : SmoothOfRelativeDimension N (𝔸(Fin N; Spec (.of κ)) ↘ Spec (.of κ)) := AffineSpace.smoothOfRelativeDimension_of_card_eq _ (by simp)
  have smooth : SmoothOfRelativeDimension (0 + N) (AffineSpace.homOfVector a t ≫ 𝔸(Fin N; Spec (.of κ)) ↘ Spec (.of κ)) := smoothOfRelativeDimension_comp 0 N _ _
  rw [zero_add, AffineSpace.homOfVector_over] at smooth
  have := smooth.smooth
  exact ⟨int, smooth, Chart.exists_closure a⟩

end MainClauses.ArithmeticGeometry.SchemeModifications

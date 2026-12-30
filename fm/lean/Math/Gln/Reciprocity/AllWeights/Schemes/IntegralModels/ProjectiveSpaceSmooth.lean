import Mathlib
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates

open CategoryTheory AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSpaceSmooth

open MvPolynomial HomogeneousLocalization HomogeneousCoordinates

variable (R : Type) [CommRing R] (N : ℕ)

theorem smooth_C : RingHom.IsStandardSmoothOfRelativeDimension N (C : R →+* MvPolynomial (Fin N) R) := by
  let P : Algebra.PreSubmersivePresentation R (MvPolynomial (Fin N) R) (Fin N) Empty :=
    { toGenerators := Algebra.Generators.mvPolynomial R (Fin N)
      relation := Empty.elim
      span_range_relation_eq_ker := by
        rw [Set.range_eq_empty, Ideal.span_empty, Algebra.Generators.ker_eq_ker_aeval_val, eq_comm, ← RingHom.injective_iff_ker_eq_bot]
        change Function.Injective (aeval X : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R)
        rw [aeval_X_left]
        exact Function.injective_id
      map := Empty.elim
      map_inj := fun a => a.elim }
  have unit : IsUnit P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty, map_one]
    exact isUnit_one
  rw [← algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨P, unit⟩ (by simp [Algebra.Presentation.dimension])

variable {N}

theorem bijective_chart (i : Fin (N + 1)) : Function.Bijective (eval₂Hom (const (X i)) fun j => ratio i (i.succAbove j) :
    MvPolynomial (Fin N) R →+* Away (homogeneousSubmodule (Fin (N + 1)) R) (X i)) := by
  let a : Fin (N + 1) → MvPolynomial (Fin N) R := i.insertNth 1 X
  have one : a i = 1 := Fin.insertNth_apply_same _ _ _
  have other (j) : a (i.succAbove j) = X j := Fin.insertNth_apply_succAbove _ _ _ _
  have unit : IsUnit (a i) := one ▸ isUnit_one
  constructor
  · have inv : (lift (eval₂Hom C a) (X i) (unit_eval C unit)).comp (eval₂Hom (const (X i)) fun j => ratio i (i.succAbove j)) =
        RingHom.id (MvPolynomial (Fin N) R) := by
      refine ringHom_ext (fun r => ?_) fun j => ?_
      · rw [RingHom.comp_apply, eval₂Hom_C, lift_const, eval₂Hom_C, RingHom.id_apply]
      · have := lift_ratio C unit (i.succAbove j)
        rw [other] at this
        rw [RingHom.comp_apply, eval₂Hom_X', RingHom.id_apply, ← this, one, mul_one]
    exact Function.LeftInverse.injective (g := lift (eval₂Hom C a) (X i) (unit_eval C unit)) (RingHom.congr_fun inv)
  · intro y
    obtain ⟨F, rfl⟩ := exists_eval₂_ratio i y
    refine ⟨F.eval₂ C a, ?_⟩
    rw [eval₂_comp_left]
    congr 1
    · exact RingHom.ext fun r => eval₂Hom_C _ _ r
    · funext l
      rw [Function.comp_apply]
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i l
      · rw [one, map_one, ratio_self]
      · rw [other, eval₂Hom_X']

variable (N)

noncomputable def cover : (Space R N).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin (N + 1)) (fun i => Spec (.of (Away (homogeneousSubmodule (Fin (N + 1)) R) (X i))))
    (fun i => Proj.awayι _ (X i) (X_mem i) one_pos)
    (fun x => by
      obtain ⟨i, hi⟩ := exists_chart x
      rw [← Proj.opensRange_awayι _ _ (X_mem i) one_pos] at hi
      exact ⟨i, hi⟩)
    (fun _ => inferInstance)

theorem irreducible [IsDomain R] : IrreducibleSpace (ProjectiveSpectrum (homogeneousSubmodule (Fin (N + 1)) R)) := by
  let η : ProjectiveSpectrum (homogeneousSubmodule (Fin (N + 1)) R) :=
    ⟨⊥, Ideal.isPrime_bot, fun h => X_ne_zero (R := R) (0 : Fin (N + 1))
      (h (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem 0)))⟩
  have dense : closure {η} = Set.univ := Set.eq_univ_of_forall fun y =>
    (ProjectiveSpectrum.le_iff_mem_closure _ η y).mp ((ProjectiveSpectrum.as_ideal_le_as_ideal _ η y).mp bot_le)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← dense]
  exact isIrreducible_singleton.closure

end ProjectiveSpaceSmooth

theorem smooth_proj (R : Type) [CommRing R] (N : ℕ) : SmoothOfRelativeDimension N
    (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} N) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension N) (ProjectiveSpaceSmooth.cover R N) fun (i : Fin (N + 1)) => ?_
  have e : Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos ≫ Space.π R N = Spec.map (CommRingCat.ofHom (HomogeneousCoordinates.const _)) := by
    rw [Space.π, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  change SmoothOfRelativeDimension N (Proj.awayι _ (MvPolynomial.X i) (X_mem i) one_pos ≫ Space.π R N)
  rw [e, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension N)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (RingEquiv.ofBijective _ (ProjectiveSpaceSmooth.bijective_chart R i))).comp
    (ProjectiveSpaceSmooth.smooth_C R N)
  rw [zero_add] at this
  have e' : (RingEquiv.ofBijective _ (ProjectiveSpaceSmooth.bijective_chart R i)).toRingHom.comp MvPolynomial.C =
      HomogeneousCoordinates.const (MvPolynomial.X i) := RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
  rw [CommRingCat.hom_ofHom, ← e']
  exact this

theorem integral_proj (R : Type) [CommRing R] [IsDomain R] (N : ℕ) :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) := by
  have chart (i : Fin (N + 1)) : IsReduced ((ProjectiveSpaceSmooth.cover R N).X i) := by
    have := (RingEquiv.ofBijective _ (ProjectiveSpaceSmooth.bijective_chart R (N := N) i)).symm.toMulEquiv.isDomain
    exact (affine_isReduced_iff (.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i)))).mpr inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨ProjectiveSpaceSmooth.irreducible R N, @IsReduced.of_openCover _ (ProjectiveSpaceSmooth.cover R N) chart⟩

theorem exists_ideal {X P : Scheme.{0}} (e : X ⟶ P) [IsClosedImmersion e] {A : Type} [CommRing A] (x : Spec (.of A) ⟶ P) :
    ∃ 𝔞 : Ideal A, (∀ q : PrimeSpectrum A, x q ∈ Set.range e ↔ 𝔞 ≤ q.asIdeal) ∧
      ∀ (A' : Type) [CommRing A'] (g : A →+* A'),
        (∃ y : Spec (.of A') ⟶ X, y ≫ e = Spec.map (CommRingCat.ofHom g) ≫ x) ↔ 𝔞 ≤ RingHom.ker g := by
  obtain ⟨I, φ, hφ⟩ := (IsClosedImmersion.Spec_iff (R := .of A) (f := Limits.pullback.snd e x)).mp inferInstance
  refine ⟨I, fun q => ?_, fun A' _ g => ⟨?_, fun h => ?_⟩⟩
  · have range : Set.range (Limits.pullback.snd e x) = PrimeSpectrum.zeroLocus (I : Set A) := by
      rw [hφ, Scheme.Hom.comp_base, TopCat.coe_comp, φ.hom.surjective.range_comp]
      exact (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).trans (by rw [Ideal.mk_ker])
    rw [Scheme.Pullback.range_snd] at range
    exact Set.ext_iff.mp range q
  · rintro ⟨y, hy⟩
    obtain ⟨ψ, hψ⟩ := HomogeneousCoordinates.exists_base (Limits.pullback.lift _ _ hy ≫ φ.hom)
    have := Limits.pullback.lift_snd _ _ hy
    rw [hφ, ← Category.assoc, hψ, ← Spec.map_comp] at this
    obtain rfl : ψ.comp (Ideal.Quotient.mk I) = g := congrArg CommRingCat.Hom.hom (Spec.map_injective this)
    intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I g h)) ≫ φ.inv ≫ Limits.pullback.fst e x, ?_⟩
    rw [Category.assoc, Category.assoc, Limits.pullback.condition, hφ, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← Spec.map_comp]
    rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

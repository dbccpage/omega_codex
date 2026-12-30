import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeDeterminedByForms

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties AlgebraicGeometry.ProjSpace

namespace MainClauses.ArithmeticGeometry.AbelGeometry.Projective

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {X : Scheme.{0}} {N : ℕ} (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))

theorem basicOpen_frameUnit (i j : Fin (N + 1)) : X.basicOpen (frameUnit φ i j) = pullbackChart φ i ⊓ pullbackChart φ j := by
  have h := Scheme.preimage_basicOpen φ ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)).hom (ratio R N i j))
  rw [FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_app_awayToSection_eq_zero_of_app_awayToSection_eq_zero.ChartSectionVanishing.ChartExtension.proj_basicOpen_awayToSection_ratio] at h
  exact h.symm.trans (pullbackOverlap_eq_inf φ i j)

theorem iSup_pullbackChart : ⨆ i, pullbackChart φ i = ⊤ :=
  φ.iSup_preimage_eq_top (Proj.iSup_basicOpen_eq_top _ MvPolynomial.X (irrelevant_le_span_X R N))

theorem exists_isClosedImmersion [IsFinite φ] : ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ ProjSpace.π R n = φ ≫ ProjSpace.π R N := by
  obtain ⟨n, e, he, w⟩ := Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType R X (φ ≫ ProjSpace.π R N) (N + 1)
    (pullbackChart φ) (isAffineOpen_pullbackChart φ) (iSup_pullbackChart φ) (frameUnit φ) (frameUnit_self φ) (fun i j k => by
      have h := congrArg (restrictFun (pullbackOverlap_eq_inf φ i j).ge) (frameUnit_cocycle φ i j k)
      rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun] at h
      exact h.symm) (basicOpen_frameUnit φ)
  have : IsProper (e ≫ ProjSpace.π R n) := by rw [w]; infer_instance
  have : IsProper e := IsProper.of_comp e (ProjSpace.π R n)
  exact ⟨n, e, .of_isPreimmersion e e.isClosedMap.isClosed_range, w⟩

theorem isVariety [IsFinite φ] {f : X ⟶ Spec (.of R)} {d : ℕ} (w : φ ≫ ProjSpace.π R N = f) (h : SmoothOfRelativeDimension d f) : IsVariety d f := by
  obtain ⟨n, e, he, w'⟩ := exists_isClosedImmersion φ
  exact ⟨h, n, e, he, w'.trans w⟩

end MainClauses.ArithmeticGeometry.AbelGeometry.Projective

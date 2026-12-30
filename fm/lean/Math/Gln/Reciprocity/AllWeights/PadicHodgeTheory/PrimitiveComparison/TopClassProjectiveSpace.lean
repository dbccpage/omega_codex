import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.TopClassTransfer
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.LocalisationBaseTransfer

theorem sp (R : Type) [CommRing R] (N : ℕ) : UnitarySimilitudeShimura.SP N (ProjSpace.π R N) :=
  ⟨by rw [Functor.π_eq]; exact smooth_proj R N, N, 𝟙 _, inferInstance, Category.id_comp _⟩

theorem connected (R K : Type) [CommRing R] [CommRing K] [IsDomain K] [Algebra R K] (N : ℕ) :
    ConnectedSpace (UnitarySimilitudeShimura.bc (ProjSpace.π R N) (algebraMap R K) : Scheme.{0}) := by
  have e := (ProjSpace.isPullback_map R K N).isoPullback
  have irr := ((isIntegral_iff_irreducibleSpace_and_isReduced _).mp (integral_proj K N)).1
  exact @Function.Surjective.connectedSpace _ _ _ (@IrreducibleSpace.connectedSpace _ _ irr) _ _
    (Scheme.homeoOfIso e).surjective (Scheme.homeoOfIso e).continuous

variable {p : ℕ} [Fact p.Prime]

theorem exists_emb : Nonempty (CharactersWithLocalConditions.Qb →+* Qp p) := ⟨(IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := Qp p)).toRingHom⟩

theorem exists_class_proj {ι : ℤ_[p] →+* PadicComplexIntegers₃ p} {Ω : Type} [CommRing Ω] {φ : ℤ_[p] →+* Ω} (J : EtaleSheafToFunctor.Emb ι φ) (s : CharactersWithLocalConditions.Qb →+* Ω) (N : ℕ) :
    ∃ c : ℕ, ∀ n, ∃ h : PerfectRingCohomology.EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ (ProjSpace.π ℤ_[p] N) φ) (N + N) n, ∀ k : ℕ,
      (p : ℤ_[p]) ^ k • EtaleSheafToFunctor.αf (f := ProjSpace.π ℤ_[p] N) J (N + N) n h = 0 → n ≤ k + c := by
  obtain ⟨ψ⟩ := exists_hom_padic (p := p)
  letI := ψ.toAlgebra
  exact exists_class J s (ProjSpace.isPullback_map (IntLocalizationAtPrime p) ℤ_[p] N) (sp _ N) (integral_proj _ N)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.LocalisationBaseTransfer

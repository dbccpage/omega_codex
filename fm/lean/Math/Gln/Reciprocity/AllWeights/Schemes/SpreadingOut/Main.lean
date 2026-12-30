import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.ClosedSubscheme
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.Smoothness
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.RelativeDimension
import Gln.Reciprocity.AllWeights.Schemes.SpreadingOut.Projective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem Spread.baseChange : Spread.BaseChange := fun R R' _ _ _ n => ⟨_, ProjSpace.isPullback_map R R' n⟩

theorem Spread.proper (n : ℕ) : IsProper (Spread.proj ℚ n) := (inferInstance : IsProper (ProjSpace.π ℚ n))

theorem IsVariety.of_isPullback {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {X Y : Scheme.{0}} {g : X ⟶ Y}
    {f : X ⟶ Spec (.of R')} {f₀ : Y ⟶ Spec (.of R)} {d : ℕ} (h : IsVariety d f₀)
    (square : IsPullback g f f₀ (Spec.map (CommRingCat.ofHom φ))) : IsVariety d f :=
  Spread.of_isPullback Spread.baseChange h square

theorem IsVariety.exists_model {F : Type} [Field F] [CharZero F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ} (h : IsVariety d f) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (_ : Algebra.FiniteType ℚ A) (a : A →+* F) (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of A))
      (g : X ⟶ Y), IsVariety d f₀ ∧ IsPullback g f f₀ (Spec.map (CommRingCat.ofHom a)) :=
  Spread.exists_model Spread.baseChange Spread.proper h

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

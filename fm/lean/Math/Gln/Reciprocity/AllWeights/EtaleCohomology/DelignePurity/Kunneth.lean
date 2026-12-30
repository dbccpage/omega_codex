import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.ExteriorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} {d : ℕ}


theorem exists_box {f : X ⟶ Spec (.of Qb)} (hf : SP d f) {p₁ p₂ : Z ⟶ X} (square : IsPullback p₁ p₂ f f) (i : ℕ) :
    ∃ β : (EtaleCohomologyTheory.W ℓ).H X i →ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H X i →ₗ[ℚ_[ℓ]] (EtaleCohomologyTheory.W ℓ).H Z (2 * i), Function.Injective (TensorProduct.lift β) ∧
      ∀ (a : X ⟶ X) (a' : Z ⟶ Z), a' ≫ p₁ = p₁ ≫ a → a' ≫ p₂ = p₂ ≫ a →
        ∀ x y, (EtaleCohomologyTheory.W ℓ).pull a' (2 * i) (β x y) = β ((EtaleCohomologyTheory.W ℓ).pull a i x) ((EtaleCohomologyTheory.W ℓ).pull a i y) := by
  have h : i + i = 2 * i := by omega
  refine ⟨LinearMap.BilinMap.baseChange ℚ_[ℓ] (KunnethInjective.exteriorProductPadicInt p₁ p₂ h), KunnethInjective.injective_lift_exteriorProductPadicInt hf square h,
    fun a a' h₁ h₂ => ?_⟩
  change ∀ x y : EtaleCohomologyTheory.RationalAdicCohomology ℓ X i, (integralCohomologyPullback ℓ a' (2 * i)).baseChange ℚ_[ℓ]
      (LinearMap.BilinMap.baseChange ℚ_[ℓ] (KunnethInjective.exteriorProductPadicInt p₁ p₂ h) x y) =
    LinearMap.BilinMap.baseChange ℚ_[ℓ] (KunnethInjective.exteriorProductPadicInt p₁ p₂ h) ((integralCohomologyPullback ℓ a i).baseChange ℚ_[ℓ] x)
      ((integralCohomologyPullback ℓ a i).baseChange ℚ_[ℓ] y)
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul c x =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul c' y =>
      simp only [LinearMap.BilinMap.baseChange_tmul, LinearMap.baseChange_tmul, integralCohomologyPullback, KunnethInjective.pull_exteriorProductPadicInt h₁ h₂]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

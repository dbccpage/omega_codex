import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces

open ChangeOfWeight Classicality Classicality.T

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
def YExtOf : Prop := NormsNatural → ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk =>
  ∀ (𝒢 Δ Tp Y : Type) [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
    (𝔇 : PatchedFunctor A Δ Tp U) φ ε (A₀ : Subring A) (y : A), IsPatchedFunctor Pk.𝒟 P 𝒜 ℬ e 𝔇 φ ε → (∀ a, η a ∈ A₀) →
    (∀ o, algebraMap O A o ∈ A₀) → (∀ x : A, ∃ x₀ ∈ A₀, ∃ x₁, x = x₀ + y * x₁) → y ∈ J → TruncatedPolynomialCoefficientExtension 𝔇 y A₀
end IntegralDuality

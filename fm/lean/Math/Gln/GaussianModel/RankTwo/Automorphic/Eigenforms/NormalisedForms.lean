import Gln.GaussianModel.RankTwo.Statement

namespace Automorphic
open NumberField IsDedekindDomain MeasureTheory RankTwoForms.Statement Matrix.GeneralLinearGroup
variable {F : Type} [Field F] [NumberField F]

def Normalised (f : Eigenform F) : Prop := let X := AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F
  ∃ (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : μ.IsAddHaarMeasure) (ψ : AddChar X Circle), Continuous ψ ∧
    ∫ x, f.φ (upperRightHom x.out) * ψ x ∂μ ≠ 0 ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → ∃ x, ‖x‖ ≤ v.asIdeal.absNorm ∧ ψ (adeleAt v x) ≠ 1

end Automorphic

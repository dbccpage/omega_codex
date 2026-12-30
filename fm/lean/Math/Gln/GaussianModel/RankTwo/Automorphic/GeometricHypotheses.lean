import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.NormalisedForms
import Gln.GaussianModel.RankTwo.BaseField.Existence.Defs

namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers RayClassTheory
open RankTwoForms.Statement (Eigenform)

def FormsHaveCoverTraces (D : RankTwoForms.Datum) : Prop := D.HasBase → ∃ (τ : Maass.Scale) (L : Lin) (_ : World L) (_ : Integers.Large L) (W : Maass.AllFields τ L) (Γ : Ground W),
  ∀ f : Eigenform D.F, Normalised f → f.level ∣ D.N → ∃ (Z : Flow) (N : Cover Γ.Θ Z) (P : RayClassTheory.Part (primeDiv W D.emb) N)
    (ρ : P.S →ₜ* Matrix.unitaryGroup (Fin 2) ℂ), ∀ᶠ v in .cofinite, (ρ (P.Fr v)).1.trace = f.α v + f.β v

end Automorphic

import Gln.GaussianModel.RankTwo.Statement
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes

namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers Maass.Legs NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]

def HasGalois {n : ℕ} (f : Fin n → RankTwoForms.Statement.Eigenform F) : Prop :=
  ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L) (div : HeightOneSpectrum (𝓞 F) → L.Div)
    (Z : Flow) (N : Cover Θ Z) (S : Subgroup Z) (ρ : Fin n → S →ₜ* Matrix.unitaryGroup (Fin 2) ℂ),
    Factors Θ.primes div ∧ Z.Lie ∧ IsOpen (S : Set Z) ∧ S.index = Module.finrank ℚ F ∧
      (∀ i (V : Submodule ℂ (Fin 2 → ℂ)), (∀ u, ∀ x ∈ V, (ρ i u).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
      ∀ᶠ x in likely Θ.primes, ∀ v, Selects Θ.primes div x.1 x.2 v → ∃ u : S, u.1 ∈ N.act.periods x.2 ∧ Z.pos u = Real.log v.asIdeal.absNorm ∧
        ∀ i, (ρ i u).1.trace = (f i).α v + (f i).β v ∧ (ρ i u).1.det = (f i).α v * (f i).β v

def GaloisClaim : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (f : Fin n → RankTwoForms.Statement.Eigenform F), HasGalois f

end Automorphic

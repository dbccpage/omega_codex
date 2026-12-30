import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport

set_option autoImplicit false

open NumberField IsDedekindDomain

namespace MainClauses.ArithmeticGeometry

def IsLevel {x : WeilDeligneTheory.Pt} {r : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r) (N : CharactersWithLocalConditions.Fld) : Prop :=
  TotallyRealModularity.EllipticConductor.Lev x N ∧ ∀ g : x.W, (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal N → V.ρ g = 1

def IsArtinExponent {x : WeilDeligneTheory.Pt} {r : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r) (a : ℕ) : Prop :=
  (∃ N, IsLevel V N) ∧ ∀ N, IsLevel V N → (a : ℂ) = TotallyRealModularity.EllipticConductor.artin x N (WeilDeligneTheory.ch V.ρ) + Module.finrank ℂ V.inv - Module.finrank ℂ V.invN

def HasArtinConductor {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (C : ℝ) : Prop :=
  ∃ a : HeightOneSpectrum (𝓞 F) → ℕ, (Function.support a).Finite ∧
    (∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → IsArtinExponent (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom) (a v)) ∧
    C = ((discr F).natAbs ^ r * ∏ᶠ v, Ideal.absNorm v.asIdeal ^ a v : ℕ)

def ArtinConductor : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (D : LocalFactors F) (w : ℤ) T C η Λ, IsSerreFactors σ R D w → IsCompleted D w T C η Λ → HasArtinConductor σ R C

end MainClauses.ArithmeticGeometry

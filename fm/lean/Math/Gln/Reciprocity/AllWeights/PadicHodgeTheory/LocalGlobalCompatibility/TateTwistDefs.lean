import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Defs

open NumberField Matrix

noncomputable section

namespace ReciprocityAllWeights.LocalGlobalCompatibility

def kappa (ℓ : ℕ) [Fact ℓ.Prime] (g : CharactersWithLocalConditions.G) : PadicAlgCl ℓ := algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter CharactersWithLocalConditions.Qb ℓ g.toRingEquiv)

def IsTwist {F : CharactersWithLocalConditions.Fld} {ℓ r : ℕ} [Fact ℓ.Prime] (m : ℤ) (R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∀ g, (R' g).val = (kappa ℓ (g.restrictScalars ℚ))⁻¹ ^ m • (R g).val

def IsTateTwistWeilDeligne {x : WeilDeligneTheory.Pt} {E : Type} [Field E] {r : ℕ} (m : ℤ) (V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) : Prop :=
  V'.N = V.N ∧ ∀ g, V'.ρ g = ((GaloisComparison.qq x.k x.P : E) ^ WeilDeligneTheory.deg x.k x.P g)⁻¹ ^ m • V.ρ g

def IsUnramifiedWeilDeligne {x : WeilDeligneTheory.Pt} {E : Type} [Field E] {r : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) : Prop :=
  V.N = 0 ∧ ∀ g : WeilDeligneTheory.WW x.k x.P, g.val ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → V.ρ g = 1

end ReciprocityAllWeights.LocalGlobalCompatibility

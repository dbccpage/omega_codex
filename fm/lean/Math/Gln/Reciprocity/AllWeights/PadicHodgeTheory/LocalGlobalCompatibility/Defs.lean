import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Statement

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))

def HasWeights (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (h : Multiset ℤ) : Prop :=
  ∃ (x : Module.Basis (Fin r) ℂ_[ℓ] (Fin r → ℂ_[ℓ])) (a : Fin r → ℤ), Finset.univ.val.map a = h ∧
    ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ s : Gal(CharactersWithLocalConditions.Qb/F), (∀ y, e (s y) = g (e y)) ∧ ∀ j,
      (R s).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => UniformSpace.Completion.map g (x j i)) =
        (algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val)⁻¹ ^ a j • x j

def IsCrystalline (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : Prop :=
  Submodule.span (PeriodRing ℓ) {d : Fin r → PeriodRing ℓ | monodromy ℓ (Fin r) d = 0 ∧
    ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g d = d} = ⊤

end ReciprocityAllWeights.LocalGlobalCompatibility

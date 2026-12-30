import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))

def IsEachPure (w : ℕ) : Prop := ∀ v : HeightOneSpectrum (𝓞 k), (ℓ : 𝓞 k) ∈ v.asIdeal →
  ∀ V, IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ) V → ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w

def IsPotentiallySemistable (v : HeightOneSpectrum (𝓞 k)) : Prop := ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
  (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV k v).P ↔ ‖e z‖ < 1) ∧ Nonempty (Frame fun g => matrixOf ρ (Periods.restrict e g))

end

def EachIsPure : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (r w : ℕ)
  (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → HasWeight ρ w → IsEachPure ρ w

def ExistenceIsLocal : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
  (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (v : HeightOneSpectrum (𝓞 k)),
  IsPotentiallySemistable ρ v → ∃ V, IsFontaine (WeilDeligneTheory.ptV k v) (matrixOf ρ) V

end ReciprocityAllWeights.EtaleCohomologyOfVarieties

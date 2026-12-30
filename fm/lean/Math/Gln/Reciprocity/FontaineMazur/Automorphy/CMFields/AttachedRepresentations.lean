import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Characters
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.AlmostAllPrimes
import Gln.Reciprocity.FontaineMazur.Automorphy.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Main

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]

variable (F) in
noncomputable abbrev galois : Subgroup CharactersWithLocalConditions.G := (inclusion CharactersWithLocalConditions.Qb F).range

variable (F) in
theorem galois_eq : galois F = CharactersWithLocalConditions.Gal F :=
  Subgroup.ext fun g => ⟨fun ⟨h, e⟩ => e ▸ h.commutes, fun h => mem_range_inclusion h⟩

def IsAttached (σ : PadicAlgCl ℓ →+* ℂ) (w : ℕ) (τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) (π : AutomorphicRepresentationsGL.UC F) : Prop :=
  ∃ Z : Completion.System F, Matches σ w τ Z ∧ ∀ᶠ v in cofinite, Equations.HasSatake v π.1.2 (Z v)

theorem isComplete [Borrowed] [Correspondence] [Modularity] (σ : PadicAlgCl ℓ →+* ℂ) : IsComplete σ cuspidal :=
  isLocalLanglands.toIsSystem.isComplete (pureRepresentationsAreAutomorphic.matchesAll σ isLocalLanglands)

end FontaineMazurTheory.Automorphy.CMFields

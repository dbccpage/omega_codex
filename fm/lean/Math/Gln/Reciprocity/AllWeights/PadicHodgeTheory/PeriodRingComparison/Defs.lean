import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

open TensorProduct FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev FontaineRing : Type := PadicAlgCl ℓ ⊗[ℤ_[ℓ]] PadicHodge.Bst ℓ

variable {ℓ}

structure IsToFontaine (α : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] FontaineRing ℓ) : Prop where
  act : ∀ (g : PadicHodge.Γ ℓ) x, α (act g x) = PadicHodge.algClosureTensorMap (PadicHodge.σS g) (α x)
  frob : ∀ x, α (frob ℓ x) = PadicHodge.algClosureTensorMap PadicHodge.φS (α x)
  der : ∀ x, PadicHodge.BstMonodromy.baseChange (PadicAlgCl ℓ) (α x) = -(ℓ : PadicAlgCl ℓ) • α (der ℓ x)

structure IsFromFontaine (β : FontaineRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ) : Prop where
  act : ∀ (g : PadicHodge.Γ ℓ) x, β (PadicHodge.algClosureTensorMap (PadicHodge.σS g) x) = act g (β x)
  frob : ∀ x, β (PadicHodge.algClosureTensorMap PadicHodge.φS x) = frob ℓ (β x)
  der : ∀ x, der ℓ (β x) = -(ℓ : PadicAlgCl ℓ) • β (PadicHodge.BstMonodromy.baseChange (PadicAlgCl ℓ) x)

end ReciprocityAllWeights.LocalGlobalCompatibility

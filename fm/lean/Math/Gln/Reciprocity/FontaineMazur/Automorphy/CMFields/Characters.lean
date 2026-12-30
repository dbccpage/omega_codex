import Mathlib

open Topology

namespace FontaineMazurTheory.Automorphy.CMFields

structure IsFiniteCharacter {G k : Type} [Group G] [TopologicalSpace G] [Field k] (H : Subgroup G) (χ : G → k) : Prop where
  zero : ∀ g ∉ H, χ g = 0
  one : ∀ᶠ g in 𝓝 1, χ g = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g * χ h

end FontaineMazurTheory.Automorphy.CMFields

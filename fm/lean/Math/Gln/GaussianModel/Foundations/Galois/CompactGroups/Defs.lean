import Mathlib

namespace GaussianFoundations.Galois
open Function

class GroupFacts : Prop where
  split {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ) :
    Continuous p → IsOpenMap p → Surjective p → IsCompact (p.ker : Set Z) →
      ∃ s : Multiplicative ℝ →* Z, Continuous s ∧ (∀ t, p (s t) = t) ∧ ∀ t g, p g = 1 → Commute (s t) g
  compact {Z Γ : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] (p : Z →* Γ) :
    Continuous p → IsOpenMap p → Surjective p → IsCompact (p.ker : Set Z) → CompactSpace Z

end GaussianFoundations.Galois

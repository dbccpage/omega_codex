import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLattices

open Polynomial

namespace FontaineMazurTheory.DeRham.Kummer

def CoversDisc {O Γ β : Type} [CommRing O] (𝔭 : Ideal O) (A Δ : ℕ) (Y : ℕ → Submodule O (β → O[X])) (z : Γ → O)
    (𝔡 : ℕ) (π : Γ → β → Γ) : Prop :=
  ∃ (b : ℕ) (r : O), r ∈ 𝔭 ^ b ∧ r ∉ 𝔭 ^ (b + 1) ∧ 𝔡 ≤ b ∧ b + 𝔡 = Δ + A ∧ Jet.Covers 𝔭 A (Jet.disc 𝔭 z r) Y π

end FontaineMazurTheory.DeRham.Kummer

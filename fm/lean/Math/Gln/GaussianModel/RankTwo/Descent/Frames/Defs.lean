import Gln.GaussianModel.MaassForms.Variety.Defs

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter
variable {Ω : Lin} [Tensor Ω]

namespace Variety
variable (V : Variety Ω (Fin 2))

structure IsPad (t : Finset (Sys Ω × ℝ)) (z ε : ℝ) (T : Sys Ω) (κ : ℝ) : Prop where
  box : ∃ B, Height.IsBox V.height B (fun _ => z) ε ε ∧ ∏ i, B i = T
  pos : 0 < κ
  hull : ∀ p ∈ t, p.1.Over V.const V.field → 0 ≤ p.2 → |(T * p.1).hull V.const (p.2 * κ) / κ - V.hull p.1 (fun _ => z) p.2| ≤ ε

def pads (z : ℝ) : Filter (Sys Ω × ℝ) := ⨅ (q : Finset (Sys Ω × ℝ) × ℝ) (_ : 0 < q.2), 𝓟 {p | V.IsPad q.1 z q.2 p.1 p.2}

end Variety

variable (k : SubField Ω) (ε : ℝ)

def Sys.Turns (X Y : Sys Ω) : Prop := ∃ Θ N A, k Θ ∧ IsPacking Θ ∧ sys N A = X ∧ sys (turn Θ N) (turn Θ A) = Y

def Sys.Embeds (X Y : Sys Ω) : Prop := ∃ Q Z, k Q ∧ Q ≠ ⊥ ∧ Turns k (Y * sys Q ⊥) Z ∧ Incl k ε X Z

structure SysEmbedding (R : Set Site) (N A N' A' : Ω.Sub Unit) where
  (Q Q' : Ω.Sub Unit)
  Θ : Ω.Sub (Unit ⊕ Unit)
  packing : IsPacking Θ
  const : k Q ∧ k Q' ∧ k Θ
  pos : 0 < rk Q ∧ 0 < rk Q'
  indep : Indep N Q ∧ Indep A Q ∧ Indep N' Q' ∧ Indep A' Q'
  off : On Rᶜ N ∧ On Rᶜ A ∧ On Rᶜ Q ∧ On Rᶜ N' ∧ On Rᶜ A' ∧ On Rᶜ Q' ∧ On Rᶜ Θ
  le : N ⊓ Q ≤ turn Θ (N' ⊓ Q')
  near : dist (N ⊓ Q ⊓ A) (N ⊓ Q ⊓ turn Θ A') ≤ ε * (exc N' A' * rk Q')
  generates : exc (turn Θ (N' ⊓ Q')) (N ⊓ Q ⊔ turn Θ A') ≤ ε * (exc N' A' * rk Q')

def Sys.Spanned (k : SubField Ω) (ρ ε δ : ℝ) (X Y : Sys Ω) : Prop := ∀ (S T R : Set Site) (N A N' A' : Ω.Sub Unit), R.Countable → S ⊆ R → Disjoint R T →
  On S N → On S A → On T N' → On T A' → sys N A = X → sys N' A' = Y → ∃ U K, k U ∧ k K ∧ U ≤ N' ∧ K ≤ N ⊓ N' ∧ On Rᶜ U ∧ On (S ∪ T) K ∧
    rk U ≤ ρ * exc N' A' ∧ exc K (A ⊔ A') ≤ ε * (exc N A * exc N' A') ∧ exc (N ⊓ N') (N ⊓ U ⊔ K) ≤ δ * (exc N A * exc N' A')

end Maass

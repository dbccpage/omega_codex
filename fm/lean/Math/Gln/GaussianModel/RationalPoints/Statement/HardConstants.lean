import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Flag.Finite

noncomputable section
namespace GaussianFoundations.Points
open Equiv Filter MeasureTheory ProbabilityTheory
variable (L : Lin) [World L]

structure HardFlag (C : ℝ) (n : ℕ) where
  R : ℕ
  le : n ≤ R
  H : Perm (Fin R) → L.Sub Unit
  const (π) : Neutral (H π)
  direct : ∑ π, rk (H π) = 1
  proj : Perm (Fin R) → L.M →+ L.M
  proj_mem (π x) : (fun _ => proj π x) ∈ H π
  sum_proj (x) : ∑ π, proj π x = x
  F : Flag (L.Sub Unit)
  const_F (u) : Neutral (F u)
  finite : F.IsFinite
  levels : F.LawSupportedIn (.Icc 0 1)
  bits (A B : Flag (L.Sub (Fin R → Bool))) : (∀ u, A u = (F u).pow _) →
    (∀ u x, x ∈ A u ↔ (fun b => ∑ π, proj π (x (b ∘ π))) ∈ B u) → Flag.d2 A B / √(2 ^ R) ≤ C / √n
  lowers (i j u) : ∀ x ∈ F u, (fun _ => ∑ π with π i = j, proj π (x ())) ∈ F (u - C / √R)
  gap (Φ : (Perm (Fin R) → ℝ) → Flag (L.Sub Unit)) : (∀ f u, Φ f u = Finset.sup {π | u ≤ f π} H) →
    let f (ξ : Bool × Fin R × Fin n → ℝ) (π : Perm (Fin R)) := (∑ i, ∑ a, ξ (false, i, a) * ξ (true, π i, a)) / √R
    √n / C ≤ ∫ ξ, (-Flag.pair F (Φ (f ξ)) - Flag.pair F (Φ (-f ξ))) ∂.pi fun _ => gaussianReal 0 1

def Hard : Prop := ∃ C > 0, ∀ᶠ n in atTop, Nonempty (HardFlag L C n)

end GaussianFoundations.Points

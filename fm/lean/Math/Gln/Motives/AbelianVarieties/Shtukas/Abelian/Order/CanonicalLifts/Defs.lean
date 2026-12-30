import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial Filter

def Plain (P : ℤ[X]) (σ : GalQ) : Prop := ∀ a : Qbar, aeval a P = 0 → σ a = a

def Generates {h c₀} (H : Frames h c₀) : Prop :=
  ∀ {I : Index} {g : ℕ} (w : I → Weil h c₀) (F V : I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), I.Moderate (fun i => (w i).p) →
    HasModerateEntries F → HasModerateEntries V → (∀ᶠ i in I.𝒰, aeval (F i) (w i).P = 0 ∧ F i * V i = (w i).p) →
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → I → Matrix (HomologyBasisIndex g) (HomologyBasisIndex (8 * h)) ℤ), (∀ k, HasModerateEntries (f k)) ∧ ∀ᶠ i in I.𝒰,
      (∀ k, F i * f k i = f k i * (H.D (w i)).F) ∧ ∃ s : κ → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex g) ℤ, ∑ k, f k i * s k = 1

end ShtukaTheory.Abelian.Order

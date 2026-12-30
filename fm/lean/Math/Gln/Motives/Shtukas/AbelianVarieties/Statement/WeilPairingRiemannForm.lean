import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli

namespace ShtukaTheory.Abelian
open Matrix

def Moduli.Pairing {ℓ : ℕ} [Fact ℓ.Prime] (M : Moduli ℓ) : Prop :=
  ∀ {g : ℕ} {x : Fin (M.family g).m → Qbar} (e : Qbar →+* ℂ) {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ}, 0 < g → (M.family g).IsPointOfBase x →
    (∀ a b, (inner ℂ ((M.family g).period (e ∘ x) a) ((M.family g).period (e ∘ x) b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) →
    ∃ c : ℤ_[ℓ], ((M.family g).betti x e)ᵀ * J (Fin g) ℤ_[ℓ] * (M.family g).betti x e = c • intMat ℤ_[ℓ] ψ

end ShtukaTheory.Abelian

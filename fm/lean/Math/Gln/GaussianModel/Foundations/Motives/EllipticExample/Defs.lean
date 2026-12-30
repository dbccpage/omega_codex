import Gln.GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives
open Polynomial WeierstrassCurve Affine Matrix

def tateModule (ℓ : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {P | P 0 = 0 ∧ ∀ n, ℓ • P (n + 1) = P n}
  zero_mem' := by simp
  add_mem' h h' := by simp [h.1, h.2, h'.1, h'.2]
  neg_mem' h := by simp [h.1, h.2]

def frobeniusTrace (W : Affine ℤ) (p : ℕ) : ℤ := p + 1 - Nat.card (W⁄(ZMod p)).Point

open Classical in
structure System.IsTate {ℓ : ℕ} [Fact ℓ.Prime] (S : System ℓ 2) (W : Affine ℤ) : Prop where
  β : S.β = 1 / 2
  χ (p : ℕ) : S.χ p = X ^ 2 - C (frobeniusTrace W p) * X + C (p : ℤ)
  ρ : ∃ e : (Fin 2 → ℤ_[ℓ]) ≃+ tateModule ℓ (W⁄Qbar).Point, ∀ σ : GalQ, ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], S.ρ σ = M.map (↑) ∧
    ∀ v n, Point.map (W' := W) σ.toAlgHom ((e v).1 n) = (e (M *ᵥ v)).1 n

end GaussianFoundations.Motives

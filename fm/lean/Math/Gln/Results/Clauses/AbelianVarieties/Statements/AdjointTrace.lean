import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix Polynomial

def St_adjoint_trace : Prop := ∀ (P : ℤ[X]) (Q j : ℕ) (a b : ℤ), P.Monic → 0 < Q → ∃ U : ℚ[X], ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (Ψ F : Matrix (Fin n) (Fin n) k), Ψ.det ≠ 0 → Fᵀ * Ψ * F = Q • Ψ →
  F.charpoly = P.map (Int.castRingHom k) → ∃ u : Matrix (Fin n) (Fin n) k, (a • 1 + b • F ^ j)ᵀ * Ψ * (a • 1 + b • F ^ j) = Ψ * u ∧ (-u).charpoly = U.map (algebraMap ℚ k) ∧ u.trace = n * ((a : k) ^ 2 + (b : k) ^ 2 * (Q : k) ^ j) + 2 * a * b * (F ^ j).trace

end MainClauses.AbelianCuspForms

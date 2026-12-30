import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

open Matrix MvPolynomial

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

variable {n m : ℕ} (k : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ)

def IsAlgebraic : Prop := ∀ i j, (fun g => (r g).val i j) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n)

def IsSymmetricPower : Prop := ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Fin n) ℂ k,
  ∀ g x, (e ((r g).val *ᵥ x)).val = aeval (fun j => ∑ i, g.val i j • X i) (e x).val

def IsExteriorPower : Prop := ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] ⋀[ℂ]^k (Fin n → ℂ), ∀ g x, e ((r g).val *ᵥ x) = exteriorPower.map k g.val.mulVecLin (e x)

def IsAdjoint : Prop := ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] LinearMap.ker (traceLinearMap (Fin n) ℂ ℂ), ∀ g x, (e ((r g).val *ᵥ x)).val = g.val * (e x).val * g⁻¹.val

def HasDegree (d : ℤ) : Prop := ∀ (z : ℂ) (g : GL (Fin n) ℂ), z ≠ 0 → g.val = z • 1 → (r g).val = z ^ d • 1

def Named (n m₀ : ℕ) (d : ℤ) (P : ∀ {m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop) : Prop :=
  (∃ r : GL (Fin n) ℂ →* GL (Fin m₀) ℂ, P r) ∧ ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), P r → m = m₀ ∧ IsAlgebraic r ∧ HasDegree r d

def Examples : Prop := ∀ n k : ℕ, Named n (n.multichoose k) k (IsSymmetricPower k) ∧ Named n (n.choose k) k (IsExteriorPower k) ∧ Named n (n * n - 1) 0 IsAdjoint

end MainClauses.ArithmeticGeometry.FunctorialOperations

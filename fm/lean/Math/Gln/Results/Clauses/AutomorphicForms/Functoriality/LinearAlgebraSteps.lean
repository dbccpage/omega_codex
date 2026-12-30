import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations

set_option autoImplicit false

open Matrix Complex

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

def St_blocks : Prop := ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (m : ℕ) (r : K →* GL (Fin m) ℂ), Continuous r →
  (∃ (r₀ : K →* unitaryGroup (Fin m) ℂ) (T : GL (Fin m) ℂ), Continuous r₀ ∧ ∀ a, r a = T * Unitary.toUnits (r₀ a) * T⁻¹) ∧
  ∀ (γ : ℝ → K) (h : ℂ → Matrix (Fin m) (Fin m) ℂ), (∀ t a, γ t * a = a * γ t) → (∀ z z', h (z + z') = h z * h z') → (∀ p q, Differentiable ℂ fun z => h z p q) →
    (∀ t : ℝ, h (t * I) = (r (γ t)).val) →
    (∃ (s : ℕ) (d : Fin s → ℕ) (y : Fin s → ℝ) (T : ∀ j, K →* unitaryGroup (Fin (d j)) ℂ), (∀ j, Continuous (T j)) ∧ ∑ j, d j = m ∧
      ∀ a z, ((r a).val * h z).trace = ∑ j, exp (z * y j) * (T j a).val.trace) ∧
    ((∀ z, ∃ c : ℂ, h z = c • 1) → ∃ y : ℝ, ∀ z, h z = exp (z * y) • 1)

structure St_alg : Prop where
  semisimple : ∀ (G : Type) [Group G] (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (ρ : G →* GL (Fin n) ℂ), IsAlgebraic r →
    SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (ρ g).val) → SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (r (ρ g)).val)
  charpoly : ∀ (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) g g', IsAlgebraic r → g.val.charpoly = g'.val.charpoly → (r g).val.charpoly = (r g').val.charpoly
  newton : ∀ (n : ℕ) (M M' : Matrix (Fin n) (Fin n) ℂ), (∀ j : ℕ, (M ^ j).trace = (M' ^ j).trace) → M.charpoly = M'.charpoly
  comp : ∀ (n m l : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ), IsAlgebraic r → IsAlgebraic r' → IsAlgebraic (r'.comp r)
  dense : ∀ f ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2), (∀ g : GL (Fin 2) ℂ, g.val ∈ specialUnitaryGroup (Fin 2) ℂ → f g = 0) → ∀ g : GL (Fin 2) ℂ, g.val.det = 1 → f g = 0

end MainClauses.ArithmeticGeometry.FunctorialOperations

import Gln.GaussianModel.MaassForms.Adelic.Defs
import Gln.GaussianModel.MaassForms.Statement

namespace Maass.Automorphic
open Adelic Statement

def Lists (N : ℕ) (a : ℕ → ℂ) (b : ℕ → ℝ) : Prop := ∀ p, p.Prime → (b p : ℂ) = if p ∣ N then 0 else a p

class Series : Prop where
  bounded {N f} : N ≠ 0 → IsCuspForm N f → ∃ C, ∀ z, ‖f z‖ ≤ C
  rankin {N f a b} : N ≠ 0 → IsEigenform N f a → Lists N a b → (∃ C, ∀ p, p.Prime → |b p| ≤ C) → MeanSquareOne b
  riemann {N f a b} : N ≠ 0 → IsEigenform N f a → Lists N a b → PartialRH b → ObeysRiemann a

class Lifts : Prop where
  out {N f a} (ℓ : ℕ) [Fact ℓ.Prime] : ℓ ∣ N → ¬ℓ ^ 2 ∣ N → IsNewform N f a → ∃ F : Form ℓ, Lists N a F.a

theorem riemann [Series] [Lifts] (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F : Form ℓ), PartialRH F.a) : Riemann := fun N ℓ p d n f a k => by
  have := Fact.mk p
  obtain ⟨F, l⟩ := Lifts.out ℓ d n k
  exact Series.riemann (by rintro rfl; simp at n) k.toIsEigenform l (h ℓ F)

end Maass.Automorphic

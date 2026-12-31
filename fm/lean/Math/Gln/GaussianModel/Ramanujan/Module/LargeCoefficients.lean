import Gln.GaussianModel.Ramanujan.LengthCategory.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Finiteness.Defs

namespace RamanujanBound
open CategoryTheory Limits
open scoped ENNReal

class BigLength (R : Type) [Ring R] where
  elen : ModuleCat.{0} R → ℝ≥0∞
  elength_zero {M : ModuleCat.{0} R} : IsZero M → elen M = 0
  elength_add (S : ShortComplex (ModuleCat.{0} R)) : S.ShortExact → elen S.X₂ = elen S.X₁ + elen S.X₃
  elength_le_iSup_fg (M : ModuleCat.{0} R) : elen M ≤ ⨆ (N : Submodule R M) (_ : N.FG), elen (.of R N)
  elength_pi_le (M : ℕ → ModuleCat.{0} R) : elen (.of R (∀ n, M n)) ≤ ∑' n, elen (M n)
  elength_le_iSup_quot (M : ModuleCat.{0} R) (N : ℕ → Submodule R M) : Antitone N → ⨅ n, N n = ⊥ → elen M ≤ ⨆ n, elen (.of R (M ⧸ N n))
  elength_limOne_le (M : ℕ → ModuleCat.{0} R) (f : ∀ n, M (n + 1) →ₗ[R] M n) :
    elen (.of R ((∀ n, M n) ⧸ (LinearMap.pi fun n => .proj (φ := fun n => M n) n - f n ∘ₗ .proj (φ := fun n => M n) (n + 1)).range)) ≤
      ∑' n, elen (.of R (M n ⧸ (f n).range))

export BigLength (elen elength_zero elength_add elength_le_iSup_fg elength_pi_le elength_le_iSup_quot elength_limOne_le)

end RamanujanBound

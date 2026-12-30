import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Defs
import Gln.GaussianModel.RankTwo.TameSystems.Limit.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf Algebraicity₂

variable {K F : Ground} {e : K.Hom F}

structure Shared₃ (O : Origin₃ K) (Q : Residue e) (α : F.S.SystemClass₂) (δ : ℝ) (E : Multiset Member) (C k : ℕ) where
  u : ℕ → ℕ
  pos (n) : 0 < u n
  top : Tendsto u (hyperfilter ℕ) atTop
  s : ℕ
  le_s : k ≤ s
  s_le : s ≤ k ^ C
  G : ℕ → Sys (Fun Q.N.k)
  converges : (Q.N.S.V.family.scale u).Converges G
  size : ∃ r, ∀ᶠ n in hyperfilter ℕ, (G n).size ≤ r * (G n).rank
  norm : (Q.N.S.V.family.scale u).NormLe G (C * s)
  variation {β : ℝ} (p : 0 < β) : C * β ≤ 1 → (O.map Q.base).variation ⟨E, β, p⟩ u G ≤ C * β + 1 / k
  far : ∀ᶠ n in hyperfilter ℕ, ∃ P, Nef P ∧ ‖P - α‖ ≤ δ ∧ ‖(s * u n : ℝ)⁻¹ • Q.near.cl (Q.N.S.cls (G n)) - Q.far.cl P‖ ≤ 1 / k

end RankTwoForms

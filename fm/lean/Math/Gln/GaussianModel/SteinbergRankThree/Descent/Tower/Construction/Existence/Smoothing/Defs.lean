import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf Nagata

structure Smooth₃ {F : Ground} (O : Origin₃ F) (E : Multiset Member) (C : ℕ) (Z : Finset ℕ) (s : ℝ) (lam : F.S.SystemClass₂) where
  u : ℕ → ℕ
  pos (i) : 0 < u i
  top : Tendsto u (hyperfilter ℕ) atTop
  G : ℕ → Sys (Fun F.k)
  norm : (fam F u).NormLe G (C * s)
  terms : HasTerms ((fam F u).cls G) fun _ => s • lam
  variation {z : ℕ} (p : 0 < (z : ℝ)⁻¹) : z ∈ Z → O.variation ⟨E, _, p⟩ u G ≤ C * Z.card / √z

end RankTwoForms.Hybrid

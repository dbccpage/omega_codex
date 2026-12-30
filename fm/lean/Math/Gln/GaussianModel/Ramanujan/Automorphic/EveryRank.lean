import Gln.GaussianModel.Ramanujan.Automorphic.Main
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.GL2

namespace RamanujanBound.Cusp
open RamanujanBound.Statement

theorem ramanujan_two (old : RankTwoForms.Statement.Claims) : Ramanujan 2 := fun E _ _ v φ α c s => by
  obtain ⟨f, level, p, q⟩ := exists_eigenform c s
  exact Fin.forall_fin_two.2 (p ▸ q ▸ (old E f).2.1 v level)

theorem beyond [LocalLaw] (old : RankTwoForms.Statement.Claims) (n : ℕ) : RamanujanBeyondDegreeOne n := by
  obtain rfl | ne := eq_or_ne n 2
  exacts [fun E _ _ v φ α c s _ => ramanujan_two old E v φ α c s, beyond_of_ne_two ne]

theorem ramanujan [LocalLaw] (old : RankTwoForms.Statement.Claims) (n : ℕ) : QuadraticBaseChange n → Ramanujan n := ramanujan_of_beyond (beyond old n)

end RamanujanBound.Cusp

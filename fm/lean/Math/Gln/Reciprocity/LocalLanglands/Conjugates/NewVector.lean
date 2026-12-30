import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLinearForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.GaussianModel.RankTwo.LocalFactorComparison

set_option autoImplicit false

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex

theorem newVector : St_newVector := fun x n ρ pos g => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  refine ⟨fun gen => ?_, fun ⟨y, ne, fix⟩ => FixedLinearForms.spherical g.1 ne fix fun z => UnitaryBaseChange.UQ.sph_line ρ g y z ne fix⟩
  obtain ⟨π, rfl⟩ := (GeneralLinearForms.LocalLanglandsComparisonSteps.s_good x _).1 pos ρ g
  obtain ⟨-, ⟨p, i, hi⟩, h⟩ := Collection.Top.localFactors x
  obtain ⟨-, ⟨a, ε, par, l⟩, -, h⟩ := h p i hi
  obtain ⟨c, level, -⟩ := (h a ε par l).level m π gen
  exact FixedLinearForms.new g.1 ((level c).trans (by simp))

end LocalLanglandsTheory.ConjugatesUnderAutComplex

import Gln.GaussianModel.RankTwo.Automorphic.Defs

namespace Automorphic

def Tempered.Stable {F : Type} [Field F] [NumberField F] (A : Tempered F) : Prop := ∀ ψ : Hecke F, ∃ B : Tempered F, ∀ᶠ v in .cofinite,
  B.α v + B.β v = ψ.χ v.asIdeal * (A.α v + A.β v) ∧ B.α v * B.β v = ψ.χ v.asIdeal ^ 2 * (A.α v * A.β v)

end Automorphic

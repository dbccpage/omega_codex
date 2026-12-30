import Gln.GaussianModel.LanglandsGroup.Transfer
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardFieldExists
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.LanglandsGroup.Models.Defs

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers

variable {L : Lin} [World L]

theorem Equipped.hard (h : Equipped L) : Hard (constants L) := have ⟨_, ⟨W⟩⟩ := h.matrices; .of_fields W h.separating

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] [Integers.Large L]

theorem Reaches.sameGroup {P} (h : Reaches L P) (hard : Hard (constants L)) (Θ : Integers.Theta L) :
    ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (Θ' : Integers.Theta L'), SameGroup Θ Θ' ∧ P Θ' :=
  have ⟨_, l, p, _, same⟩ := transfer Θ hard
  have ⟨L', _, large, Θ', copy, h⟩ := h l p
  ⟨L', _, large, Θ', same Θ' copy, h⟩

theorem Reaches.represents {E : Type} [Field E] [NumberField E] {α : Ideles.Place E → Multiset ℂ} (h : Reaches L fun _ _ Θ => Represents Θ α)
    (hard : Hard (constants L)) (Θ : Integers.Theta L) : Represents Θ α :=
  have ⟨_, _, _, _, same, h⟩ := h.sameGroup hard Θ
  h.transfer same

end LanglandsGroupTheory

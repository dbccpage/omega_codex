import Gln.GaussianModel.Varieties.WeilCohomology.MainTheorem
import Gln.GaussianModel.Varieties.WeilCohomology.ClosedFields
import Gln.GaussianModel.Varieties.Fibre.Main
import Gln.GaussianModel.Varieties.Pascal.Main
import Gln.GaussianModel.Varieties.Transfer.Main

noncomputable section

namespace GaussianVarieties.Weil
open Setting Ground

variable [Ground]

instance hard_R : RamanujanBound.IsHard (GaussianFoundations.Laurent.lin R) :=
  have := hard
  have : RamanujanBound.IsHard (GaussianFoundations.Laurent.lin (GaussianFoundations.Laurent.Op (GaussianFoundations.Integers.constants L).lin)) := .map (GaussianFoundations.Laurent.toOp (GaussianFoundations.Laurent.Op (GaussianFoundations.Integers.constants L).lin)).toSitedFieldEmbedding.toEmb
  inferInstance

instance hard_F : RamanujanBound.IsHard (GaussianFoundations.Laurent.lin F) := .map Setting.const.toLin.toEmb

theorem acts : Acts germs modulus gal actOp where
  symm z := (movesLine z).isSymmetry
  const z x := germs_const ▸ onOps_const z x
  one := actOp_one
  mul := actOp_mul
  central := ⟨(.ofAdd 1, 1), Real.one_lt_exp_iff.2 one_pos, fun _ => .prod (.all ..) (.one_left _)⟩
  modulus := Real.continuous_exp.comp (continuous_toAdd.comp continuous_fst)
  points := isLocallyConstant_gal
  tendsto x := (continuous_actOp x).tendsto' _ _ (actOp_one x)
  giant := Fibre.perms_eq_zero

end GaussianVarieties.Weil

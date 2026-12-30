import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves
import Gln.Motives.Shtukas.AbelianVarieties.Statement.HodgeStructures
import Gln.Motives.Shtukas.AbelianVarieties.Statement.WeilPairingRiemannForm
import Gln.Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems
import Gln.Motives.Shtukas.AbelianVarieties.Statement.Main

namespace ShtukaTheory.Abelian

structure AbelianVarietyHypotheses : Prop where
  numberFieldTheorems : NumberFieldAbelianVarietyTheorems
  hodge : Nonempty (Hodge 2)
  moduli : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves

end ShtukaTheory.Abelian

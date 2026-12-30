import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.RiemannTheoremConditional
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaSeriesConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.BasePointFree
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.PeriodMatrix
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.MultiplicationFormula
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.LevelSix
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.TranslatesGenerate
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Lefschetz
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Chow
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.AdditionFormulas
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.EmbeddedTorusParameter
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.RegularMapMorphism
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.GroupLaw
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Uniformisation

namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open SiegelFamily

theorem stRiemann : StRiemann :=
  have ah : AppellHumbertInputs := ⟨AppellHumbert₂.osgood, AppellHumbert₂.log, AppellHumbert₂.liouville, AppellHumbert₂.semi, AppellHumbert₂.symplectic, AppellHumbert₂.fourier, AppellHumbert₂.stCount⟩
  have s := series ah
  have b := basis ah s
  have nb := noBase ah s b
  have c : Cv.CitedThetaStatements := ⟨ah, AppellHumbert₂.isTheta, s, b, period⟩
  have n := aNormal b (Cv.kBase_of c Cv.kProduct_of) (Cv.kSum_of c Cv.kProduct_of)
  have l := aLefschetz ah s nb n
  stRiemann_of s n (aChow s b nb n l) (aSub s b nb n) (aFrame s b period l) (sImage VersalFamily.coords)
    (sGroup (sSub VersalFamily.coords (sMor VersalFamily.coords))) sUnif

end AbelianMotives.ClassicalResults₂.HalfTwist₂

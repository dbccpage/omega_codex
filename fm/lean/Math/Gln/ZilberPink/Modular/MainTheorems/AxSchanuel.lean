import Gln.ZilberPink.Modular.AxSchanuel.Main
import Gln.ZilberPink.Modular.AxSchanuel.Rank
import Gln.ZilberPink.Modular.AxSchanuel.Derivations
import Gln.ZilberPink.Modular.AxSchanuel.Coordinates
import Gln.ZilberPink.Modular.AxSchanuel.Algebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Final

open ZilberPinkModular.S

theorem axSchanuelModularJ_holds : ZilberPinkModular.AxSchanuelModularJ := by
  have r1a := ZilberPinkModular.S.R1Rank.R1a_holds
  have r1b := ZilberPinkModular.S.R1Rank.R1b_holds
  have r1c := ZilberPinkModular.S.R1Rank.R1c_holds
  have r1d := ZilberPinkModular.S.R1Rank.R1d_holds
  have r1e := ZilberPinkModular.S.R1Rank.R1e_holds
  have r1f := ZilberPinkModular.S.R1Rank.R1f_holds
  have s1a := ZilberPinkModular.S.S1a_holds
  have s1b1 := ZilberPinkModular.S.derivationVanishesOnAlgebraic_holds
  have s1b2 := ZilberPinkModular.S.derivationsFinrankLeTrdeg_holds
  have s1c1 := ZilberPinkModular.S.derivationRestrictsToAdjoin_holds
  have s1c2 := ZilberPinkModular.S.derivationOfAlgebraicMemAdjoin_holds
  have s1d := ZilberPinkModular.S.S1d_holds
  have s2a := ZilberPinkModular.S.DerivationCoordinates₂.S2a_holds
  have s2b := ZilberPinkModular.S.DerivationCoordinates₂.S2b_holds
  have s2c := ZilberPinkModular.S.DerivationCoordinates₂.S2c_holds
  have s2d := ZilberPinkModular.S.DerivationCoordinates₂.S2d_holds
  have s2e := ZilberPinkModular.S.DerivationCoordinates₂.S2e_of s1d r1e
  have s3a := ZilberPinkModular.S.DerivationCoordinates₂.S3a_holds
  have s3b := ZilberPinkModular.S.DerivationCoordinates₂.S3b_holds
  have s3c := ZilberPinkModular.S.DerivationCoordinates₂.S3c_holds
  have s3d := ZilberPinkModular.S.DerivationCoordinates₂.S3d_holds
  have s3e := ZilberPinkModular.S.DerivationCoordinates₂.S3e_holds
  have s3f := ZilberPinkModular.S.DerivationCoordinates₂.S3f_holds
  have s4a := ZilberPinkModular.S.S4a_of s1b2 s3a s3f
  have s4b := ZilberPinkModular.S.S4b_of s3a s3b s3f
  have s4c := ZilberPinkModular.S.S4c_of s3b s3f
  have s4d := ZilberPinkModular.S.S4d_of s4a
  have s5 := ZilberPinkModular.S.S5_of s1a s3c s3e s4c
  have s6 := ZilberPinkModular.S.S6_holds
  have s7 := ZilberPinkModular.S.S7_of s1a s3c s3d s3e
  exact ZilberPinkModular.S.main_implication_holds r1a r1b r1c r1d r1e r1f s1a s1b1 s1b2 s1c1 s1c2 s1d
    s2a s2b s2c s2d s2e s3a s3b s3c s3d s3e s3f s4a s4b s4c s4d s5 s6 s7

end ZilberPinkModular.Final

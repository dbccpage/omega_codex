import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.BaseLevelMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.CyclotomicSplitting

theorem FramedDeformation.DefiniteIwahoriStatements.baseExU_holds : FramedDeformation.DefiniteIwahoriStatements.T.BaseExU := FramedDeformation.IwahoriBaseLevel.base

theorem FramedDeformation.DefiniteIwahoriStatements.seedEndU_holds : FramedDeformation.DefiniteIwahoriStatements.T.SeedEndU := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ e q Q _ 𝒜 b hW hD hR' hQ U hU
  exact FramedDeformation.BaseLevelHeckeSeed.exists_eigensystem_occursAlongUltrafilter FramedDeformation.DefiniteUnitaryForms.idx_final FramedDeformation.UltralimitStatements.mLim_holds FramedDeformation.UltralimitStatements.smulTop_holds FramedDeformation.HeckeBaseChangeStatements.freeBC_holds
    FramedDeformation.HeckeBaseChangeStatements.heckeCommutesPushforward_holds FramedDeformation.HeckeBaseChangeStatements.hkSph_holds FramedDeformation.HeckeBaseChangeStatements.sphericalHeckeEigenvalue_holds FramedDeformation.UltralimitStatements.taylorWilesPlacesGood_holds FramedDeformation.UltralimitStatements.eigLim_holds
    FramedDeformation.InitialFormIrreducible.irrSeed_holds FramedDeformation.UltralimitStatements.charOf_holds b hW hD hR' hQ U hU

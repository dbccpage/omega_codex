import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
section

noncomputable section
namespace FramedDeformation.LevelProperties₃

theorem levA_prop : FramedDeformation.DefiniteUnitaryForms.T.AbstractLevelComparison := fun h1 l _ E m q D _ fd hm ϖ hϖ e he hle =>
  NormFunctor.PatchingLevelMaps.levA h1 l E m q D fd hm ϖ hϖ e he hle

end FramedDeformation.LevelProperties₃
end
end
section

noncomputable section
namespace FramedDeformation.DefiniteSystemAssembly

theorem defSysOf_sub (hI : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hB : FramedDeformation.DefiniteUnitaryForms.T.BaseEx) (hS : FramedDeformation.DefiniteUnitaryForms.T.SeedEnd) (hH : NormFunctor.C.LevelDiamondHeckeModule)
    (hHm : FramedDeformation.AuxiliaryLevelStatements.T.ExistsTaylorWilesHeckeModule) (hN : FramedDeformation.LevelCoinductionStatements.T.NDatEx) (hT : FramedDeformation.LevelCoinductionStatements.T.TwEx) (hCo : FramedDeformation.LevelCoinductionStatements.T.CoindN)
    (h0 : FramedDeformation.FormComparisonStatements.T.BaseLevelFormsComparison) (h1 : FramedDeformation.FormComparisonStatements.T.TaylorWilesLevelFormsComparison) : FramedDeformation.DefiniteUnitaryForms.T.DefSysOf :=
  FramedDeformation.DefiniteSystemConstruction.defSysOf hI hB hS hHm (FramedDeformation.DefiniteLevelExistence.levEx FramedDeformation.LevelProperties₃.levA_prop hH FramedDeformation.DefiniteLevelStatements.unif_holds
    FramedDeformation.DefiniteLevelStatements.baseLevelModMaximalFinite_holds (FramedDeformation.DefiniteLevelInput.levIn hN hT hCo h0 h1))

end FramedDeformation.DefiniteSystemAssembly

end
end

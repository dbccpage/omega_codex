import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
namespace AutomorphicCohomology
open TwistedTraceFormula in
theorem eigToDat_holds : TwistedTraceFormula.S.EigToDat' :=
  S.eigToDat_of'' S.existsNonzeroConstantTermSmooth_holds (S.cuspidalDataOfConstantTerm''_of S.leviCb S.tSpecS S.constantTermEquivariant_holds S.constantTermInheritsProperties_holds S.expZ S.inducedBoundedDegreeVector_holds) S.sphericalOfConstantTerm_holds S.satakeOfConstantTerm_holds S.infCharOfConstantTerm'
    S.levelConstantTermDegree_holds S.twInf S.twSat S.twLvl'
theorem dataComp_holds : TwistedTraceFormula.S.DataComp' := TwistedTraceFormula.S.dataComp' TwistedTraceFormula.S.finCuspD TwistedTraceFormula.S.twInf
end AutomorphicCohomology

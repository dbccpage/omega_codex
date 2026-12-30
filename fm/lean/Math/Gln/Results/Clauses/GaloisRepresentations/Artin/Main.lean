import Gln.Results.Clauses.GaloisRepresentations.Artin.Conductor
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.GaloisRepresentations.Artin.DirectSums
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Artin in
theorem MainClauses.ArithmeticGeometry.artin_correspondence_holds : MainClauses.ArithmeticGeometry.Artin.Correspondence := by
  obtain ⟨D, h, -⟩ := Collection.Top.langlandsGroup.2.1
  have r := localGlobal.2 D h
  have B : Base D := ⟨compatibilityPrerequisites_holds, h, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (h k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩
  have H := bijection s_roots s_sums B r.1 r.2.2.artinType
  exact ⟨localGlobal.1, MainClauses.ArithmeticGeometry.Factor.deligne, components, H, unramified compatibilityPrerequisites_holds.supercuspidalCorrespondence₅,
    lFunction s_roots s_sums B r.1 r.2.2.artinType r.2.2.rootNumber (MainClauses.ArithmeticGeometry.LFunctionPoles.withPoles compatibilityPrerequisites_holds r.2.2.grandRiemann) TotallyRealModularity.CasselmanNewVector₂.epsilonExponentArtinConductor_holds,
    rootsOfUnity s_roots H, rankTwo s_roots B r.1 r.2.2.artinType⟩

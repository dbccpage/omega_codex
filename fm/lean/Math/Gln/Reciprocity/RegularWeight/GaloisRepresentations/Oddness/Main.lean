import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.FiniteSlopeLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SignCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
open scoped NumberField Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.HeckeEigenvalueInterpolation
open RegularReciprocity.SignApproximation RegularReciprocity.HeckeFamilyApproximation

theorem wgA : WgA := fun k _ _ m l h => UnitaryTraceFormula.AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone UnitaryTraceFormula.Top.in1 l h

theorem descentToDefiniteGroup_holds : DescentToDefiniteGroup := by
  intro k _ _ m l Pi hB coh sph
  obtain ⟨D⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.ex_df UnitaryTraceFormula.Top.in1 l
  obtain ⟨Y, irr, sy, bc⟩ := UnitaryTraceFormula.Top.down k m hB l D Pi coh sph
  exact ⟨D, Y, irr, sy, bc.2.2⟩

theorem offBc : BaseChangeAwayFromFiniteSet := fun k _ _ m l D Y Pi S lam irr bc of w hw hs => UnitaryTraceFormula.AttachedGaloisRepresentation.spherical_and_eq_satake_of_split UnitaryTraceFormula.Top.in1 D irr bc of hw hs

theorem existsPlaceOverPrime_holds : ExistsPlaceOverPrime := fun k _ _ p _ => UnitaryTraceFormula.AttachedGaloisRepresentation.exists_mem_placesOver

theorem exDf : ExDf := fun k _ _ m l => UnitaryTraceFormula.AttachedGaloisRepresentation.ex_df UnitaryTraceFormula.Top.in1 l

theorem finOv : FinitePlacesOverPrime := fun k _ _ p _ => UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄

theorem definiteGroupHeckeFamily_holds : DefiniteGroupHeckeFamily := definiteGroupHeckeFamily_of UnitaryTraceFormula.fs' UnitaryTraceFormula.Top.up UnitaryTraceFormula.Top.ratD offBc existsPlaceOverPrime_holds exDf evRat numberFieldInFinitePadicExtension_holds

theorem csdSat : ConjSelfDualSatake := by
  intro L _ _ m l Pi coh w hw
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := L)
  exact ((UnitaryTraceFormula.AttachedGaloisRepresentation.i_tw UnitaryTraceFormula.Top.in1 L W).1 (m + 1) (Nat.succ_pos m) (UnitaryTraceFormula.wt l) l.a Pi (fun i => rfl) l.cj coh).2.2 w hw

theorem toW : ToW := toW_of RegularReciprocity.basic RegularAlgebraicWeight.underC RegularAlgebraicWeight.unitaryCuspSphericalAE_holds csdSat

theorem cohomologicalOfAutomorphicCM_of (hCs : ConjSelfDualOfPolarised) : CohomologicalOfAutomorphicCM := by
  intro L _ _ m π h hA
  have un : (cfN π h).Unitary := (unit_cast h _).2 π.π.2.2
  have hreg := RegularAlgebraicWeight.reg_of RegularAlgebraicWeight.infCard π _ hA.2.2.1 hA.2.2.2.1
  have he : (W0.rk π : ℤ) - 1 - (((m + 1 : ℕ) : ℤ) - 1) = 0 := by rw [h]; push_cast; ring
  rw [he] at hreg
  have hRA := RegularAlgebraicPatching.twistRegularAlgebraic_holds L _ (RegularAlgebraicWeight.cf π) 0 (RegularAlgebraicWeight.cuspForm_rank_pos π) fun τ => ⟨(hreg τ).2.1, (hreg τ).2.2⟩
  simp only [Int.cast_zero, zero_div, AutomorphicRepresentationsGL.twAbs_zero] at hRA
  obtain ⟨a, ha⟩ := (regularAlgebraic_cast_iff h _).2 hRA
  have hc := hCs L m π h hA
  have cj := UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev hc ha
  obtain ⟨l, hl⟩ := UnitaryTraceFormula.AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone UnitaryTraceFormula.Top.in1 (k := L) (n := m) (fun i => a (AutomorphicRepresentationsGL.coE i)) fun i => (ha _).1
  have e : l.a = a := UnitaryTraceFormula.AttachedGaloisRepresentation.a_eq l.cj cj fun i => congrFun hl i
  exact ⟨l, e.symm ▸ ⟨un, hc, ha⟩⟩

theorem cohomologicalOfAutomorphicCM_holds : CohomologicalOfAutomorphicCM := cohomologicalOfAutomorphicCM_of (conjSelfDualOfPolarised_of_upToTwist RegularAlgebraicWeight.csdTw RegularAlgebraicWeight.underC RegularAlgebraicWeight.unitaryCuspSphericalAE_holds RegularReciprocity.basic)

theorem splitP : SplitP := splitP_of RegularReciprocity.basic RegularAlgebraicWeight.underC

theorem heckeEigenvalueFamily_holds : HeckeFamilyApproximation.HeckeEigenvalueFamily :=
  heckeEigenvalueFamily_of_splitP definiteGroupHeckeFamily_holds descentToDefiniteGroup_holds wgA toW cohomologicalOfAutomorphicCM_holds RegularAlgebraicWeight.unitaryCuspSphericalAE_holds UnitaryLift.tUnrE splitP finOv

end RegularReciprocity.HeckeEigenvalueInterpolation

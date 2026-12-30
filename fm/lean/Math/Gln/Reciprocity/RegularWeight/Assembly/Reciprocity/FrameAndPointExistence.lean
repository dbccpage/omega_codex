import Gln.Reciprocity.RegularWeight.Families.LimitPoints.FrameAndPoint

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly
open Classicality Classicality.FramePointStatements
set_option maxHeartbeats 1000000 in
theorem linkQ_of_frEx_of_ptEx (hF : FramePointStatements.T.FrEx) (hP : FramePointStatements.T.PtEx) : Classicality.T.InputDatumOfNonvanishing :=
  fun l _ E L _ _ q U _ Λ 𝒬 ix J S hA hB _ O' _ LB 𝔇 W ϖ s _ _ _ lam i M u 𝒦 z f w₀ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
    have hy := Hy.mk (ix := ix) (S := S) (s := s) (w₀ := w₀) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    (hF l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ hy).elim fun F hFo =>
    (hP l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ hy F hFo).elim fun P p =>
    ⟨P.X, F.I, ⟨h1, h2, hFo.loc, p.generalLinearAtP₂, p.kg, p.tg, p.eta, p.con, p.occ⟩, rfl, hFo.v0, fun _ => rfl,
      hFo.hpv, hFo.hκ, hFo.hβ, p.bc, fun v k δ hδ => ⟨p.ut v k δ hδ, p.nz⟩⟩
end ReciprocityAssembly

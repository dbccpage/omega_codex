import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.ErrorBounds

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Grand (IsPolytope)
open Prime.Term (TestConstants Query)
open Prime.Interior (Sited Numbers)
open Products.Lat (grid Dir)

variable {G : Given} {C : Choices G} [C.HasGrids] {Q H} {F : C.Frame Q H}

variable {𝔸 : C.base.counted.Atlas} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ}
  {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {r B : ℝ} {w : Prime.Weight C.Λ}

theorem Choices.Frame.continuous_solution {E : Products.Lat.Stage F.frame} (X : Products.Generic.Site E) (a k j n V) : Continuous (F.solution a X k j n V) :=
  Continuous.const_smul ((C.isRule a k j).mem H _).1 _

attribute [local irreducible] Prime.Term.Stand.TestedTerm.LiftGrowthAndTest Prime.Term.Stand.TestedTerm.Lifts

set_option maxHeartbeats 1600000 in
theorem AssembledFrameData.Placing.HasWeightedLifts.lifts (h : P.HasWeightedLifts S s r w (B / (2 * π.k / ε + 2))) (rates : π.Rates (liftWeight C.dim) K cost ε) : P.Lifts S s r w B :=
  fun count apart _ _ i₁ i₂ x level κ κ0 μ R D b j carries => (h count apart i₁ i₂ x level κ κ0 μ R D b j carries).mono fun _ h t fixed pos e aimed _ _ rounds sign =>
    Prime.Term.Stand.TestedTerm.lifts_of (t := t) (h t fixed pos e aimed rounds sign) 𝔅.margins rates level (Frame.continuous_solution ..) (Frame.continuous_solution ..)
      (Frame.continuous_solution ..) rfl

end FormsAsCovers.Summit.Main

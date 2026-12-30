import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.ValueSections
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Interleaving
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.Main
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.Bubbles.Main

namespace Maass.Legs
open GaussianFoundations
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]

theorem Exact.exactLine (𝓜 : Matrices τ F Adic.Admissible L) : ExactLine 𝓜 where
  on_K T := T.on_K
  unit_pos T := T.unit_pos
  rk_K T _ := T.rk_K
  K_sup T := T.K_sup
  rk_sols T _ _ _ := Exact.rk_sols T
  count_eq := Exact.count_eq
  integral_step D _ := Exact.integral_step D
  on_step _ _ := Exact.on_step
  step_anti X _ _ := Exact.step_anti X
  count_sub X _ _ := Exact.count_sub X
  dist_value_log u _ _ _ _ p p' top o := Exact.dist_value_log u o p p' top
  on_value u _ _ _ _ p _ o := Exact.on_value u o p
  rk_value u _ _ _ p top o := Exact.rk_value u o p top
  step_affine _ _ := Exact.step_affine
  sections u T _ _ _ := Exact.sections u T

instance : ExactLines := ⟨fun _ => Exact.exactLine _⟩

end Maass.Legs

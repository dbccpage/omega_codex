import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricHypotheses
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FrobeniusEndomorphism
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Uniformisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FiniteSubgroups
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.QuotientIsogenyRank
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormFunctoriality
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormDeterminant
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.ParallelogramIdentity
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.WeilBound

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem fromFermatFiles : FromFermatFiles where
  dimension := dimension
  fixer := morphismStabiliserFiniteIndex_holds
  count := count
  torsion_dense := torsion_dense
  kernel := kernel subgroup_law
  image := image
  injective_closed := injective_closed
  retraction_closed := retraction_closed
  dimension_lt := dimension_lt
  uniformisation := uniformisation
  rank_dvd := rank_dvd
  finite_subgroup := finite_subgroup count
  degree_form := degree_form
  frobenius_end := frobenius_end
  good_model := good_model base_hom
  torsion_rigid := torsion_rigid
  weil_bound := fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
    have hf : St_form_functor := form_functor pairing_pull form
    have hs : St_form_size := form_size theta_kernel h₉ h₁₀
    have hp : St_positivity := positivity h₁ hs hf riemann_roch pull_sections h0_mono theta_kernel h₂ count tensor_pow
    weil_bound (polarised frobenius_pull ample_fixed) (frobenius_traces hp (parallelogram tensor_pow) form hf hs h₃ h₄ h₂ h₅ count tensor_pow h₆) h₇ h₄ h₈ frobenius_end h₂ h₅
      count base_hom h₆

end MainClauses.AbelianCuspForms

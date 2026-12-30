import Gln.Results.Clauses.AbelianVarieties.Statements.AdjointTrace

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

structure FromFermatFiles : Prop where
  dimension : St_dimension
  fixer : MorphismStabiliserFiniteIndex
  count : St_count
  torsion_dense : St_torsion_dense
  kernel : St_kernel
  image : St_image
  injective_closed : St_injective_closed
  retraction_closed : St_retraction_closed
  dimension_lt : St_dimension_lt
  uniformisation : ComplexUniformisation
  rank_dvd : St_rank_dvd
  finite_subgroup : St_finite_subgroup
  degree_form : St_degree_form
  frobenius_end : St_frobenius_end
  good_model : St_good_model
  torsion_rigid : St_torsion_rigid
  weil_bound : St_inequality → St_lift → St_adjoint_trace → St_power_roots → St_coord_exists → St_end_ring → St_power_bound → St_charpoly → St_rank_points → St_kernel_size → St_weil_bound

end MainClauses.AbelianCuspForms

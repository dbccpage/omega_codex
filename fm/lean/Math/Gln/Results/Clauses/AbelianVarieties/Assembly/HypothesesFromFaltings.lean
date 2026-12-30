import Gln.Results.Clauses.AbelianVarieties.Statements.GeometricHypotheses
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromGeometry
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.PowerSums
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.AdjointTrace

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem tree_of (h : FromFermatFiles) : Tree :=
  have h_inequality : St_inequality := MainClauses.AbelianCuspForms.inequality
  have h_lift : St_lift := MainClauses.AbelianCuspForms.lift
  have h_det_aeval : St_det_aeval := MainClauses.AbelianCuspForms.det_aeval
  have h_adjoint_trace : St_adjoint_trace := MainClauses.AbelianCuspForms.adjoint_trace h_det_aeval
  have h_power_roots : St_power_roots := MainClauses.AbelianCuspForms.power_roots MainClauses.IntegralRep.trace_pow
  have h_coord_exists : St_coord_exists := MainClauses.AbelianCuspForms.coord_exists
  have h_end_ring : St_end_ring := MainClauses.AbelianCuspForms.end_ring
  have h_power_bound : St_power_bound := MainClauses.AbelianCuspForms.power_bound
  have h_resultant : St_resultant := MainClauses.AbelianCuspForms.resultant
  have h_integral : St_integral := MainClauses.AbelianCuspForms.integral
  have h_sizes : St_sizes := MainClauses.AbelianCuspForms.sizes
  have h_infinitesimal : St_infinitesimal := MainClauses.AbelianCuspForms.infinitesimal
  have h_rank_points : St_rank_points := MainClauses.AbelianCuspForms.rank_points h_infinitesimal h.rank_dvd h.dimension
  have h_kernel_size : St_kernel_size := MainClauses.AbelianCuspForms.kernel_size
  have h_degree_size : St_degree_size := MainClauses.AbelianCuspForms.degree_size h_rank_points h.finite_subgroup h_kernel_size h_lift
  have h_charpoly : St_charpoly := MainClauses.AbelianCuspForms.charpoly h.degree_form h_resultant h_integral h_sizes h_det_aeval h_degree_size h_lift h.count h_end_ring
  ⟨h.dimension, h.fixer, h.count, h.torsion_dense, h.kernel, h.image, h.injective_closed, h.retraction_closed, h.dimension_lt, h.uniformisation, h.rank_dvd, h.finite_subgroup, h.degree_form, h.frobenius_end, h.good_model, h.torsion_rigid, h.weil_bound h_inequality h_lift h_adjoint_trace h_power_roots h_coord_exists h_end_ring h_power_bound h_charpoly h_rank_points h_kernel_size⟩

theorem premises_of_faltings (h : FromFermatFiles) (hF : Faltings) : CitedAbelianVarietyFacts ∧ Weil ∧ ClassicalFacts ∧ RealStructure ∧ ShimuraTaniyamaFormula :=
  have p := premisesFromTree (tree_of h)
  have hP : CitedAbelianVarietyFacts := published_of_homology_faltings p.1 hF
  ⟨hP, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2 hP (frobenius_exists MainClauses.IntegralRep.frobenius)⟩

end MainClauses.AbelianCuspForms

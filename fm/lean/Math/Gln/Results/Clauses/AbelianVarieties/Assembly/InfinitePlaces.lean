import Gln.Results.Clauses.AbelianVarieties.Assembly.GaloisHalf
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.ComplexConjugation
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.InvolutionTrace
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.UnitIdeles
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.ProductFormula
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.DeterminantValuation
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.HodgeNumbers

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem infinity (h : St_degree_one) : InfinityFromPremises := fun hP _ hC hCore hR hS =>
  have h_coordinates : St_coordinates := coordinates
  have h_induced : St_induced := induced
  have h_lattice : St_lattice := lattice hP hC h_coordinates h_induced
  have h_division : St_division := division hC
  have h_end_free : St_end_free := end_free
  have h_centre_field : St_centre_field := centre_field h_division h_lattice h_end_free
  have h_eigenspaces : St_eigenspaces := eigenspaces
  have h_tensor_simple : St_tensor_simple := tensor_simple
  have h_square : St_square := square h_tensor_simple
  have h_index : St_index := index h_lattice h_division h_centre_field h_end_free h_square
  have h_extend_semisimple : St_extend_semisimple := extend_semisimple
  have h_commutant_extend : St_commutant_extend := commutant_extend
  have h_faltings : St_faltings := faltings hP h_coordinates h_extend_semisimple h_commutant_extend
  have h_matrix_units : St_matrix_units := matrix_units h_eigenspaces h_tensor_simple
  have h_isotypic : St_isotypic := isotypic h_eigenspaces h_matrix_units
  have h_constituent : St_constituent := constituent h_lattice h_division h_centre_field h_end_free h_faltings h_isotypic h_induced
  have h_schur : St_schur := schur
  have h_constituent_unique : St_constituent_unique := constituent_unique h_induced h_schur
  have h_rank : St_rank := rank h_index h_constituent h_constituent_unique MainClauses.IntegralRep.frobenius MainClauses.IntegralRep.places
  infinity_of conjugation (real hR involution (part_trace h_eigenspaces) h_induced h_end_free h_division h_centre_field h_rank)
    (hodge hS hCore h MainClauses.AbelianCuspForms.closure MainClauses.AbelianCuspForms.valuation below (frobenius_exists MainClauses.IntegralRep.frobenius)) (product_formula unit_ideles)

end MainClauses.AbelianCuspForms

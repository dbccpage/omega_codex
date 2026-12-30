import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces
import Gln.Results.Clauses.AbelianVarieties.Representations.IsotypicPart
import Gln.Results.Clauses.AbelianVarieties.Representations.NewtonIdentities
import Gln.Results.Clauses.AbelianVarieties.Representations.ExtensionOfScalars
import Gln.Results.Clauses.AbelianVarieties.Representations.DirectSums
import Gln.Results.Clauses.AbelianVarieties.Representations.MatrixUnits
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.ArtinianAlgebras
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.DeterminantValuation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ConjugateParametrisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.BettiHomologyLattice
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CharacteristicPolynomial
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentKernel
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CotangentSpace
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.DegreeNorm
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.DegreeProduct
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GraphsAndIsogenies
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Homology
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.CentralIdempotent
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.InfinitesimalPoints
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieAlgebra
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieIdempotentRank
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LieEigenspaces
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.PoincareReducibility
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.FiniteSubgroupRank
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GoodReduction
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Resultant
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Retraction
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ShimuraTaniyamaIsogenyDegrees
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Integrality
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.FrobeniusSlope
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Specialisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ComplexTorusLattice
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.WeilPolynomial
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.TateModules.Centre
import Gln.Results.Clauses.AbelianVarieties.TateModules.Constituent
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.Faltings
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix
import Gln.Results.Clauses.AbelianVarieties.TateModules.HomologyLattice
import Gln.Results.Clauses.AbelianVarieties.TateModules.CompatibleSystem
import Gln.Results.Clauses.AbelianVarieties.Parts.Traces
import Gln.Results.Clauses.AbelianVarieties.TateModules.Uniqueness
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem premisesFromTree : PremisesFromTree := fun hT =>
  have h_base_hom : St_base_hom := MainClauses.AbelianCuspForms.base_hom
  have h_conjugate_analytic : St_conjugate_analytic := MainClauses.AbelianCuspForms.conjugate_analytic h_base_hom
  have h_torus : St_torus := MainClauses.AbelianCuspForms.torus
  have h_torsion_points : St_torsion_points := MainClauses.AbelianCuspForms.torsion_points hT.count hT.dimension
  have h_base_change : St_base_change := MainClauses.AbelianCuspForms.base_change
  have h_betti : St_betti := MainClauses.AbelianCuspForms.betti hT.uniformisation h_conjugate_analytic h_torus h_torsion_points hT.dimension h_base_change h_base_hom
  have h_lattice_coord : St_lattice_coord := MainClauses.AbelianCuspForms.lattice_coord
  have h_galois : St_galois := MainClauses.AbelianCuspForms.galois
  have h_Homology : Homology := MainClauses.AbelianCuspForms.homology_holds h_betti h_lattice_coord h_galois
  have h_conjugate : St_conjugate := MainClauses.AbelianCuspForms.conjugate
  have h_product : St_product := MainClauses.AbelianCuspForms.product
  have h_torsion : St_torsion := MainClauses.AbelianCuspForms.torsion hT.torsion_dense h_base_change h_base_hom h_conjugate h_product
  have h_finite_hom : St_finite_hom := MainClauses.AbelianCuspForms.finite_hom
  have h_simple_isogeny : St_simple_isogeny := MainClauses.AbelianCuspForms.simple_isogeny hT.kernel hT.image h_finite_hom
  have h_lift_point : St_lift_point := MainClauses.AbelianCuspForms.lift_point
  have h_graph : St_graph := MainClauses.AbelianCuspForms.graph hT.image hT.injective_closed h_product h_lift_point
  have h_quasi_inverse : St_quasi_inverse := MainClauses.AbelianCuspForms.quasi_inverse h_graph
  have h_descend_hom : St_descend_hom := MainClauses.AbelianCuspForms.descend_hom
  have h_retraction : St_retraction := MainClauses.AbelianCuspForms.retraction hT.retraction_closed hT.fixer h_descend_hom
  have h_poincare : St_poincare := MainClauses.AbelianCuspForms.poincare h_retraction hT.kernel hT.dimension hT.dimension_lt h_torsion
  have h_place_above : St_place_above := MainClauses.AbelianCuspForms.place_above
  have h_specialise : St_specialise := MainClauses.AbelianCuspForms.specialise h_place_above hT.torsion_rigid h_base_hom
  have h_reduction : St_reduction := MainClauses.AbelianCuspForms.reduction hT.good_model h_specialise hT.frobenius_end hT.count
  have h_resultant : St_resultant := MainClauses.AbelianCuspForms.resultant
  have h_integral : St_integral := MainClauses.AbelianCuspForms.integral
  have h_sizes : St_sizes := MainClauses.AbelianCuspForms.sizes
  have h_det_aeval : St_det_aeval := MainClauses.AbelianCuspForms.det_aeval
  have h_infinitesimal : St_infinitesimal := MainClauses.AbelianCuspForms.infinitesimal
  have h_rank_points : St_rank_points := MainClauses.AbelianCuspForms.rank_points h_infinitesimal hT.rank_dvd hT.dimension
  have h_kernel_size : St_kernel_size := MainClauses.AbelianCuspForms.kernel_size
  have h_lift : St_lift := MainClauses.AbelianCuspForms.lift
  have h_degree_size : St_degree_size := MainClauses.AbelianCuspForms.degree_size h_rank_points hT.finite_subgroup h_kernel_size h_lift
  have h_end_ring : St_end_ring := MainClauses.AbelianCuspForms.end_ring
  have h_charpoly : St_charpoly := MainClauses.AbelianCuspForms.charpoly hT.degree_form h_resultant h_integral h_sizes h_det_aeval h_degree_size h_lift hT.count h_end_ring
  have h_coordinates : St_coordinates := MainClauses.AbelianCuspForms.coordinates
  have h_Weil : Weil := MainClauses.AbelianCuspForms.weil_holds h_reduction h_charpoly hT.weil_bound h_coordinates hT.dimension
  have h_RealStructure : RealStructure := MainClauses.AbelianCuspForms.realStructure_holds h_betti h_lattice_coord h_galois h_torsion
  have hC : ClassicalFacts := classicalFacts_of h_torsion h_simple_isogeny h_quasi_inverse h_poincare
  ⟨h_Homology, h_Weil, hC, h_RealStructure, fun hP hσ =>
    have h_lie_add : St_lie_add := MainClauses.AbelianCuspForms.lie_add
    have h_lie_free : St_lie_free := MainClauses.AbelianCuspForms.lie_free
    have h_induced : St_induced := MainClauses.AbelianCuspForms.induced
    have h_lattice : St_lattice := MainClauses.AbelianCuspForms.lattice hP hC h_coordinates h_induced
    have h_division : St_division := MainClauses.AbelianCuspForms.division hC
    have h_end_free : St_end_free := MainClauses.AbelianCuspForms.end_free
    have h_centre_field : St_centre_field := MainClauses.AbelianCuspForms.centre_field h_division h_lattice h_end_free
    have h_lie_eigen : St_lie_eigen := MainClauses.AbelianCuspForms.lie_eigen h_lie_add h_lie_free hT.dimension h_lattice h_centre_field
    have h_lie_base : St_lie_base := MainClauses.AbelianCuspForms.lie_base
    have h_lie_count : St_lie_count := MainClauses.AbelianCuspForms.lie_count
    have h_coord_exists : St_coord_exists := MainClauses.AbelianCuspForms.coord_exists
    have h_degree_product : St_degree_product := MainClauses.AbelianCuspForms.degree_product h_charpoly hT.torsion_dense h_lift h_coord_exists hT.count
    have h_rank_local : St_rank_local := MainClauses.AbelianCuspForms.rank_local
    have h_height : St_height := MainClauses.AbelianCuspForms.height
    have h_height_one : St_height_one := MainClauses.AbelianCuspForms.height_one
    have h_cotangent_kernel : St_cotangent_kernel := MainClauses.AbelianCuspForms.cotangent_kernel
    have h_degree_bound : St_degree_bound := MainClauses.AbelianCuspForms.degree_bound h_rank_local h_infinitesimal h_height h_height_one h_cotangent_kernel h_base_hom h_charpoly hT.torsion_dense h_lift h_coord_exists hT.count hT.dimension
    have h_slope : St_slope := MainClauses.AbelianCuspForms.slope h_degree_product h_degree_bound h_lie_add h_lie_base h_charpoly hT.weil_bound h_lift h_coord_exists hT.count
    have h_idempotent : St_idempotent := MainClauses.AbelianCuspForms.idempotent
    have h_centre_idempotent : St_centre_idempotent := MainClauses.AbelianCuspForms.centre_idempotent h_idempotent h_lattice h_centre_field
    have h_eigenspaces : St_eigenspaces := MainClauses.AbelianCuspForms.eigenspaces
    have h_det_parts : St_det_parts := MainClauses.AbelianCuspForms.det_parts h_eigenspaces
    have h_tensor_simple : St_tensor_simple := MainClauses.AbelianCuspForms.tensor_simple
    have h_square : St_square := MainClauses.AbelianCuspForms.square h_tensor_simple
    have h_index : St_index := MainClauses.AbelianCuspForms.index h_lattice h_division h_centre_field h_end_free h_square
    have h_extend_semisimple : St_extend_semisimple := MainClauses.AbelianCuspForms.extend_semisimple
    have h_commutant_extend : St_commutant_extend := MainClauses.AbelianCuspForms.commutant_extend
    have h_faltings : St_faltings := MainClauses.AbelianCuspForms.faltings hP h_coordinates h_extend_semisimple h_commutant_extend
    have h_matrix_units : St_matrix_units := MainClauses.AbelianCuspForms.matrix_units h_eigenspaces h_tensor_simple
    have h_isotypic : St_isotypic := MainClauses.AbelianCuspForms.isotypic h_eigenspaces h_matrix_units
    have h_constituent : St_constituent := MainClauses.AbelianCuspForms.constituent h_lattice h_division h_centre_field h_end_free h_faltings h_isotypic h_induced
    have h_schur : St_schur := MainClauses.AbelianCuspForms.schur
    have h_constituent_unique : St_constituent_unique := MainClauses.AbelianCuspForms.constituent_unique h_induced h_schur
    have h_power_traces : St_power_traces := MainClauses.AbelianCuspForms.power_traces h_Weil h_coordinates h_lattice h_induced h_centre_field h_eigenspaces h_index h_constituent h_constituent_unique
    have h_power_sums : St_power_sums := MainClauses.AbelianCuspForms.power_sums MainClauses.IntegralRep.trace_pow
    have h_compatible : St_compatible := MainClauses.AbelianCuspForms.compatible h_power_traces h_power_sums h_index h_constituent h_constituent_unique
    have h_degree_norm : St_degree_norm := MainClauses.AbelianCuspForms.degree_norm h_det_parts h_charpoly h_compatible h_constituent h_constituent_unique h_index h_centre_field h_lattice h_induced hσ h_end_ring
    have h_norm_valuation : St_norm_valuation := MainClauses.AbelianCuspForms.norm_valuation
    have h_below : St_below := MainClauses.AbelianCuspForms.below
    have h_ShimuraTaniyamaFormula : ShimuraTaniyamaFormula := MainClauses.AbelianCuspForms.shimuraTaniyama_holds h_lie_eigen h_lie_free h_lie_add h_lie_base h_lie_count h_reduction h_slope h_centre_idempotent h_degree_norm h_norm_valuation h_below h_index hT.dimension
    h_ShimuraTaniyamaFormula⟩

end MainClauses.AbelianCuspForms

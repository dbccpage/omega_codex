import Gln.Results.Clauses.AbelianVarieties.Representations.Semisimplification
import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces
import Gln.Results.Clauses.AbelianVarieties.Representations.IsotypicPart
import Gln.Results.Clauses.AbelianVarieties.Representations.NewtonIdentities
import Gln.Results.Clauses.AbelianVarieties.Representations.ExtensionOfScalars
import Gln.Results.Clauses.AbelianVarieties.Representations.DirectSums
import Gln.Results.Clauses.AbelianVarieties.Representations.MatrixUnits
import Gln.Results.Clauses.AbelianVarieties.WeightOne.RestrictionOfScalars
import Gln.Results.Clauses.AbelianVarieties.WeightOne.Generation
import Gln.Results.Clauses.AbelianVarieties.WeightOne.RationalModel
import Gln.Results.Clauses.AbelianVarieties.WeightOne.Purity
import Gln.Results.Clauses.AbelianVarieties.TateModules.Centre
import Gln.Results.Clauses.AbelianVarieties.TateModules.Constituent
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.SimpleFactor
import Gln.Results.Clauses.AbelianVarieties.TateModules.Faltings
import Gln.Results.Clauses.AbelianVarieties.TateModules.FrobeniusTraceField
import Gln.Results.Clauses.AbelianVarieties.TateModules.IsogenyTheorem
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix
import Gln.Results.Clauses.AbelianVarieties.TateModules.HomologyLattice
import Gln.Results.Clauses.AbelianVarieties.TateModules.IsogenyOfPairs
import Gln.Results.Clauses.AbelianVarieties.TateModules.CompatibleSystem
import Gln.Results.Clauses.AbelianVarieties.Parts.Traces
import Gln.Results.Clauses.AbelianVarieties.TateModules.IsogenyInvariance
import Gln.Results.Clauses.AbelianVarieties.TateModules.Uniqueness
import Gln.Results.Clauses.IntegralRepresentations.Burnside
import Gln.Results.Clauses.IntegralRepresentations.Flags
import Gln.Results.Clauses.IntegralRepresentations.PowerSums
import Gln.Results.Clauses.IntegralRepresentations.CompositionSeries
import Gln.Results.Clauses.IntegralRepresentations.FrobeniusElements
import Gln.Results.Clauses.IntegralRepresentations.FinitePlaces
import Gln.Results.Clauses.IntegralRepresentations.ScalarDescent

namespace MainClauses.AbelianCuspForms

theorem core : CoreFromPremises := fun hP hW hC hB hD hF =>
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
  have h_power_traces : St_power_traces := power_traces hW h_coordinates h_lattice h_induced h_centre_field h_eigenspaces h_index h_constituent h_constituent_unique
  have h_power_sums : St_power_sums := power_sums MainClauses.IntegralRep.trace_pow
  have h_compatible : St_compatible := compatible h_power_traces h_power_sums h_index h_constituent h_constituent_unique
  have h_system : St_system := system h_compatible h_power_traces h_index h_constituent MainClauses.IntegralRep.places MainClauses.IntegralRep.frobenius
  have h_section : St_section := «section»
  have h_system_unique : St_system_unique := system_unique h_constituent_unique h_schur h_index h_section MainClauses.IntegralRep.frobenius MainClauses.IntegralRep.embedding
  have h_equivalence : St_equivalence := equivalence hC h_lattice
  have h_transport_constituent : St_transport_constituent := transport_constituent hC h_induced h_lattice
  have h_transport : St_transport := transport h_transport_constituent
  have h_block_sum : St_block_sum := block_sum
  have h_sums : St_sums := sums h_block_sum
  have h_pure : St_pure := pure
  have h_embeds : St_embeds := embeds
  have h_trace_bound : St_trace_bound := trace_bound
  have h_semisimplify : SemisimplificationExists := semisimplify MainClauses.IntegralRep.series MainClauses.IntegralRep.flag_charpoly h_block_sum
  have h_descend : St_descend := descend MainClauses.IntegralRep.entries
  have h_model : St_model := model h_embeds h_trace_bound h_semisimplify h_block_sum h_descend h_extend_semisimple
  have h_hypothesis : St_hypothesis := hypothesis MainClauses.IntegralRep.places
  have h_finite_part : St_finite_part := finite_part MainClauses.IntegralRep.frobenius MainClauses.IntegralRep.places
  have h_occurs : St_occurs := occurs hB h_hypothesis h_finite_part h_coordinates h_extend_semisimple
  have h_decompose : St_decompose := decompose
  have h_simple_factor : St_simple_factor := simple_factor hC h_induced h_lattice
  have h_simple_part : St_simple_part := simple_part h_centre_field h_index h_constituent h_eigenspaces h_lattice h_schur h_induced h_section h_constituent_unique
  have h_generation : St_generation := generation h_pure h_block_sum h_embeds h_model h_occurs h_decompose h_simple_factor h_simple_part h_system h_constituent_unique h_section h_schur MainClauses.IntegralRep.embedding MainClauses.IntegralRep.frobenius
  have h_product : St_product := product
  have h_hom_tate : St_hom_tate := hom_tate h_faltings h_product h_induced h_lattice
  have h_transport_pair : St_transport_pair := transport_pair hC h_lattice
  have h_distinct : St_distinct := distinct h_hom_tate h_induced h_faltings
  have h_isogeny : St_isogeny := isogeny hC h_hom_tate h_transport_pair h_transport_constituent h_distinct h_faltings h_induced
  have h_free : St_free := free hD h_isogeny h_block_sum h_section h_index MainClauses.IntegralRep.split_unique MainClauses.IntegralRep.embedding MainClauses.IntegralRep.frobenius MainClauses.IntegralRep.places
  have h_rank : St_rank := rank h_index h_constituent h_constituent_unique MainClauses.IntegralRep.frobenius MainClauses.IntegralRep.places
  have h_traces : St_traces := traces hF h_distinct h_index MainClauses.IntegralRep.split_unique
  have h_cm : St_cm := cm
  have h_centre : St_centre := centre h_traces h_cm h_system h_index
  have h_dual : St_dual := dual h_system h_system_unique
  core_of h_system h_system_unique h_equivalence h_transport h_sums h_generation h_free h_index h_compatible h_rank h_traces h_centre h_dual

end MainClauses.AbelianCuspForms

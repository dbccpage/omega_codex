import Bicategory
import CoherenceTheorems
import CompactlyGenerated
import DGCategory
import DendroidalSet
import DerivedCategory
import DoubleCategory
import Enriched
import ModelCategory
import OperadicNerve
import Ribbon
import SimplicialSet
import StableInfinityCategory
import Triangulated
import TwoCategory

namespace Reasoning.GradeOne.HigherCategories

-- OWE-4474
theorem whisker_exchange :
    (type_of% @_root_.HigherCategoryTheory.Bicategory.whisker_exchange) :=
  @_root_.HigherCategoryTheory.Bicategory.whisker_exchange

-- OWE-4477
theorem interchange_law_theorem_laws :
    (type_of% @_root_.HigherCategoryTheory.interchange_law_theorem) ∧
    (type_of% @_root_.HigherCategoryTheory.monoidal_interchange_theorem) ∧
    (type_of% @_root_.HigherCategoryTheory.ribbon_twist_product_theorem) :=
  ⟨@_root_.HigherCategoryTheory.interchange_law_theorem,
   @_root_.HigherCategoryTheory.monoidal_interchange_theorem,
   @_root_.HigherCategoryTheory.ribbon_twist_product_theorem⟩

-- OWE-4478
theorem quantum_dim_def_theorem :
    (type_of% @_root_.HigherCategoryTheory.quantum_dim_def_theorem) :=
  @_root_.HigherCategoryTheory.quantum_dim_def_theorem

-- OWE-4479
theorem cartesian_pentagon_theorem :
    (type_of% @_root_.HigherCategoryTheory.cartesian_pentagon_theorem) :=
  @_root_.HigherCategoryTheory.cartesian_pentagon_theorem

-- OWE-4480
theorem cartesian_triangle_theorem :
    (type_of% @_root_.HigherCategoryTheory.cartesian_triangle_theorem) :=
  @_root_.HigherCategoryTheory.cartesian_triangle_theorem

-- OWE-4481
theorem strict_pentagon_equality_paths_laws :
    (type_of% @_root_.HigherCategoryTheory.strict_pentagon_equality_paths) ∧
    (type_of% @_root_.HigherCategoryTheory.strict_triangle_equality_paths) :=
  ⟨@_root_.HigherCategoryTheory.strict_pentagon_equality_paths,
   @_root_.HigherCategoryTheory.strict_triangle_equality_paths⟩

-- OWE-4482
theorem compact_factorization_laws :
    (type_of% @_root_.HigherCategoryTheory.compact_factorization) ∧
    (type_of% @_root_.HigherCategoryTheory.compact_id_factorization) :=
  ⟨@_root_.HigherCategoryTheory.compact_factorization,
   @_root_.HigherCategoryTheory.compact_id_factorization⟩

-- OWE-4483
theorem d_sq_zero_laws :
    (type_of% @_root_.HigherCategoryTheory.DGCategory.d_sq_zero) ∧
    (type_of% @_root_.HigherCategoryTheory.DGCategory.leibniz_rule) ∧
    (type_of% @_root_.HigherCategoryTheory.DGCategory.h0_preserves_id) ∧
    (type_of% @_root_.HigherCategoryTheory.DGCategory.h0_preserves_comp) :=
  ⟨@_root_.HigherCategoryTheory.DGCategory.d_sq_zero,
   @_root_.HigherCategoryTheory.DGCategory.leibniz_rule,
   @_root_.HigherCategoryTheory.DGCategory.h0_preserves_id,
   @_root_.HigherCategoryTheory.DGCategory.h0_preserves_comp⟩

-- OWE-4485
theorem deg_add_left_laws :
    (type_of% @_root_.HigherCategoryTheory.deg_add_left) ∧
    (type_of% @_root_.HigherCategoryTheory.deg_add_right) ∧
    (type_of% @_root_.HigherCategoryTheory.deg_assoc) ∧
    (type_of% @_root_.HigherCategoryTheory.neg_one_add_one) :=
  ⟨@_root_.HigherCategoryTheory.deg_add_left,
   @_root_.HigherCategoryTheory.deg_add_right,
   @_root_.HigherCategoryTheory.deg_assoc,
   @_root_.HigherCategoryTheory.neg_one_add_one⟩

-- OWE-4486
theorem h0_homotopy_invariant :
    (type_of% @_root_.HigherCategoryTheory.DGCategory.h0_homotopy_invariant) :=
  @_root_.HigherCategoryTheory.DGCategory.h0_homotopy_invariant

-- OWE-4487
theorem linearTree2_contracted_inputs :
    (type_of% @_root_.HigherCategoryTheory.linearTree2_contracted_inputs) :=
  @_root_.HigherCategoryTheory.linearTree2_contracted_inputs

-- OWE-4489
theorem dendroidal_simplicial_nerve_agreement :
    (type_of% @_root_.HigherCategoryTheory.dendroidal_simplicial_nerve_agreement) :=
  @_root_.HigherCategoryTheory.dendroidal_simplicial_nerve_agreement

-- OWE-4491
theorem idChainMap_is_quasi_iso :
    (type_of% @_root_.HigherCategoryTheory.idChainMap_is_quasi_iso) :=
  @_root_.HigherCategoryTheory.idChainMap_is_quasi_iso

-- OWE-4493
theorem interchange_law :
    (type_of% @_root_.HigherCategoryTheory.DoubleCategory.interchange_law) :=
  @_root_.HigherCategoryTheory.DoubleCategory.interchange_law

-- OWE-4494
theorem enriched_assoc_commutes_laws :
    (type_of% @_root_.HigherCategoryTheory.EnrichedCategory.enriched_assoc_commutes) ∧
    (type_of% @_root_.HigherCategoryTheory.EnrichedCategory.enriched_left_unit_commutes) ∧
    (type_of% @_root_.HigherCategoryTheory.EnrichedCategory.enriched_right_unit_commutes) :=
  ⟨@_root_.HigherCategoryTheory.EnrichedCategory.enriched_assoc_commutes,
   @_root_.HigherCategoryTheory.EnrichedCategory.enriched_left_unit_commutes,
   @_root_.HigherCategoryTheory.EnrichedCategory.enriched_right_unit_commutes⟩

-- OWE-4500
theorem comp_weak_equiv_laws :
    (type_of% @_root_.HigherCategoryTheory.comp_weak_equiv) ∧
    (type_of% @_root_.HigherCategoryTheory.left_cancel_weak_equiv) ∧
    (type_of% @_root_.HigherCategoryTheory.right_cancel_weak_equiv) :=
  ⟨@_root_.HigherCategoryTheory.comp_weak_equiv,
   @_root_.HigherCategoryTheory.left_cancel_weak_equiv,
   @_root_.HigherCategoryTheory.right_cancel_weak_equiv⟩

-- OWE-4502
theorem fillInnerHorn2_1_matches_d0_laws :
    (type_of% @_root_.HigherCategoryTheory.fillInnerHorn2_1_matches_d0) ∧
    (type_of% @_root_.HigherCategoryTheory.missingFace_d1_source_target) ∧
    (type_of% @_root_.HigherCategoryTheory.fillInnerHorn2_1_matches_d2) :=
  ⟨@_root_.HigherCategoryTheory.fillInnerHorn2_1_matches_d0,
   @_root_.HigherCategoryTheory.missingFace_d1_source_target,
   @_root_.HigherCategoryTheory.fillInnerHorn2_1_matches_d2⟩

-- OWE-4503
theorem operadic_nerve_is_quasi_category :
    (type_of% @_root_.HigherCategoryTheory.operadic_nerve_is_quasi_category) :=
  @_root_.HigherCategoryTheory.operadic_nerve_is_quasi_category

-- OWE-4504
theorem operadic_nerve_id_preservation_laws :
    (type_of% @_root_.HigherCategoryTheory.operadic_nerve_id_preservation) ∧
    (type_of% @_root_.HigherCategoryTheory.operadic_nerve_composition_associative) :=
  ⟨@_root_.HigherCategoryTheory.operadic_nerve_id_preservation,
   @_root_.HigherCategoryTheory.operadic_nerve_composition_associative⟩

-- OWE-4507
theorem quantumTrace_id_eq_quantumDim :
    (type_of% @_root_.HigherCategoryTheory.RibbonCategory.quantumTrace_id_eq_quantumDim) :=
  @_root_.HigherCategoryTheory.RibbonCategory.quantumTrace_id_eq_quantumDim

-- OWE-4508
theorem source_identity_laws :
    (type_of% @_root_.HigherCategoryTheory.source_identity) ∧
    (type_of% @_root_.HigherCategoryTheory.target_identity) :=
  ⟨@_root_.HigherCategoryTheory.source_identity,
   @_root_.HigherCategoryTheory.target_identity⟩

-- OWE-4509
theorem kan_complex_is_quasi_category :
    (type_of% @_root_.HigherCategoryTheory.kan_complex_is_quasi_category) :=
  @_root_.HigherCategoryTheory.kan_complex_is_quasi_category

-- OWE-4510
theorem suspension_id_comp_laws :
    (type_of% @_root_.HigherCategoryTheory.suspension_id_comp) ∧
    (type_of% @_root_.HigherCategoryTheory.sigma_omega_counit_invertible) ∧
    (type_of% @_root_.HigherCategoryTheory.omega_sigma_unit_invertible) :=
  ⟨@_root_.HigherCategoryTheory.suspension_id_comp,
   @_root_.HigherCategoryTheory.sigma_omega_counit_invertible,
   @_root_.HigherCategoryTheory.omega_sigma_unit_invertible⟩

-- OWE-4511
theorem TR2_rotation_laws :
    (type_of% @_root_.HigherCategoryTheory.TriangulatedCategory.TR2_rotation) ∧
    (type_of% @_root_.HigherCategoryTheory.TriangulatedCategory.distinguished_comp_zero) ∧
    (type_of% @_root_.HigherCategoryTheory.TriangulatedCategory.octahedral_braid) :=
  ⟨@_root_.HigherCategoryTheory.TriangulatedCategory.TR2_rotation,
   @_root_.HigherCategoryTheory.TriangulatedCategory.distinguished_comp_zero,
   @_root_.HigherCategoryTheory.TriangulatedCategory.octahedral_braid⟩

-- OWE-4512
theorem eqToIso2_refl :
    (type_of% @_root_.HigherCategoryTheory.eqToIso2_refl) :=
  @_root_.HigherCategoryTheory.eqToIso2_refl

end Reasoning.GradeOne.HigherCategories

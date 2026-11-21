import Topology50

namespace Reasoning.GradeOne.Topology

-- OWE-4596
theorem thm_05_isClosed_union_laws :
    (type_of% @_root_.SymbolGame.Topology.thm_05_isClosed_union) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_06_isOpen_union) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_11_interior_maximal) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_12_closure_minimal) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_13_interior_interior) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_14_closure_closure) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_15_interior_mono) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_16_closure_mono) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_17_frontier_eq_diff) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_18_frontier_subset_closure) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_19_frontier_inter_interior_empty) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_20_isOpen_frontier_disjoint) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_21_isClosed_frontier_subset) ∧
    (type_of% @_root_.SymbolGame.Topology.thm_22_continuous_id) :=
  ⟨@_root_.SymbolGame.Topology.thm_05_isClosed_union,
   @_root_.SymbolGame.Topology.thm_06_isOpen_union,
   @_root_.SymbolGame.Topology.thm_11_interior_maximal,
   @_root_.SymbolGame.Topology.thm_12_closure_minimal,
   @_root_.SymbolGame.Topology.thm_13_interior_interior,
   @_root_.SymbolGame.Topology.thm_14_closure_closure,
   @_root_.SymbolGame.Topology.thm_15_interior_mono,
   @_root_.SymbolGame.Topology.thm_16_closure_mono,
   @_root_.SymbolGame.Topology.thm_17_frontier_eq_diff,
   @_root_.SymbolGame.Topology.thm_18_frontier_subset_closure,
   @_root_.SymbolGame.Topology.thm_19_frontier_inter_interior_empty,
   @_root_.SymbolGame.Topology.thm_20_isOpen_frontier_disjoint,
   @_root_.SymbolGame.Topology.thm_21_isClosed_frontier_subset,
   @_root_.SymbolGame.Topology.thm_22_continuous_id⟩

-- OWE-4597
theorem thm_23_continuous_comp :
    (type_of% @_root_.SymbolGame.Topology.thm_23_continuous_comp) :=
  @_root_.SymbolGame.Topology.thm_23_continuous_comp

-- OWE-4599
theorem thm_40_isHomeo_trans :
    (type_of% @_root_.SymbolGame.Topology.thm_40_isHomeo_trans) :=
  @_root_.SymbolGame.Topology.thm_40_isHomeo_trans

open SymbolGame.Topology in
theorem open_intersection_closed_complement {α : Type} [t : TopologicalSpace α]
    (s u : Set α) : (isOpen s → isOpen u → isOpen (Set.inter s u)) ∧
    (isClosed s ↔ isOpen (Set.compl s)) :=
  ⟨t.isOpen_inter s u, Iff.rfl⟩

end Reasoning.GradeOne.Topology

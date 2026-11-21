import DendroidalSet
import UseOnceTerms
import IsolatedRoots
import WitnessedDifference.LocalToGlobalConfluence

namespace Reasoning.GradeTwo.SourceResults
open HigherCategoryTheory

theorem linear_horn_faces :
    (type_of% @fillLinear_matches_top) ∧ (type_of% @fillLinear_matches_bot) ∧
    (type_of% @fillLinear_inner_face_eq_composite) ∧ (type_of% @dendroidal_linear_inner_horn_fills) :=
  ⟨@fillLinear_matches_top, @fillLinear_matches_bot, @fillLinear_inner_face_eq_composite,
    @dendroidal_linear_inner_horn_fills⟩

open WitnessedDifference.LocalToGlobalConfluence

/-- Scale and index as in the dyadic source. A single contraction decrements the index. -/
inductive Contract : Nat × Nat → Nat × Nat → Prop where
  | pred (k i : Nat) : Contract (k,i+1) (k,i)

private theorem toZero (k i : Nat) : ReflTransStep Contract (k,i) (k,0) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .step (.pred k i) ih

private theorem scale {x y} (r : ReflTransStep Contract x y) : x.1 = y.1 := by
  induction r with
  | refl => rfl
  | step h _ ih => cases h; exact ih

theorem interval_confluence : IsConfluent Contract := by
  intro x y z hy hz
  refine ⟨(x.1,0), ?_, ?_⟩
  · rw [scale hy]; exact toZero y.1 y.2
  · rw [scale hz]; exact toZero z.1 z.2

theorem equivalence_at_scale (x y : Nat × Nat) : Eqv Contract x y ↔ x.1 = y.1 := by
  rw [eqv_iff_joinable Contract interval_confluence]
  constructor
  · rintro ⟨z,h,k⟩; exact (scale h).trans (scale k).symm
  · intro eq
    exact ⟨(y.1,0), eq ▸ toZero x.1 x.2, toZero y.1 y.2⟩

private def linear_term_verdictsFixtures : Prop :=
    (type_of% UseOnceTerms.pos_in_scope) ∧
    (type_of% UseOnceTerms.pos_at_most_once) ∧
    (type_of% UseOnceTerms.pos_at_least_once) ∧
    (type_of% UseOnceTerms.pos_copy_kinds) ∧
    (type_of% UseOnceTerms.pos_type_exact) ∧
    (type_of% UseOnceTerms.own_neg_in_scope) ∧
    (type_of% UseOnceTerms.own_neg_at_most_once) ∧
    (type_of% UseOnceTerms.own_neg_at_least_once) ∧
    (type_of% UseOnceTerms.own_neg_copy_kinds) ∧
    (type_of% UseOnceTerms.own_neg_type_exact) ∧
    (type_of% UseOnceTerms.near_unused_in_scope) ∧
    (type_of% UseOnceTerms.near_unused_at_most_once) ∧
    (type_of% UseOnceTerms.near_unused_at_least_once) ∧
    (type_of% UseOnceTerms.near_unused_copy_kinds) ∧
    (type_of% UseOnceTerms.near_unused_type_exact) ∧
    (type_of% UseOnceTerms.near_type_in_scope) ∧
    (type_of% UseOnceTerms.near_type_at_most_once) ∧
    (type_of% UseOnceTerms.near_type_at_least_once) ∧
    (type_of% UseOnceTerms.near_type_copy_kinds) ∧
    (type_of% UseOnceTerms.near_type_type_exact) ∧
    (type_of% UseOnceTerms.near_twice_in_scope) ∧
    (type_of% UseOnceTerms.near_twice_at_most_once) ∧
    (type_of% UseOnceTerms.near_twice_at_least_once) ∧
    (type_of% UseOnceTerms.near_twice_copy_kinds) ∧
    (type_of% UseOnceTerms.near_twice_type_exact) ∧
    (type_of% UseOnceTerms.near_unbound_in_scope) ∧
    (type_of% UseOnceTerms.near_unbound_at_most_once) ∧
    (type_of% UseOnceTerms.near_unbound_at_least_once) ∧
    (type_of% UseOnceTerms.near_unbound_copy_kinds) ∧
    (type_of% UseOnceTerms.near_unbound_type_exact) ∧
    (type_of% UseOnceTerms.mut_in_scope) ∧
    (type_of% UseOnceTerms.mut_at_most_once) ∧
    (type_of% UseOnceTerms.mut_at_least_once) ∧
    (type_of% UseOnceTerms.mut_copy_kinds) ∧
    (type_of% UseOnceTerms.mut_type_exact)

open UseOnceTerms in
theorem linear_term_verdicts :
    (∀ ctx cp t ty,
      (inScope ctx cp t = true ∧ atMostOnce ctx cp t = true ∧ atLeastOnce ctx cp t = true ∧
        copyKinds ctx cp t = true ∧ typeExact ctx cp t ty = true) ↔
      let (st, inferred) := walk cp t (start ctx)
      st.okScope = true ∧ st.okOnce = true ∧ (∀ use ∈ st.uses, 1 ≤ use.2) ∧
        st.okKinds = true ∧ inferred = ty) ∧
    linear_term_verdictsFixtures := by
  constructor
  · intro ctx cp t ty
    simp [inScope, atMostOnce, atLeastOnce, copyKinds, typeExact]
  · exact ⟨UseOnceTerms.pos_in_scope,
   UseOnceTerms.pos_at_most_once,
   UseOnceTerms.pos_at_least_once,
   UseOnceTerms.pos_copy_kinds,
   UseOnceTerms.pos_type_exact,
   UseOnceTerms.own_neg_in_scope,
   UseOnceTerms.own_neg_at_most_once,
   UseOnceTerms.own_neg_at_least_once,
   UseOnceTerms.own_neg_copy_kinds,
   UseOnceTerms.own_neg_type_exact,
   UseOnceTerms.near_unused_in_scope,
   UseOnceTerms.near_unused_at_most_once,
   UseOnceTerms.near_unused_at_least_once,
   UseOnceTerms.near_unused_copy_kinds,
   UseOnceTerms.near_unused_type_exact,
   UseOnceTerms.near_type_in_scope,
   UseOnceTerms.near_type_at_most_once,
   UseOnceTerms.near_type_at_least_once,
   UseOnceTerms.near_type_copy_kinds,
   UseOnceTerms.near_type_type_exact,
   UseOnceTerms.near_twice_in_scope,
   UseOnceTerms.near_twice_at_most_once,
   UseOnceTerms.near_twice_at_least_once,
   UseOnceTerms.near_twice_copy_kinds,
   UseOnceTerms.near_twice_type_exact,
   UseOnceTerms.near_unbound_in_scope,
   UseOnceTerms.near_unbound_at_most_once,
   UseOnceTerms.near_unbound_at_least_once,
   UseOnceTerms.near_unbound_copy_kinds,
   UseOnceTerms.near_unbound_type_exact,
   UseOnceTerms.mut_in_scope,
   UseOnceTerms.mut_at_most_once,
   UseOnceTerms.mut_at_least_once,
   UseOnceTerms.mut_copy_kinds,
   UseOnceTerms.mut_type_exact⟩

private def sturm_verdictsFixtures : Prop :=
    (type_of% IsolatedRoots.pos_squarefree) ∧
    (type_of% IsolatedRoots.pos_ends_not_roots) ∧
    (type_of% IsolatedRoots.pos_isolating) ∧
    (type_of% IsolatedRoots.pos_values_exact) ∧
    (type_of% IsolatedRoots.own_neg_squarefree) ∧
    (type_of% IsolatedRoots.own_neg_ends_not_roots) ∧
    (type_of% IsolatedRoots.own_neg_isolating) ∧
    (type_of% IsolatedRoots.own_neg_values_exact) ∧
    (type_of% IsolatedRoots.near_value_squarefree) ∧
    (type_of% IsolatedRoots.near_value_ends_not_roots) ∧
    (type_of% IsolatedRoots.near_value_isolating) ∧
    (type_of% IsolatedRoots.near_value_values_exact) ∧
    (type_of% IsolatedRoots.near_repeated_squarefree) ∧
    (type_of% IsolatedRoots.near_repeated_ends_not_roots) ∧
    (type_of% IsolatedRoots.near_repeated_isolating) ∧
    (type_of% IsolatedRoots.near_repeated_values_exact) ∧
    (type_of% IsolatedRoots.near_end_root_squarefree) ∧
    (type_of% IsolatedRoots.near_end_root_ends_not_roots) ∧
    (type_of% IsolatedRoots.near_end_root_isolating) ∧
    (type_of% IsolatedRoots.near_end_root_values_exact) ∧
    (type_of% IsolatedRoots.near_wide_squarefree) ∧
    (type_of% IsolatedRoots.near_wide_ends_not_roots) ∧
    (type_of% IsolatedRoots.near_wide_isolating) ∧
    (type_of% IsolatedRoots.near_wide_values_exact) ∧
    (type_of% IsolatedRoots.mut_squarefree) ∧
    (type_of% IsolatedRoots.mut_ends_not_roots) ∧
    (type_of% IsolatedRoots.mut_isolating) ∧
    (type_of% IsolatedRoots.mut_values_exact)

open IsolatedRoots in
theorem sturm_verdicts :
    (∀ p a b va vb,
      (squarefree p = true ∧ endsNotRoots p a b = true ∧ isolating p a b = true ∧
        valuesExact p a b va vb = true) ↔
      ((chain p).getLastD []).length = 1 ∧ evalP p a ≠ 0 ∧ evalP p b ≠ 0 ∧
        changes (chain p) a = changes (chain p) b + 1 ∧ evalP p a = va ∧ evalP p b = vb) ∧
    sturm_verdictsFixtures := by
  constructor
  · intro p a b va vb
    simp [squarefree, endsNotRoots, isolating, valuesExact, and_assoc]
  · exact ⟨IsolatedRoots.pos_squarefree,
   IsolatedRoots.pos_ends_not_roots,
   IsolatedRoots.pos_isolating,
   IsolatedRoots.pos_values_exact,
   IsolatedRoots.own_neg_squarefree,
   IsolatedRoots.own_neg_ends_not_roots,
   IsolatedRoots.own_neg_isolating,
   IsolatedRoots.own_neg_values_exact,
   IsolatedRoots.near_value_squarefree,
   IsolatedRoots.near_value_ends_not_roots,
   IsolatedRoots.near_value_isolating,
   IsolatedRoots.near_value_values_exact,
   IsolatedRoots.near_repeated_squarefree,
   IsolatedRoots.near_repeated_ends_not_roots,
   IsolatedRoots.near_repeated_isolating,
   IsolatedRoots.near_repeated_values_exact,
   IsolatedRoots.near_end_root_squarefree,
   IsolatedRoots.near_end_root_ends_not_roots,
   IsolatedRoots.near_end_root_isolating,
   IsolatedRoots.near_end_root_values_exact,
   IsolatedRoots.near_wide_squarefree,
   IsolatedRoots.near_wide_ends_not_roots,
   IsolatedRoots.near_wide_isolating,
   IsolatedRoots.near_wide_values_exact,
   IsolatedRoots.mut_squarefree,
   IsolatedRoots.mut_ends_not_roots,
   IsolatedRoots.mut_isolating,
   IsolatedRoots.mut_values_exact⟩

/-- Limit ten leaves 37² untouched. The square branch returns (1,37) although
the remaining factor exceeds the limit cubed. Compare the non-square 11²·13. -/
theorem square_cofactor_exception :
    10^3 ≤ 37^2 ∧ (∀ p : Fin 11, 2 ≤ p.val → 37^2 % p.val ≠ 0) ∧
    37^2 = 1 * 37^2 ∧ 10^3 ≤ 11^2*13 := by decide

end Reasoning.GradeTwo.SourceResults

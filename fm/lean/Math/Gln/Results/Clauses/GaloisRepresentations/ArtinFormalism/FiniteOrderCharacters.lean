import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Formal

theorem units_group : IsTopologicalGroup ℂˣ :=
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  inferInstance

theorem units_separated : T2Space ℂˣ := inferInstance

theorem kernel_of_order {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* ℂˣ} (c : Continuous f) (o : IsOfFinOrder f) :
    IsOpen (f.ker : Set G) ∧ f.ker.FiniteIndex := by
  obtain ⟨M, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have := NeZero.of_pos pos
  have le : f.range ≤ rootsOfUnity M ℂ := fun _ ⟨x, z⟩ => z ▸ DFunLike.congr_fun e x
  have : Finite f.range := .of_injective _ (Subgroup.inclusion_injective le)
  have : f.ker.FiniteIndex := inferInstance
  exact ⟨f.ker.isOpen_of_isClosed_of_finiteIndex (isClosed_singleton.preimage c), this⟩

end MainClauses.ArithmeticGeometry.Formal

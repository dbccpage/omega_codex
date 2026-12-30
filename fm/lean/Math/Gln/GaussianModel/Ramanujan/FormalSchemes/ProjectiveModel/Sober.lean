import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.Sober

namespace RamanujanBound.Formal
open Topology Set
variable {Z Y W : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace W] {j : Z → Y} {f : Z → W}

structure VeryDense (j : Z → Y) : Prop where
  isInducing : IsInducing j
  subset {C D : Set Y} : IsClosed C → IsClosed D → j ⁻¹' C ⊆ j ⁻¹' D → C ⊆ D

namespace VeryDense

theorem of_closedPoints [JacobsonSpace Y] (h : IsInducing j) (r : range j = closedPoints Y) : VeryDense j :=
  ⟨h, fun {C D} c d l => by
    rw [← closure_inter_closedPoints c, ← r, ← image_preimage_eq_inter_range]
    exact closure_minimal (image_subset_iff.2 l) d⟩

theorem mem_iff (h : VeryDense j) {C : Set Y} (c : IsClosed C) {y : Y} : j ⁻¹' closure {y} ⊆ j ⁻¹' C ↔ y ∈ C :=
  ⟨fun l => h.subset isClosed_closure c l (subset_closure rfl), fun m => preimage_mono (closure_minimal (singleton_subset_iff.2 m) c)⟩

theorem isIrreducible (h : VeryDense j) (y : Y) : IsIrreducible (j ⁻¹' closure {y}) := by
  refine ⟨nonempty_iff_ne_empty.2 fun e => (h.mem_iff isClosed_empty).1 e.le, isPreirreducible_iff_isClosed_union_isClosed.2 fun _ _ c' d' l => ?_⟩
  obtain ⟨C, c, rfl⟩ := h.isInducing.isClosed_iff.1 c'
  obtain ⟨D, d, rfl⟩ := h.isInducing.isClosed_iff.1 d'
  exact Or.imp (h.mem_iff c).2 (h.mem_iff d).2 ((h.mem_iff (C := C ∪ D) (c.union d)).1 l)

theorem exists_map [QuasiSober W] (h : VeryDense j) (hf : Continuous f) :
    ∃ g : Y → W, Continuous g ∧ ∀ C D, IsClosed C → IsClosed D → j ⁻¹' C = f ⁻¹' D → g ⁻¹' D = C := by
  choose g hg using fun y => QuasiSober.sober ((h.isIrreducible y).image f hf.continuousOn).closure isClosed_closure
  have (C D) (c : IsClosed C) (d : IsClosed D) (e : j ⁻¹' C = f ⁻¹' D) : g ⁻¹' D = C := ext fun y => by
    rw [mem_preimage, (hg y).mem_closed_set_iff d, d.closure_subset_iff, image_subset_iff, ← e, h.mem_iff c]
  refine ⟨g, continuous_iff_isClosed.2 fun D d => ?_, this⟩
  obtain ⟨C, c, e⟩ := h.isInducing.isClosed_iff.1 (d.preimage hf)
  rwa [this C D c d e]

theorem exists_homeomorph [QuasiSober Y] [QuasiSober W] [T0Space Y] [T0Space W] (h : VeryDense j) (h' : VeryDense f) :
    ∃ e : Y ≃ₜ W, ∀ x, e (j x) = f x := by
  obtain ⟨g, cg, hg⟩ := h.exists_map h'.isInducing.continuous
  obtain ⟨g', cg', hg'⟩ := h'.exists_map h.isInducing.continuous
  refine ⟨⟨⟨g, g', fun y => ?_, fun y => ?_⟩, cg, cg'⟩, fun x => ?_⟩ <;> refine (inseparable_iff_forall_isClosed.2 fun C c => ?_).eq
  · obtain ⟨D, d, e⟩ := h'.isInducing.isClosed_iff.1 (c.preimage h.isInducing.continuous)
    exact (Set.ext_iff.1 (hg' D C d c e) _).trans (Set.ext_iff.1 (hg C D c d e.symm) y)
  all_goals obtain ⟨D, d, e⟩ := h.isInducing.isClosed_iff.1 (c.preimage h'.isInducing.continuous)
  · exact (Set.ext_iff.1 (hg D C d c e) _).trans (Set.ext_iff.1 (hg' C D c d e.symm) y)
  · exact (Set.ext_iff.1 (hg D C d c e) _).trans (Set.ext_iff.1 e x)

end VeryDense
end RamanujanBound.Formal

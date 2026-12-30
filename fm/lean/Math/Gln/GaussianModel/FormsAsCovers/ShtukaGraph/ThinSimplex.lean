import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Geometry.Convex.Cone.Basic

namespace FormsAsCovers.Graph
open Filter Topology Module Finset
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ω U : ConvexCone ℝ V} {v : V}

omit [FiniteDimensional ℝ V] in
theorem add_sum_mem {ι : Type*} {s : Finset ι} {a : ι → ℝ} {w : ι → V} (m : v ∈ U) (h : ∀ i, a i = 0 ∨ 0 < a i ∧ w i ∈ U) : v + ∑ i ∈ s, a i • w i ∈ U := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih =>
    rw [sum_cons, add_left_comm]
    obtain e | ⟨p, q⟩ := h i
    exacts [by simpa [e], U.add_mem (U.smul_mem p q) ih]

theorem exists_simplex (hΩ : IsOpen (Ω : Set V)) (hU : IsOpen (U : Set V)) (le : U ≤ Ω) (ne : (U : Set V).Nonempty) (two : 2 ≤ finrank ℝ V) (m : v ∈ Ω)
    (z : v ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ V) (o : ι), (∀ i, b i ∈ Ω) ∧ (∀ i, 0 < b.coord i v) ∧
      ∀ y, 0 < b.coord o y → (∀ i, b.coord o y ≤ b.coord i y) → y ∈ U := by
  classical
  obtain ⟨ι, _, b, o, e, mem⟩ : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ V) (o : ι), b o = v ∧ ∀ i ≠ o, b i ∈ U := by
    have ind : LinearIndepOn ℝ id {v} := .singleton z
    have sub : {v} ⊆ insert v (U : Set V) := by simp
    have top := (Submodule.eq_top_of_nonempty_interior' (.span ℝ (insert v (U : Set V)))
      (ne.mono (interior_maximal ((Set.subset_insert ..).trans Submodule.subset_span) hU))).ge
    obtain ⟨o, e⟩ := Basis.subset_extendLe ind sub top rfl
    exact ⟨_, FiniteDimensional.fintypeBasisIndex (.extendLe ind sub top), _, o, e, fun i n =>
      (Basis.extendLe_subset ind sub top ⟨i, rfl⟩).resolve_left fun k => n (Basis.injective _ (k.trans e.symm))⟩
  have card := finrank_eq_card_basis b
  obtain ⟨w, ew⟩ : ∃ w, ∑ i ∈ univ.erase o, b i = w := ⟨_, rfl⟩
  have hw : w ∈ U := ew ▸ sum_induction_nonempty _ (· ∈ U) (fun _ _ a b => U.add_mem a b) (card_pos.1 (by simp; omega)) fun i h => mem i (ne_of_mem_erase h)
  have near {W : Set V} (op : IsOpen W) {x} (m : x ∈ W) (y) : ∃ t > (0 : ℝ), x + t • y ∈ W :=
    ((Continuous.tendsto' (f := fun t : ℝ => x + t • y) (by fun_prop) 0 x (by simp)).eventually_mem (op.mem_nhds m)).exists_gt
  obtain ⟨ε, zε, hε⟩ := near hΩ m (-w)
  obtain ⟨κ, zκ, hκ⟩ := near hU hw (v + ε • -w)
  set c := Function.update b o (κ • (v + ε • -w))
  have sum (s t : ℝ) : ∑ i, (if i = o then s else t) • c i = s • κ • (v + ε • -w) + t • w := by
    rw [← add_sum_erase _ _ (mem_univ o), sum_congr rfl (g := (t • b ·)) fun i h => by simp [c, ne_of_mem_erase h], ← smul_sum, ew]; simp [c]
  have ev : ∑ i, (if i = o then κ⁻¹ else ε) • c i = v := by rw [sum, inv_smul_smul₀ zκ.ne']; simp
  obtain ⟨b', q⟩ : ∃ b' : Basis ι ℝ V, ⇑b' = c := by
    refine ⟨basisOfTopLeSpanOfCardEqFinrank c (b.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) card.symm, by simp⟩
    obtain rfl | n := eq_or_ne i o
    exacts [(Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, ev.trans e.symm⟩, Submodule.subset_span ⟨i, by simp [c, n]⟩]
  replace mem (i) (n : i ≠ o) : b' i ∈ U := by simpa [q, c, n] using mem i n
  refine ⟨ι, inferInstance, b', o, fun i => ?_, fun i => ?_, fun y p l => ?_⟩
  · obtain rfl | n := eq_or_ne i o
    exacts [by simpa [q, c] using Ω.smul_mem zκ hε, le (mem i n)]
  · rw [← ev, ← q, Basis.coord_apply, b'.repr_sum_self]; positivity
  · have all : ∑ i, b' i ∈ U := by have := sum 1 1; simp only [ite_self, one_smul] at this; rwa [q, this, add_comm]
    simpa [sub_smul, smul_sum] using add_sum_mem (s := univ) (w := b') (U.smul_mem p all) fun i =>
      (sub_nonneg.2 (l i)).eq_or_lt'.imp_right fun k => ⟨k, mem i (by rintro rfl; simp at k)⟩

end FormsAsCovers.Graph

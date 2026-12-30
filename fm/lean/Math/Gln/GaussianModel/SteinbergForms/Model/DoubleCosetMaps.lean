import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Algebra.ContinuousMonoidHom

namespace SteinbergForms
open Filter Topology MeasureTheory
open scoped Pointwise

variable {G : Type*} [Group G] {U : Subgroup G} {f : G → G}

variable (U f) in
def KeepsCosets : Prop := ∀ g, ∃ u ∈ U, ∃ v ∈ U, f g = u * g * v

namespace KeepsCosets

theorem mapsTo (h : KeepsCosets U f) (K : Set G) : Set.MapsTo f (U * K * U) (U * K * U) := by
  rintro _ ⟨_, ⟨a, p, g, m, rfl⟩, b, q, rfl⟩
  obtain ⟨u, r, v, s, e⟩ := h (a * g * b)
  exact ⟨_, ⟨_, U.mul_mem r p, g, m, rfl⟩, _, U.mul_mem q s, by simp only [e]; group⟩

theorem subset (U : Subgroup G) (K : Set G) : K ⊆ U * K * U := (Set.subset_mul_right K U.one_mem).trans (Set.subset_mul_left _ U.one_mem)

theorem symm {f : G ≃ G} (h : KeepsCosets U f) : KeepsCosets U f.symm := f.surjective.forall.2 fun g =>
  let ⟨u, p, v, q, e⟩ := h g
  ⟨u⁻¹, inv_mem p, v⁻¹, inv_mem q, by rw [f.symm_apply_apply, e]; group⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] (c : IsCompact (U : Set G))
include c

theorem exists_tendsto (h : KeepsCosets U f) (𝒰 : Ultrafilter ℕ) (g : G) : ∃ s, Tendsto (f^[·] g) 𝒰 (𝓝 s) :=
  (((c.mul (isCompact_singleton (x := g))).mul c).ultrafilter_le_nhds' (𝒰.map (f^[·] g))
    (Ultrafilter.mem_map.2 (univ_mem' fun n => (h.mapsTo {g}).iterate n (subset U _ rfl)))).imp fun _ => And.right

theorem exists_ultrafilter_tendsto_iterate (h : KeepsCosets U f) {I α : Type*} [PseudoMetricSpace α] {Φ : I → G → α} (t : ∀ i, Continuous (Φ i))
    (d : ∀ i g g', dist (Φ i (f g)) (Φ i (f g')) = dist (Φ i g) (Φ i g')) :
    ∃ 𝒰 : Ultrafilter ℕ, ∀ i g, Tendsto (fun n => Φ i (f (f^[n] g))) 𝒰 (𝓝 (Φ i g)) := by
  refine ⟨(hyperfilter ℕ).bind fun a => (hyperfilter ℕ).map (· - a - 1), fun i g => Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨s, l⟩ := h.exists_tendsto c (hyperfilter ℕ) g
  have l := Metric.tendsto_nhds.1 (((t i).tendsto s).comp l) _ (half_pos p)
  have d (n g g') : dist (Φ i (f^[n] g)) (Φ i (f^[n] g')) = dist (Φ i g) (Φ i g') := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', d, ih]
  show ∀ᶠ a in hyperfilter ℕ, ∀ᶠ b in hyperfilter ℕ, dist (Φ i (f (f^[b - a - 1] g))) (Φ i g) < ε
  filter_upwards [l] with a x
  filter_upwards [l, Nat.hyperfilter_le_atTop (eventually_gt_atTop a)] with b y (lt : a < b)
  rw [← d a, ← Function.iterate_succ_apply' f, ← Function.iterate_add_apply, show a + (b - a - 1).succ = b by omega]
  exact (dist_triangle_right ..).trans_lt ((add_lt_add y x).trans_eq (add_halves ε))

variable [LocallyCompactSpace G]

protected theorem continuous (h : KeepsCosets U f) (t : IsClosed {p : G × G | f p.1 = p.2}) : Continuous f :=
  continuous_iff_ultrafilter.2 fun g 𝒰 l => by
    obtain ⟨K, k, n⟩ := exists_compact_mem_nhds g
    obtain ⟨s, -, r⟩ := ((c.mul k).mul c).ultrafilter_le_nhds' (𝒰.map f)
      (Ultrafilter.mem_map.2 (mem_of_superset (l n) fun _ m => h.mapsTo K (subset U K m)))
    obtain rfl : f g = s := t.mem_of_tendsto (Tendsto.prodMk_nhds (mx := id) (my := f) l r) (.of_forall fun _ => rfl)
    exact r

theorem measurePreserving [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {α : G ≃ₜ* G} (h : KeepsCosets U α) (μ : Measure G)
    [μ.IsHaarMeasure] : MeasurePreserving α μ μ := by
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds (1 : G)
  have e := (μ.map α).isMulLeftInvariant_eq_smul μ
  have i : α ⁻¹' (U * K * U) = U * K * U :=
    Set.Subset.antisymm (fun g m => α.symm_apply_apply g ▸ (symm (f := α.toEquiv) h).mapsTo K m) (h.mapsTo K)
  have r : μ.map α (U * K * U) = μ (U * K * U) := (α.toHomeomorph.measurableEmbedding.map_apply ..).trans (congrArg μ i)
  rw [e, Measure.coe_nnreal_smul_apply, ENNReal.mul_eq_right (μ.measure_pos_of_mem_nhds (mem_of_superset n (subset U K))).ne'
    ((c.mul k).mul c).measure_ne_top, ENNReal.coe_eq_one] at r
  exact ⟨(map_continuous α).measurable, by rwa [r, one_smul] at e⟩

end KeepsCosets
end SteinbergForms

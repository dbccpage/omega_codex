import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Defs

namespace RankTwoForms.Arithmetic.Legs
open Filter Topology MeasureTheory

variable {Λ : Legs} {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X} {𝒱 : Ultrafilter (ℕ × X)}

theorem HasMeasureBoundedBelow.eventually (H : Λ.HasMeasureBoundedBelow μ 𝒱) {R : ℕ × X → Prop} (t : Tendsto (fun n => μ n {x | ¬R (n, x)}) Λ.𝒰 (𝓝 0)) : ∀ᶠ y in 𝒱, R y := by
  by_contra h
  obtain ⟨c, p, l⟩ := H _ (Ultrafilter.eventually_not.2 h)
  obtain ⟨n, a, b⟩ := (l.and (t.eventually_lt_const p)).exists
  exact a.not_gt b

theorem HasMeasureBoundedBelow.tendsto (H : Λ.HasMeasureBoundedBelow μ 𝒱) : Tendsto (Prod.fst : ℕ × X → ℕ) 𝒱 Λ.𝒰 := fun S s =>
  H.eventually (R := fun y => y.1 ∈ S) (tendsto_const_nhds.congr' (mem_of_superset s fun n m => by simp [m]))

theorem exists_weight_bound₂ {l : Filter (ℕ × X)} (h : ∀ G ∈ l, ∃ c > 0, ∀ᶠ n in Λ.𝒰, c ≤ μ n {x | (n, x) ∈ G}) : ∃ 𝒱 : Ultrafilter _, ↑𝒱 ≤ l ∧ Λ.HasMeasureBoundedBelow μ 𝒱 := by
  have iff (S : Set (ℕ × X)) : S ∈ GaussianFoundations.Integers.inMeasure Λ.𝒰 (fun n => (μ n).map (Prod.mk n)) ↔
      Tendsto (fun n => μ n {x | (n, x) ∉ S}) Λ.𝒰 (𝓝 0) := by
    simp only [GaussianFoundations.Integers.inMeasure, mem_comk, (measurableEmbedding_prodMk_left _).map_apply]; rfl
  have : (l ⊓ GaussianFoundations.Integers.inMeasure Λ.𝒰 fun n => (μ n).map (Prod.mk n)).NeBot := inf_neBot_iff.2 fun G g S s => by
    obtain ⟨c, p, k⟩ := h G g
    obtain ⟨n, a, b⟩ := (k.and (((iff S).1 s).eventually_lt_const p)).exists
    by_contra e
    exact (a.trans (measure_mono fun x m k => e ⟨_, m, k⟩)).not_gt b
  obtain ⟨𝒱, v⟩ := exists_ultrafilter_iff.2 this
  refine ⟨𝒱, v.trans inf_le_left, fun G g => ?_⟩
  by_contra! e
  refine Ultrafilter.compl_mem_iff_notMem.1 (v.trans inf_le_right ((iff _).2 (ENNReal.tendsto_nhds_zero.2 fun c p => ?_))) g
  exact (e c p).mono fun n l => by simpa using l.le

theorem exists_ultrafilter_measureBoundedBelow {G : Set (ℕ × X)} {c} (p : 0 < c) (h : ∀ᶠ n in Λ.𝒰, c ≤ μ n {x | (n, x) ∈ G}) : ∃ 𝒱 : Ultrafilter _, G ∈ 𝒱 ∧ Λ.HasMeasureBoundedBelow μ 𝒱 := by
  simpa using exists_weight_bound₂ (Λ := Λ) (μ := μ) (l := 𝓟 G) fun S s => ⟨c, p, h.mono fun n l => l.trans (measure_mono fun x m => s m)⟩

end RankTwoForms.Arithmetic.Legs

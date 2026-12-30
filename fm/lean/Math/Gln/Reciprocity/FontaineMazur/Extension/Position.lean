import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.Extension.Position.DirectIntegral
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic

open Filter Topology MeasureTheory MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'}

theorem Position.le_of_vadd_le {α β : Λ} (h : α +ᵥ G.o ≤ β +ᵥ G.o) : α ≤ β := by
  have := congrArg val (inf_of_le_left h)
  rw [← Lat.inf_vadd] at this
  exact inf_eq_left.1 (Depth.eq_of_le_of_size_le inf_le_left (by simpa using this.ge))

theorem Position.integrable {q : ℝ → Λ} (h : Antitone q) (Z : G.Lat) :
    IntervalIntegrable (fun θ => val ((q θ +ᵥ G.o) ⊓ Z)) volume 0 1 :=
  Antitone.intervalIntegrable fun _ _ le => val_mono (inf_le_inf_right _ (Lat.vadd_le_vadd (h le) le_rfl))

theorem Ground.exists_position [G.SplitPlaces] {Y : G.Lat} {α β : Λ} (ge : α +ᵥ G.o ≤ Y) (le : Y ≤ β +ᵥ G.o) :
    ∃ q : ℝ → Λ, Antitone q ∧ (∀ θ, α ≤ q θ ∧ q θ ≤ β) ∧
      ∀ Z, val (G.tensor.lat Y G.o ⊓ G.tensor.lat G.o Z) = ∫ θ in (0 : ℝ)..1, val ((q θ +ᵥ G.o) ⊓ Z) := by
  obtain rfl | lt := (Position.le_of_vadd_le (ge.trans le)).eq_or_lt
  · refine ⟨fun _ => α, antitone_const, by simp, fun Z => ?_⟩
    simpa [le.antisymm ge, G.unit_lat] using (G.rename IndexRelabelling.odd).val_lat ((α +ᵥ G.o) ⊓ Z)
  obtain ⟨Q, anti, fixed, eq⟩ := exists_scalars (G := G) (h := sub_pos.2 lt)
    ⟨-β +ᵥ Y, by simpa [Lat.le_neg_vadd_iff, vadd_vadd] using ge, Lat.neg_vadd_le_iff.2 le⟩
  choose q hq using fun θ => SplitPlaces.exists_eq_vadd (Y := β +ᵥ (Q θ).lat) fun f => by simp [fixed]
  have anti' : Antitone q := fun _ _ h => Position.le_of_vadd_le (G := G) (by
    rw [← hq, ← hq]; exact Lat.vadd_le_vadd le_rfl (anti h))
  refine ⟨q, anti', fun θ => ⟨Position.le_of_vadd_le (G := G) ?_, Position.le_of_vadd_le (G := G) ?_⟩, fun Z => ?_⟩
  · simpa [hq, vadd_vadd] using Lat.vadd_le_vadd (le_refl β) (Q θ).ge
  · rw [← hq]; exact Lat.vadd_le_vadd le_rfl (Q θ).le
  have := eq (-β +ᵥ Z)
  simp only [fun θ => eq_neg_vadd_iff.2 (hq θ), Tensor.lat_vadd, Tensor.vadd_lat, ← Lat.vadd_inf, Lat.val_vadd] at this
  rw [intervalIntegral.integral_add (Position.integrable anti' Z) intervalIntegrable_const] at this
  simpa using this

theorem Ground.exists_vadd_sum_le [G.SplitPlaces] {Y : G.Lat} {α β : Λ} (ge : α +ᵥ G.o ≤ Y) (le : Y ≤ β +ᵥ G.o)
    {ι : Type*} (s : Finset ι) (a : ℝ) (c : ι → ℝ) (Z : ι → G.Lat) : ∃ q, α ≤ q ∧ q ≤ β ∧
    a * val Y + ∑ i ∈ s, c i * val (G.tensor.lat Y G.o ⊓ G.tensor.lat G.o (Z i)) ≤
      a * size q + ∑ i ∈ s, c i * val ((q +ᵥ G.o) ⊓ Z i) := by
  obtain ⟨q, anti, mem, eq⟩ := exists_position ge le
  have whole : val Y = ∫ θ in (0 : ℝ)..1, size (q θ) := by
    have := eq (β +ᵥ G.o)
    rw [inf_of_le_left ((G.tensor.lat_mono le le_rfl).trans (by simp))] at this
    simpa [← Lat.inf_vadd, inf_of_le_left (mem _).2] using this
  have i₁ := (Antitone.intervalIntegrable (μ := volume) (a := 0) (b := 1) fun _ _ h => size_mono (anti h)).1.const_mul a
  have i₂ (i) (_ : i ∈ s) := (Position.integrable anti (Z i)).1.const_mul (c i)
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨θ, h⟩ := exists_integral_le (i₁.fun_add (integrable_finset_sum s i₂))
  rw [integral_add i₁ (integrable_finset_sum s i₂), integral_finset_sum s i₂] at h
  exact ⟨q θ, (mem θ).1, (mem θ).2, by
    simpa only [whole, eq, intervalIntegral.integral_of_le zero_le_one, integral_const_mul] using h⟩

theorem Ground.exists_dist_vadd_le [G.SplitPlaces] {Y : G.Lat} {α β : Λ} (ge : α +ᵥ G.o ≤ Y) (le : Y ≤ β +ᵥ G.o)
    (Z : G.Lat) : ∃ q, α ≤ q ∧ q ≤ β ∧ dist (q +ᵥ G.o) Z ≤ dist (G.tensor.lat Y G.o) (G.tensor.lat G.o Z) := by
  obtain ⟨q, h₁, h₂, h⟩ := exists_vadd_sum_le ge le {()} (-1) (fun _ => 2) fun _ => Z
  refine ⟨q, h₁, h₂, ?_⟩
  simp only [Finset.sum_singleton] at h
  simp only [dist_eq_val_add_sub, Tensor.val_lat, Lat.val_vadd, val_o, G.dim_eq]
  linarith

theorem Scales.GroundLimit.splitPlaces {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'}
    {H : ∀ i, Ground (Λs i)} (L : c.GroundLimit D H G') [∀ i, (H i).SplitPlaces] : G'.SplitPlaces := by
  refine ⟨fun {Y'} fixed => ?_⟩
  obtain ⟨δ', bounded⟩ := Y'.exists_boundedBy
  obtain ⟨δ, hδ, nonneg⟩ := D.exists_family_nonneg bounded.nonneg
  obtain ⟨Y, hY, b⟩ := L.exists_latLim_boundedBy bounded hδ nonneg
  choose q ge le near using fun i => Ground.exists_dist_vadd_le (b i).ge (b i).le (Y i)
  obtain ⟨q', hq⟩ := D.exists_lim (δ := q) <| hδ.norm_le.mono fun i h =>
    (norm_le_norm_of_abs_le_abs ((abs_le'.2 ⟨le i, neg_le.1 (ge i)⟩).trans (le_abs_self _))).trans h
  have := le_of_tendsto_of_tendsto' ((L.lat_vadd hq L.lat_o).tendsto_dist hY)
    ((L.tensor.lat hY L.lat_o).tendsto_dist (L.tensor.lat L.lat_o hY))
    fun i => div_le_div_of_nonneg_right (near i) (c.factor_pos i).le
  rw [G'.lat_unit, G'.unit_lat, fixed, fixed, dist_self] at this
  exact ⟨q', (dist_le_zero.1 this).symm⟩

theorem Ground.IsIteratedLimit.splitPlaces {φ} (h : G.IsIteratedLimit G' φ) [G.SplitPlaces] : G'.SplitPlaces := by
  induction h with
  | refl => assumption
  | limit L _ _ _ ih => exact L.splitPlaces

end FontaineMazurTheory

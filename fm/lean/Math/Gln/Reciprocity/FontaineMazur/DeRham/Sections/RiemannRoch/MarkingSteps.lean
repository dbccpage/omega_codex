import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Defs

noncomputable section

open MeasureTheory Real Set

namespace FontaineMazurTheory.DeRham

open Fibres

variable {Λ : DepthSpace} {W : Bundle Λ} {K : Type} {ι : Type*} {s : Finset ι} {b M : ℝ} {z : Marking K W} {u r : ι → ℝ}
  {y : ι → K → RealFiltration W.Sub}

theorem IsStep.eq_middle (step : IsStep b z s u r y) {j : ι} (hj : j ∈ s) : y j = z (u j + r j / 2 - log b) :=
  (step.eq j hj _ ⟨by linarith [step.pos j hj], by linarith [step.pos j hj]⟩).symm

theorem IsStep.sum_le (step : IsStep b z s u r y) {l h : ℝ} (le : l ≤ h) (within : ∀ j ∈ s, l ≤ u j ∧ u j + r j ≤ h) :
    ∑ j ∈ s, r j ≤ h - l := by
  have := measureReal_mono (μ := volume) (iUnion₂_subset fun j hj => Ico_subset_Ico (within j hj).1 (within j hj).2) (by simp)
  rw [measureReal_biUnion_finset step.apart (fun _ _ => measurableSet_Ico) (by simp), volume_real_Ico_of_le le] at this
  exact (Finset.sum_le_sum fun j _ => by simp).trans this

theorem _root_.FontaineMazurTheory.Fibres.HasSize.exists_isStep (size : HasSize b M z) (hb : 0 < b) (hM : 2 ≤ M) :
    ∃ (s : Finset ℝ) (r : ℝ → ℝ), (s.card : ℝ) ≤ 4 * M ∧ IsStep b z s id r (fun v => z (v + r v / 2 - log b)) ∧
      ∀ v ∈ s, r v ≤ 1 / 2 ∧ log b - log M ≤ v ∧ v + r v ≤ log b := by
  obtain ⟨J, card, same⟩ := size.jumps
  have pos : 0 < log M := log_pos (by linarith)
  obtain ⟨s, few, range, jumps, grid⟩ : ∃ s : Finset ℝ, (s.card : ℝ) ≤ 4 * M ∧ (∀ v ∈ s, log b - log M ≤ v ∧ v < log b) ∧
      (∀ t ∈ J, -log M ≤ t → t < 0 → log b + t ∈ s) ∧ ∀ k : ℕ, k < 2 * log M → log b - log M + k / 2 ∈ s := by
    refine ⟨(J.image (log b + ·) ∪ (Finset.range ⌈2 * log M⌉₊).image fun k : ℕ => log b - log M + k / 2).filter
      fun v => log b - log M ≤ v ∧ v < log b, ?_, fun v hv => (Finset.mem_filter.1 hv).2, fun t ht _ _ => ?_, fun k hk => ?_⟩
    · grw [Finset.card_filter_le, Finset.card_union_le, Finset.card_image_le, Finset.card_image_le]
      rw [Finset.card_range, Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * log M by linarith), log_le_sub_one_of_pos (show 0 < M by linarith)]
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht), by linarith, by linarith⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_ceil.2 hk))),
        by linarith [k.cast_nonneg (α := ℝ)], by linarith⟩
  have : ∀ v ∈ s, ∃ r > 0, (v + r = log b ∨ v + r ∈ s) ∧ v + r ≤ log b ∧ ∀ w ∈ s, v < w → v + r ≤ w := fun v hv => by
    have top : log b ∈ (insert (log b) s).filter (v < ·) := by simp [(range v hv).2]
    obtain ⟨n, hn, least⟩ := Finset.exists_min_image _ id ⟨_, top⟩
    rw [Finset.mem_filter, Finset.mem_insert] at hn
    refine ⟨n - v, sub_pos.2 hn.2, ?_⟩
    rw [add_sub_cancel]
    exact ⟨hn.1, least _ top, fun w hw lt => least w (by simp [hw, lt])⟩
  choose! r hr next top least using this
  refine ⟨s, r, few, ⟨hb, hr, fun v hv w hw ne => ?_, fun v hv x hx => ?_, fun x out => size.eq_zero x fun hx => ?_⟩,
    fun v hv => ⟨?_, (range v hv).1, top v hv⟩⟩
  · refine disjoint_left.2 fun x (h : v ≤ x ∧ x < v + r v) (h' : w ≤ x ∧ x < w + r w) => ?_
    rcases ne.lt_or_gt with lt | lt
    · linarith [least v hv w hw lt]
    · linarith [least w hw v hv lt]
  · have key (x x') (h : v < log b + x) (le : x ≤ x') (h' : log b + x' < v + r v) : z x = z x' := same x x' le fun t ht ⟨_, _⟩ => by
      linarith [least v hv _ (jumps t ht (by linarith [range v hv]) (by linarith [top v hv])) (by linarith)]
    rcases le_total x (v + r v / 2 - log b) with le | le
    · exact key _ _ hx.1 le (by linarith [hr v hv])
    · exact (key _ _ (by linarith [hr v hv]) le hx.2).symm
  · obtain ⟨v, hv, greatest⟩ := (s.filter (· ≤ log b + x)).exists_max_image id
      ⟨_, Finset.mem_filter.2 ⟨grid 0 (by simpa using pos), by push_cast; linarith [hx.1]⟩⟩
    rw [Finset.mem_filter] at hv
    refine out v hv.1 ⟨hv.2, not_lt.1 fun (lt : v + r v < _) => ?_⟩
    rcases next v hv.1 with eq | mem
    · linarith [hx.2]
    · have : v + r v ≤ v := greatest _ (Finset.mem_filter.2 ⟨mem, lt.le⟩)
      linarith [hr v hv.1]
  · obtain ⟨k, gt, le⟩ : ∃ k : ℕ, 2 * (v - (log b - log M)) < k ∧ k ≤ 2 * (v - (log b - log M)) + 1 :=
      ⟨⌊2 * (v - (log b - log M))⌋₊ + 1, Nat.lt_succ_floor _, by
        push_cast; gcongr; exact Nat.floor_le (by linarith [range v hv])⟩
    rcases lt_or_ge (k : ℝ) (2 * log M) with lt | ge
    · linarith [least v hv _ (grid k lt) (by linarith)]
    · linarith [top v hv]

end FontaineMazurTheory.DeRham

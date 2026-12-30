import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Interval
import Mathlib.MeasureTheory.Measure.Real

noncomputable section

namespace SteinbergForms.Deform.Tube

open Filter Topology MeasureTheory Set
open Fintype (card)
open scoped Pointwise

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {t t' : ℝ}

open Classical in
def low (w : ι → ℝ) (t : ℝ) : Finset (ι →₀ ℕ) := {a ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun i => ⌊t / w i⌋₊) | a.weight w < t}

theorem weight_eq (w : ι → ℝ) (a : ι →₀ ℕ) : a.weight w = ∑ i, a i * w i := by simp [Finsupp.weight_apply, Finsupp.sum_fintype]

def simplex (w : ι → ℝ) (t : ℝ) : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i * w i < t}

def vol (w : ι → ℝ) : ℝ := volume.real (simplex w 1)

theorem vol_nonneg (w : ι → ℝ) : 0 ≤ vol w := measureReal_nonneg

theorem volume_simplex (p : 0 < t) : volume.real (simplex w t) = vol w * t ^ card ι := by
  have : simplex w t = t • simplex w 1 := by
    ext x; simp [mem_smul_set_iff_inv_smul_mem₀ p.ne', simplex, p, mul_assoc, ← Finset.mul_sum, inv_mul_lt_iff₀]
  simp [this, vol, measureReal_def, Measure.addHaar_smul_of_nonneg _ p.le, p.le, mul_comm]

variable (hw : ∀ i, 0 < w i)

include hw

theorem weight_nonneg (a : ι →₀ ℕ) : 0 ≤ a.weight w := weight_eq w a ▸ Finset.sum_nonneg fun i _ => mul_nonneg (by simp) (hw i).le

theorem simplex_subset : simplex w t ⊆ Icc 0 (t / w ·) := fun x h => ⟨h.1, fun i => (le_div_iff₀ (hw i)).2 <|
  (Finset.single_le_sum (fun i _ => mul_nonneg (h.1 i) (hw i).le) (Finset.mem_univ i)).trans h.2.le⟩

theorem mem_low {a : ι →₀ ℕ} : a ∈ low w t ↔ a.weight w < t := by
  simp only [low, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  exact fun h i => Nat.le_floor ((simplex_subset hw (a := fun i => a i) ⟨by simp, weight_eq w a ▸ h⟩).2 i)

theorem low_mono (l : t ≤ t') : low w t ⊆ low w t' := fun _ h => (mem_low hw).2 (((mem_low hw).1 h).trans_le l)

theorem card_low_pos (p : 0 < t) : 0 < (low w t).card := Finset.card_pos.2 ⟨0, by simpa [mem_low hw]⟩

theorem volume_simplex_ne : volume (simplex w t) ≠ ⊤ := measure_ne_top_of_subset (simplex_subset hw) isCompact_Icc.measure_ne_top

theorem vol_le : vol w ≤ ∏ i, (w i)⁻¹ := (measureReal_mono (simplex_subset hw) isCompact_Icc.measure_ne_top).trans <| by
  rw [measureReal_def, Real.volume_Icc_pi_toReal (a := 0) fun i => (one_div_pos.2 (hw i)).le]; simp

theorem card_low_mem (t : ℝ) : ((low w t).card : ℝ) ∈ Icc (volume.real (simplex w t)) (volume.real (simplex w (t + ∑ i, w i))) := by
  let c (a : ι →₀ ℕ) : Set (ι → ℝ) := univ.pi fun i => Ico (a i) (a i + 1)
  have v (a) : volume (c a) = 1 := by simp [c, Real.volume_pi_Ico]
  have e : volume.real (⋃ a ∈ low w t, c a) = (low w t).card := by
    rw [measureReal_biUnion_finset _ (fun a _ => .univ_pi fun _ => measurableSet_Ico) (by simp [c] at v; simp [v])]
    · simp only [c] at v; simp [measureReal_def, v]
    exact fun a _ b _ n => disjoint_left.2 fun x p q => n <| Finsupp.ext fun i =>
      (Nat.floor_eq_on_Ico _ _ (p i trivial)).symm.trans (Nat.floor_eq_on_Ico _ _ (q i trivial))
  have s : ⋃ a ∈ low w t, c a ⊆ simplex w (t + ∑ i, w i) := iUnion₂_subset fun a m x p =>
    ⟨fun i => le_trans (by simp) (p i trivial).1, (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p i trivial).2.le (hw i).le).trans_lt <| by
      simpa [add_mul, Finset.sum_add_distrib, weight_eq, mem_low hw] using m⟩
  refine e ▸ ⟨measureReal_mono (fun x h => ?_) (measure_ne_top_of_subset s (volume_simplex_ne hw)), measureReal_mono s (volume_simplex_ne hw)⟩
  refine mem_iUnion₂.2 ⟨Finsupp.equivFunOnFinite.symm (⌊x ·⌋₊), ?_, fun i _ => ⟨Nat.floor_le (h.1 i), Nat.lt_floor_add_one _⟩⟩
  rw [mem_low hw, weight_eq]
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.floor_le (h.1 i)) (hw i).le).trans_lt h.2

theorem card_low_le (p : 0 < t) : (low w t).card ≤ vol w * (t + ∑ i, w i) ^ card ι :=
  volume_simplex (w := w) (add_pos_of_pos_of_nonneg p (Finset.sum_nonneg fun i _ => (hw i).le)) ▸ (card_low_mem hw t).2

theorem vol_pos : 0 < vol w := (vol_nonneg w).lt_of_ne' fun e => by
  have := card_low_le hw one_pos
  simp only [e, zero_mul, Nat.cast_nonpos, Finset.card_eq_zero] at this
  simpa [this] using mem_low hw (a := 0) (t := 1)

theorem tendsto_card_low : Tendsto (fun t => (low w t).card / t ^ card ι) atTop (𝓝 (vol w)) := by
  have := ((((tendsto_const_nhds (x := ∑ i, w i)).div_atTop tendsto_id).const_add 1).pow (card ι)).const_mul (vol w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using this) ?_ ?_ <;> filter_upwards [eventually_gt_atTop 0] with t p
  · rw [le_div_iff₀ (by positivity), ← volume_simplex p]; exact (card_low_mem hw t).1
  · grw [card_low_le hw p, one_add_div p.ne', div_pow, mul_div_assoc]

theorem tendsto_card_low' {I : Type*} {l : Filter I} {N t : I → ℝ} {ν : ℝ} (n : Tendsto N l atTop) (h : Tendsto (fun i => t i / N i) l (𝓝 ν)) (p : 0 < ν) :
    Tendsto (fun i => (low w (t i)).card / N i ^ card ι) l (𝓝 (vol w * ν ^ card ι)) := by
  have a := n.num p h
  refine (((tendsto_card_low hw).comp a).mul (h.pow _)).congr' ?_
  filter_upwards [a.eventually_gt_atTop 0] with i p
  simp [div_pow, div_mul_div_cancel₀ (pow_pos p _).ne']

theorem tendsto_card_low_div {a : ℝ} (p : 0 < a) (c : ℝ) : Tendsto (fun t => ((low w (a * t + c)).card / (low w t).card : ℝ)) atTop (𝓝 (a ^ card ι)) := by
  have h : Tendsto (fun t => (a * t + c) / t) atTop (𝓝 (a + 0)) := (((tendsto_const_nhds (x := c)).div_atTop tendsto_id).const_add a).congr' <|
    (eventually_gt_atTop 0).mono fun t p => by dsimp; field_simp
  have := (tendsto_card_low' hw tendsto_id h (by simpa)).div (tendsto_card_low hw) (vol_pos hw).ne'
  rw [mul_div_cancel_left₀ _ (vol_pos hw).ne', add_zero] at this
  exact this.congr' ((eventually_gt_atTop 0).mono fun t p => div_div_div_cancel_right₀ (pow_pos p _).ne' ..)

end SteinbergForms.Deform.Tube

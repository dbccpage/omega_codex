import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Data.Finsupp.Interval

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Filter Topology MeasureTheory Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] {d d' : ι → ℝ}

def under (d : ι → ℝ) : Set (ι → ℝ) := Set.Ici 0 ∩ {x | ∑ i, x i / d i < 1}

variable (ι) in
def simplex : ℝ := volume.real (under (1 : ι → ℝ))

theorem under_subset (p : ∀ i, 0 < d i) : under d ⊆ .Icc 0 d := fun x h => ⟨h.1, fun i =>
  (div_le_one (p i)).1 ((single_le_sum (f := fun i => x i / d i) (fun i _ => div_nonneg (h.1 i) (p i).le) (mem_univ i)).trans h.2.le)⟩

theorem simplex_pos : 0 < simplex ι := by
  refine ENNReal.toReal_pos (mt (measure_mono_null (s := .Icc 0 fun _ => (Fintype.card ι + 1 : ℝ)⁻¹) fun x h => ⟨h.1, ?_⟩) ?_)
    ((Metric.isBounded_Icc ..).subset (under_subset fun _ => one_pos)).measure_lt_top.ne
  · simp only [Set.mem_ofPred, Pi.one_apply, div_one]
    exact (sum_le_sum fun i _ => h.2 i).trans_lt (by simp [mul_inv_lt_iff₀ (Nat.cast_add_one_pos (α := ℝ) _)])
  · simp [Real.volume_Icc_pi, (Nat.cast_add_one_pos _).not_ge]

open Classical in
def exponents (d : ι → ℝ) (N : ℕ) : Finset (ι →₀ ℕ) := {J ∈ Iic (Finsupp.equivFunOnFinite.symm fun i => ⌊N * d i⌋₊) | ∑ i, J i / d i < N}

theorem mem_exponents (p : ∀ i, 0 < d i) {N J} : J ∈ exponents d N ↔ ∑ i, J i / d i < N := by
  simp only [exponents, mem_filter, mem_Iic, and_iff_right_iff_imp]
  exact fun h i => Nat.le_floor ((div_le_iff₀ (p i)).1 ((single_le_sum (f := fun i => J i / d i) (fun i _ => div_nonneg (by simp) (p i).le) (mem_univ i)).trans h.le))

theorem exponents_mono (p : ∀ i, d' i ∈ Set.Ioc 0 (d i)) (N) : exponents d' N ⊆ exponents d N := fun J h =>
  (mem_exponents fun i => (p i).1.trans_le (p i).2).2 <| lt_of_le_of_lt (by gcongr with i; exacts [(p i).1, (p i).2]) ((mem_exponents fun i => (p i).1).1 h)

theorem lower_exponents (p : ∀ i, 0 < d i) (N) : IsLowerSet (exponents d N : Set (ι →₀ ℕ)) := fun I J l h =>
  (mem_exponents p).2 <| lt_of_le_of_lt (by gcongr with i; exacts [(p i).le, l i]) ((mem_exponents p).1 h)

theorem tendsto_exponents (p : ∀ i, 0 < d i) : Tendsto (fun N : ℕ => (#(exponents d N) / N ^ Fintype.card ι : ℝ)) atTop (𝓝 (simplex ι * ∏ i, d i)) := by
  classical
  have c : Convex ℝ (under d) := (convex_Ici _).inter (convex_halfSpace_lt ⟨by simp [add_div, sum_add_distrib], by simp [mul_sum, mul_div_assoc]⟩ _)
  have e : volume.real (under d) = simplex ι * ∏ i, d i := by
    rw [measureReal_def, show under d = Matrix.toLin' (.diagonal d⁻¹) ⁻¹' under 1 by ext; simp [under, Pi.le_def, Matrix.mulVec_diagonal, p, div_eq_inv_mul],
      Measure.addHaar_preimage_linearMap _ (by simp [prod_eq_zero_iff, (p _).ne'])]
    simp [simplex, measureReal_def, mul_comm, prod_nonneg fun i _ => (p i).le]
  refine e ▸ (tendsto_card_div_pow_atTop_volume _ ((Metric.isBounded_Icc ..).subset (under_subset p))
    (measurableSet_Ici.inter (measurableSet_lt (by fun_prop) measurable_const)) (c.addHaar_frontier _)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N o
  have := NeZero.of_pos o
  replace o : (0 : ℝ) < N := mod_cast o
  have k (J : ι →₀ ℕ) : (fun i => (J i / N : ℝ)) ∈ under d ↔ J ∈ exponents d N := by
    simp [under, mem_exponents p, Pi.le_def, div_nonneg, div_right_comm _ (N : ℝ), ← sum_div, div_lt_one o]
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (f := fun (J : ι →₀ ℕ) i => (J i / N : ℝ)) _
    fun I J h => by ext i; simpa [o.ne'] using congrFun h i]
  congr 3; ext x; rw [Set.mem_inter_iff, ← Submodule.coe_pointwise_smul, SetLike.mem_coe, BoxIntegral.unitPartition.mem_smul_span_iff]
  refine ⟨fun ⟨a, b⟩ => ?_, by rintro ⟨J, h, rfl⟩; exact ⟨(k J).2 h, fun i => ⟨J i, by simp [field]⟩⟩⟩
  choose J b using b
  have : (fun i => ((J i).toNat / N : ℝ)) = x := funext fun i => by
    replace b : (J i : ℝ) = _ := b i
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (mod_cast (mul_nonneg o.le (a.1 i)).trans b.ge), b, mul_div_cancel_left₀ _ o.ne']
  exact ⟨Finsupp.equivFunOnFinite.symm fun i => (J i).toNat, (k _).1 (this ▸ a :), this⟩

end SteinbergForms.Leaf.Grids

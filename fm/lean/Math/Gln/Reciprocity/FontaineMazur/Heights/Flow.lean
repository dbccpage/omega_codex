import Gln.Reciprocity.FontaineMazur.Heights.Excess
import Gln.Reciprocity.FontaineMazur.Heights.ManyDigitsHeight
import Gln.Reciprocity.FontaineMazur.Heights.FlowMultiples

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

inductive IsNullSum (lo hi : ℝ) : (ℝ → ℝ) → Prop
  | zero : IsNullSum lo hi 0
  | add {ν : ℝ → ℝ} {r σ : ℝ} : IsNullSum lo hi ν → r ∈ Set.Icc lo hi → 0 ≤ σ →
    IsNullSum lo hi (ν + fun μ => σ * nullUnit r μ)

namespace IsNullSum

variable {I : 𝓞 F} {f ν : ℝ → ℝ} {lo hi C q : ℝ} (hν : IsNullSum lo hi ν) (low : 0 < lo)
include hν low

theorem isDivisor : ∃ C, IsDivisor C ν := by
  induction hν with
  | zero => exact ⟨0, .zero le_rfl⟩
  | add _ hr hσ ih => exact ⟨_, ih.choose_spec.add (exists_isDivisor_nullUnit (low.trans_le hr.1) hσ).choose_spec⟩

theorem eq_zero {μ : ℝ} (lt : 2 * hi < μ) : ν μ = 0 := by
  induction hν with
  | zero => rfl
  | add _ hr _ ih => simp [ih, nullUnit_eq_zero (μ := μ) (low.trans_le hr.1) (by linarith [hr.2])]

theorem excessLE_add (sq : (I : F) ^ 2 = -1) (hf : IsDivisor C f) (h : ExcessLE X f q) : ExcessLE X (f + ν) q := by
  induction hν with
  | zero => rwa [add_zero]
  | add hν hr hσ ih =>
    rw [← add_assoc]
    exact ih.add_nullUnit sq (hf.add (hν.isDivisor low).choose_spec) (low.trans_le hr.1) hσ

theorem excessLE_remainder (sq : (I : F) ^ 2 = -1) (hf : IsDivisor C f) (le : ∀ μ, f μ ≤ C) (hC : 1 ≤ C)
    (inv : C⁻¹ ≤ lo) (top : 2 * hi ≤ C) (h : ExcessLE X f q) :
    ExcessLE X (remainder f ν) (q + 2 * C ^ 3 * (deg ν - deg f + deg (remainder f ν))) := by
  induction hν with
  | zero => unfold remainder; simpa [hf.nonneg, deg] using h
  | @add ν r σ hν hr hσ ih =>
    obtain ⟨_, d⟩ := hν.isDivisor low
    obtain ⟨_, d'⟩ := exists_isDivisor_nullUnit (low.trans_le hr.1) hσ
    rw [show remainder f (ν + fun μ => σ * nullUnit r μ) = remainder (remainder f ν) (σ * nullUnit r ·) from
      funext fun μ => by have := d'.nonneg μ; simp only [remainder, Pi.add_apply]; grind,
      Pi.add_def, d.tame.deg_add d'.tame]
    exact (ih.sub_nullUnit sq (hf.remainder d) (fun μ => max_le (by linarith [le μ, d.nonneg μ]) (by positivity)) hC
      ⟨inv.trans hr.1, by linarith [hr.2]⟩ hσ).mono (by linarith)

end IsNullSum

theorem IsNull.exists_isNullSum {ν : ℝ → ℝ} (h : IsNull ν) : ∃ lo > 0, ∃ hi C, IsDivisor C ν ∧
    ∀ ε > 0, ∃ ν', IsNullSum lo hi ν' ∧ IsDivisor C ν' ∧ deg (fun μ => |ν μ - ν' μ|) ≤ ε := by
  obtain ⟨_, d⟩ := h.isDivisor
  obtain ⟨σ, lo, hi₀, low, cont, nonneg, support, value⟩ := h
  obtain ⟨hi, le, le₀⟩ := exists_ge_ge lo hi₀
  replace value (μ) : ν μ = ∫ r in lo..hi, σ r * gap r μ := by
    rw [value, intervalIntegral.integral_of_le le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun r => not_imp_comm.1 fun ne => Set.Icc_subset_Icc_right le₀ (support r (left_ne_zero_of_mul ne))
  obtain ⟨C, ⟨d, -⟩, hC, top, mass⟩ := (d.eventually.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (2 * hi)).and (eventually_ge_atTop (∫ r in lo..hi, σ r))))).exists
  refine ⟨lo, low, hi, C, d, fun ε pos => ?_⟩
  obtain ⟨δ, hδ, small⟩ := Tame.exists_deg_le hC 1 (ε := ε / C) (by positivity)
  obtain ⟨η, hη, uniform⟩ := Metric.uniformContinuousOn_iff_le.1
    (((isCompact_Icc (a := lo) (b := hi)).prod (isCompact_Icc (a := 0) (b := C))).uniformContinuousOn_of_continuous
      continuous_gap.continuousOn) δ hδ
  have key (n : ℕ) : ∀ x ∈ Set.Icc lo hi, x ≤ lo + n * η → ∃ ν', IsNullSum lo hi ν' ∧ ∀ μ > 0,
      ν' μ ≤ (∫ r in lo..x, σ r) * μ ∧
      (μ ≤ C → |(∫ r in lo..x, σ r * gap r μ) - ν' μ| ≤ (∫ r in lo..x, σ r) * δ) := by
    induction n with
    | zero => exact fun x hx l => ⟨0, .zero, by simp [hx.1.antisymm (by simpa using l)]⟩
    | succ n ih =>
      intro x hx l
      obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, lo ≤ y ∧ x - η ≤ y ∧ y ≤ x ∧ y ≤ lo + n * η :=
        ⟨max lo (x - η), le_max_left .., le_max_right .., max_le hx.1 (by linarith),
          max_le (le_add_of_nonneg_right (by positivity)) (by push_cast at l; linarith)⟩
      obtain ⟨ν', sum, h⟩ := ih y ⟨y1, y3.trans hx.2⟩ y4
      have xpos := low.trans_le hx.1
      have s0 : 0 ≤ ∫ r in y..x, σ r := intervalIntegral.integral_nonneg_of_forall y3 nonneg
      refine ⟨_, sum.add (σ := 12 * x * ∫ r in y..x, σ r) hx (by positivity), fun μ hμ => ?_⟩
      have cont' : Continuous fun r => σ r * gap r μ := cont.mul (continuous_gap.comp (.prodMk_left μ))
      rw [Pi.add_apply, show (12 * x * ∫ r in y..x, σ r) * nullUnit x μ = (∫ r in y..x, σ r) * gap x μ by
          rw [nullUnit]; field_simp,
        ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable lo y) (cont.intervalIntegrable y x),
        ← intervalIntegral.integral_add_adjacent_intervals (cont'.intervalIntegrable lo y) (cont'.intervalIntegrable y x),
        add_mul, add_mul, add_sub_add_comm]
      refine ⟨add_le_add (h μ hμ).1 (mul_le_mul_of_nonneg_left (gap_le_of_nonneg x hμ.le) s0),
        fun l => (abs_add_le ..).trans (add_le_add ((h μ hμ).2 l) ?_)⟩
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub (cont'.intervalIntegrable ..) ((cont.intervalIntegrable ..).mul_const _)]
      refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) y3 (.of_forall fun r hr => ?_)
        ((cont.intervalIntegrable ..).mul_const _)
      rw [← mul_sub, _root_.norm_mul, Real.norm_of_nonneg (nonneg r)]
      refine mul_le_mul_of_nonneg_left (uniform (r, μ) ⟨⟨y1.trans hr.1.le, hr.2.trans hx.2⟩, hμ.le, l⟩ (x, μ)
        ⟨hx, hμ.le, l⟩ ?_) (nonneg r)
      rw [dist_prod_same_right, Real.dist_eq, abs_le]
      constructor <;> linarith [hr.1, hr.2]
  obtain ⟨n, hn⟩ := exists_nat_ge ((hi - lo) / η)
  obtain ⟨ν', sum, h⟩ := key n hi ⟨le, le_rfl⟩ (by rw [div_le_iff₀ hη] at hn; linarith)
  obtain ⟨_, d₀⟩ := sum.isDivisor low
  have d' : IsDivisor C ν' := ⟨d₀.1, d₀.2, fun μ hμ => (h μ hμ).1.trans (by gcongr),
    fun μ ne => ⟨(d₀.4 μ ne).1, (not_lt.1 (mt (sum.eq_zero low) ne)).trans top⟩⟩
  have high (μ) (lt : μ > C) : |ν μ - ν' μ| ≤ 0 := by simp [d.eq_zero_above μ lt, d'.eq_zero_above μ lt]
  refine ⟨ν', sum, d', (small C (by positivity) _ (d.tame.sub d'.tame).abs (fun μ hμ => ?_) (fun μ lt => ?_)
    high).trans_eq (by field_simp)⟩
  · rw [mul_one]; exact abs_sub_le_of_nonneg_of_le (d.nonneg μ) (d.le μ hμ) (d'.nonneg μ) (d'.le μ hμ)
  rcases le_or_gt μ C with l | l
  · rw [value]; exact ((h μ (hδ.trans lt)).2 l).trans (by gcongr)
  · exact (high μ l).trans (by positivity)

theorem excessLE_add_null {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) {a ν : ℝ → ℝ} {C q : ℝ} (ha : IsDivisor C a)
    (hν : IsNull ν) : ExcessLE X (a + ν) q ↔ ExcessLE X a q := by
  obtain ⟨lo, low, hi, _, d, approx⟩ := hν.exists_isNullSum
  refine ⟨fun h => ?_, fun h => excessLE_of_near (ha.add d) fun ε pos => ?_⟩
  · obtain ⟨D, ⟨hf, le⟩, ⟨ha, -⟩, ⟨hD, inv, -⟩, top⟩ := ((ha.add d).eventually.and (ha.eventually.and
      ((eventually_mem_range low).and (eventually_ge_atTop (2 * hi))))).exists
    refine excessLE_of_near ha fun ε pos => ?_
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (1 + 4 * D ^ 3)
    obtain ⟨ν', sum, d', close⟩ := approx η hη
    have hb := hf.remainder d'
    have near := ((ha.tame.sub hb.tame).abs.deg_mono (d.tame.sub d'.tame).abs fun μ _ => by
      have := ha.nonneg μ; simp only [remainder, Pi.add_apply]; grind).trans close
    refine ⟨_, hb, by linear_combination near + small.le + 4 * D ^ 3 * hη.le,
      (sum.excessLE_remainder low sq hf le hD inv top h).mono ?_⟩
    have total : deg (a + ν) = deg a + deg ν := ha.tame.deg_add d.tame
    linear_combination small.le + hη.le + 2 * D ^ 3 * ((abs_sub_le_iff.1 ((ha.tame.deg_sub_le hb.tame).trans near)).2 +
      (abs_sub_le_iff.1 ((d.tame.deg_sub_le d'.tame).trans close)).2 - total)
  · obtain ⟨ν', sum, d', close⟩ := approx ε pos
    exact ⟨_, ha.add d', by simpa using close, (sum.excessLE_add low sq ha h).mono (by linarith)⟩

end FontaineMazurTheory.Heights

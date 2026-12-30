import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.SectionsAndValues

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {m m' a a' : ℝ} {k : ℕ}

namespace Grid.Good
variable {g : Grid c} (h : g.Good)

private theorem coef_nonneg {t : ℝ} (l : k ∈ range ⌈t⌉₊) : 0 ≤ min (t - k) 1 := le_min (sub_nonneg.2 (Nat.lt_ceil.1 (mem_range.1 l)).le) zero_le_one

include h

theorem smooth_odd (m : ℝ) : Smooth (g.odd m) :=
  sum_induction _ Smooth (fun _ _ => .add) .zero fun _ l => (h.smooth_point _).smul (coef_nonneg l)

theorem mass_odd (m : ℝ) : mass (g.odd m) = max m 0 := by
  have e : mass (g.odd m) = (∑ k ∈ range ⌈m / g.ε⌉₊, (min (m / g.ε) (k + 1 : ℕ) - min (m / g.ε) k)) * g.ε := by
    simp only [mass, odd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [MeasureTheory.integral_finsetSum _ fun k _ => (h.smooth_point _).profile.integrable.const_mul _, sum_mul]
    refine sum_congr rfl fun k l => ?_
    rw [MeasureTheory.integral_const_mul, min_eq_right (Nat.lt_ceil.1 (mem_range.1 l)).le, ← min_sub_sub_right, ← mass, mass_point]; simp
  rw [e, sum_range_sub fun k : ℕ => min (m / g.ε) k, min_eq_left (Nat.le_ceil _), sub_mul, min_mul_of_nonneg _ _ h.pos.le, div_mul_cancel₀ _ h.pos.ne']
  grind

theorem odd_mono (l : m ≤ m') : g.odd m ≤ g.odd m' := by
  have d := div_le_div_of_nonneg_right l h.pos.le
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.ceil_mono d)) fun k l _ =>
    smul_nonneg (coef_nonneg l) (h.smooth_point _).profile.nonneg)
  exact fun z => mul_le_mul_of_nonneg_right (by gcongr) ((h.smooth_point _).profile.nonneg z)

theorem point_le_odd (l : (k + 1) * g.ε ≤ m) : g.point (2 * k + 1) ≤ g.odd m := by
  have d := (le_div_iff₀ h.pos).2 l
  refine le_trans ?_ (single_le_sum (a := k) (fun k l => smul_nonneg (coef_nonneg l) (h.smooth_point (2 * k + 1)).profile.nonneg)
    (mem_range.2 (Nat.lt_ceil.2 (by linarith))))
  rw [min_eq_right (by linarith), one_smul]

end Grid.Good

namespace Flat.Spot
variable {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] (σ : Spot c U)

theorem value_anti {φ ψ : Z → ℝ} (p : Profile φ) (q : Profile ψ) (l : φ ≤ ψ) : σ.F.value σ.grid.y ψ ≤ σ.F.value σ.grid.y φ := by
  rw [← inf_eq_right, ← σ.F.value_sup σ.good.general.fine p q, sup_eq_right.2 l]

theorem van_mono : Monotone σ.van := fun _ _ l =>
  σ.value_anti (σ.good.smooth_odd _).profile (σ.good.smooth_odd _).profile (σ.good.odd_mono (by unfold width; linarith))

theorem van_le_J (l : (k + 1) * σ.grid.ε ≤ σ.w - σ.width a) : σ.van a ≤ σ.grid.J (2 * k + 1) σ.F :=
  σ.value_anti (σ.good.smooth_point _).profile (σ.good.smooth_odd _).profile (σ.good.point_le_odd l)

theorem ideal_van (l : σ.width a ≤ σ.w) : σ.F.Ideal (σ.van a) (σ.w - σ.width a) := by
  simpa only [σ.good.mass_odd, max_eq_left (sub_nonneg.2 l), van] using σ.F.ideal_value σ.good.general.fine (σ.good.smooth_odd (σ.w - σ.width a)).profile

end Flat.Spot
end GaussianFoundations.Points.Construction

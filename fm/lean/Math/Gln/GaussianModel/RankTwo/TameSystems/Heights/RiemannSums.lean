import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Maass.Varieties.TwoHeights
open Filter Topology Finset MeasureTheory

variable {f φ : ℝ → ℝ} {a b q η : ℝ}

theorem integrable (h : AntitoneOn f (.Ici 0)) (p : 0 ≤ a) (r : 0 ≤ b) : IntervalIntegrable f MeasureTheory.volume a b :=
  (h.mono fun _ x => (le_inf p r).trans x.1).intervalIntegrable

theorem riemann (h : AntitoneOn f (.Ici 0)) (e : 0 ≤ η) (m : ℕ) :
    (∫ u in (0)..m * η, f u) - η * ∑ j ∈ range m, f ((j + 1) * η) ∈ Set.Icc 0 (η * (f 0 - f (m * η))) := by
  induction m with
  | zero => simp
  | succ m i =>
    have p : 0 ≤ m * η := by positivity
    have l : m * η ≤ (m + 1) * η := by linarith
    have k := integrable h p (p.trans l)
    have lo := intervalIntegral.integral_mono_on l intervalIntegrable_const k fun u x => h (p.trans x.1) (p.trans l) x.2
    have hi := intervalIntegral.integral_mono_on l k intervalIntegrable_const fun u x => h p (p.trans x.1) x.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at lo hi
    rw [sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (integrable h le_rfl p) k]
    constructor <;> linarith [i.1, i.2]

theorem sum_le_of_squares (h : AntitoneOn f (.Ici 0)) (s : SquaresLe f q) (e : 0 ≤ η) (m : ℕ) : 2 * η * ∑ j ∈ range m, f ((j + 1) * η) ≤ q := by
  linarith [(riemann h e m).1, s (m * η) (by positivity)]

theorem squares_of_sums (φ : ℝ → ℝ) (h : AntitoneOn f (.Ici 0)) (s : ∀ η > 0, ∀ m, 2 * η * ∑ j ∈ range m, f ((j + 1) * η) ≤ φ η)
    (z : φ 0 = q := by simp) (k : Continuous φ := by fun_prop) : SquaresLe f q := fun R r => by
  have t : Tendsto (fun η => φ η + 2 * η * (f 0 - f R)) (𝓝 0) (𝓝 q) := Continuous.tendsto' (by fun_prop) _ _ (by simpa)
  obtain rfl | r := r.eq_or_lt
  · exact ge_of_tendsto (x := 𝓝[>] 0) (t.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun η e => by simpa using s η e 0)
  refine ge_of_tendsto (t.comp (tendsto_const_div_atTop_nhds_zero_nat R)) ((eventually_gt_atTop 0).mono fun m p => ?_)
  have := (riemann h (η := R / m) (by positivity) m).2
  rw [mul_div_cancel₀ _ (by positivity)] at this
  simp only [Function.comp]
  linarith [s (R / m) (by positivity) m]

end Maass.Varieties.TwoHeights

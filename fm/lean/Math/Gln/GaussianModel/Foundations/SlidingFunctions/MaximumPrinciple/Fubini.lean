import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Means
import Gln.GaussianModel.Foundations.Motives.Ramps.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Max
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Motives.Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ξ P a ε : ℝ} {f : Z × PrimePlace L → ℝ}

variable (D Z) in
abbrev both (ξ P : ℝ) : Measure (Z × PrimePlace L) := (volume.restrict (unitBand Z ξ)).prod (window D 1 P)

theorem meanLE_of (b : BddReal f) (h : ∫ z in unitBand Z ξ, ∫ ω, f (z, ω) ∂window D 1 P ≤ a) : MeanLE (both D Z ξ P) a f :=
  (MeanLE.of b.integrable).le ((integral_prod _ b.integrable).trans_le h)

theorem markov_half {f : PrimePlace L → ℝ} (b : BddReal f) (n : ∀ ω, 0 ≤ f ω) (p : 0 < a) (h : ∫ ω, f ω ∂window D 1 P ≤ a / 2) : window D 1 P {ω | a < f ω} ≤ 2⁻¹ := by
  refine (measure_mono fun ω (l : a < f ω) => l.le).trans (?_ : window D 1 P {ω | a ≤ f ω} ≤ _)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]; gcongr
  nlinarith [mul_meas_ge_le_integral_of_nonneg (μ := window D 1 P) (.of_forall n) b.integrable a]

theorem markov (h : MeanLE (both D Z ξ P) (a * ε / 2) f) (n : ∀ y, 0 ≤ f y) (p : 0 < a) :
    volume {z ∈ unitBand Z ξ | ¬window D 1 P {ω | a < f (z, ω)} ≤ 2⁻¹} ≤ .ofReal ε := by
  obtain ⟨η, i, le, ge⟩ := h
  have : both D Z ξ P {y | a < f y} ≤ .ofReal (2⁻¹ * ε) := by
    refine (measure_mono_ae (t := {y | a ≤ η y}) (ge.mono fun y l (k : a < f y) => k.le.trans l)).trans ?_
    rw [← ofReal_measureReal]; gcongr
    nlinarith [mul_meas_ge_le_integral_of_nonneg (ge.mono fun y => (n y).trans) i a]
  have m := measurableSet_toMeasurable (both D Z ξ P) {y | a < f y}
  rw [← measure_toMeasurable, Measure.prod_apply m, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at this
  have := (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left m) 2⁻¹).trans this
  rw [ENNReal.mul_le_mul_iff_right (by simp) (by simp), Measure.restrict_apply' (band_measurableSet _ _)] at this
  refine le_trans (measure_mono fun z k => ?_) this
  exact ⟨(not_le.1 k.2).le.trans (measure_mono fun ω l => subset_toMeasurable _ {y | a < f y} l), k.1⟩

theorem integral_band_mul_le_sum {f : Z → ℝ} (b : BddReal f) (n : ∀ z, 0 ≤ f z) {u : Z} {i : ℕ} (m : ξ + Z.pos u ∈ Icc a (a + i)) :
    ∫ z in unitBand Z ξ, f (z * u) ≤ ∑ l ∈ .range (i + 1), ∫ z in unitBand Z (a + l), f z := by
  have int (ξ) : Integrable ((unitBand Z ξ).indicator f) := (integrable_indicator_iff (band_measurableSet _ _)).2 b.integrable
  simp only [← integral_indicator (band_measurableSet _ _)]
  rw [← integral_finsetSum _ fun _ _ => int _, ← integral_mul_right_eq_self (fun z => ∑ l ∈ .range (i + 1), (unitBand Z (a + l)).indicator f z) u]
  have pos (ξ z) : 0 ≤ (unitBand Z ξ).indicator f z := indicator_nonneg (fun _ _ => n _) _
  refine integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => n _)) (integrable_finsetSum _ fun _ _ => (int _).comp_mul_right u)
    (.of_forall fun z => indicator_apply_le' (fun ⟨k, k'⟩ => ?_) fun _ => Finset.sum_nonneg fun _ _ => pos _ _)
  have p : 0 ≤ Z.pos (z * u) - a := by linarith [Z.pos_mul z u, m.1]
  refine le_trans (indicator_of_mem ?_ f).ge (Finset.single_le_sum (fun _ _ => pos _ _) (a := ⌊Z.pos (z * u) - a⌋₊) ?_)
  · exact ⟨by linarith [Nat.floor_le p], by linarith [Nat.lt_floor_add_one (Z.pos (z * u) - a)]⟩
  · rw [Finset.mem_range, Nat.floor_lt p]; push_cast; linarith [Z.pos_mul z u, m.2]

theorem meanLE_translate (b : BddReal f) (n : ∀ y, 0 ≤ f y) (p : 0 ≤ P) {g : Z} (h : ∀ ξ' ≥ ξ + Z.pos g, ∫ z in unitBand Z ξ', ∫ ω, f (z, ω) ∂window D 1 P ≤ ε) (i : ℕ) :
    MeanLE (both D Z ξ P) ((i + 1) * ε) fun y => f (y.1 * g * T.θ y.2 ^ i, y.2) := by
  refine meanLE_of (by fun_prop) ?_
  have int (ξ) : Integrable (fun ω => ∫ z in unitBand Z ξ, f (z, ω)) (window D 1 P) := BddReal.integrable (by fun_prop)
  calc _ = ∫ ω, (∫ z in unitBand Z ξ, f (z * g * T.θ ω ^ i, ω)) ∂window D 1 P := integral_integral_swap (BddReal.integrable (by fun_prop))
    _ ≤ ∫ ω, (∑ l ∈ .range (i + 1), ∫ z in unitBand Z (ξ + Z.pos g + i * P + l), f (z, ω)) ∂window D 1 P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => n _) (integrable_finsetSum _ fun _ _ => int _)
        (Marks.ae_window fun q m => .of_forall fun v => ?_)
      simp only [mul_assoc]
      refine integral_band_mul_le_sum (f := fun z => f (z, q, v)) (by fun_prop) (fun _ => n _) ?_
      simp only [Z.pos_mul, Z.pos_pow, T.pos_θ]
      constructor <;> nlinarith [m.1, m.2, i.cast_nonneg (α := ℝ)]
    _ ≤ ∑ _ ∈ .range (i + 1), ε := by
      rw [integral_finsetSum _ fun _ _ => int _]
      exact Finset.sum_le_sum fun l _ => (integral_integral_swap (f := fun z ω => f (z, ω)) b.integrable).ge.trans (h _ (by rw [add_assoc]; simp; positivity))
    _ = _ := by simp

theorem meanLE_chain {Y : Z → L.SubspaceFlag} {h h₀ : ℝ} {g : Z} (b : BddFlags Y) (p : 0 ≤ P) (e : 0 ≤ ε) (pos : 0 < h) (le : h ≤ h₀ * exp P)
    (thin : ∀ ξ' ≥ ξ + Z.pos g, ∫ z in unitBand Z ξ', ∫ ω, rampDist ω.2 (D.thick h₀ (Z.pos z) ω) (Y z) (Y (z * T.θ ω)) ∂window D 1 P ≤ ε) (i : ℕ) :
    MeanLE (both D Z ξ P) ((i + 1) ^ 2 * ε) fun y =>
      rampDist y.2.2 (D.thick h (Z.pos (y.1 * g)) y.2) (Y (y.1 * g * T.θ y.2 ^ (i + 1))) (Y (y.1 * g * T.θ y.2)) := by
  induction i with
  | zero => exact (MeanLE.const _ 0).mono (by simpa) (by simp)
  | succ i ih =>
    refine (ih.add (meanLE_translate T (f := fun y => rampDist y.2.2 (D.thick h₀ (Z.pos y.1) y.2) (Y y.1) (Y (y.1 * T.θ y.2))) (by fun_prop) (by simp) p thin (i + 1))).mono
      (by push_cast; nlinarith [i.cast_nonneg (α := ℝ)]) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Marks.ae_lies.and (Marks.ae_window (Q := fun ω => P ≤ log ω.1) fun q m => .of_forall fun _ => m.1))] with ⟨z, ω⟩ ⟨o, l⟩
    dsimp only at o l ⊢
    grw [rampDist_triangle _ _ _ (Y (z * g * T.θ ω ^ (i + 1))), add_comm, mul_assoc _ (_ ^ _), ← pow_succ, rampDist_comm _ _ (Y (_ * _ ^ (i + 1 + 1)))]
    refine add_le_add le_rfl (rampDist_mono _ _ _ (Marks.thick_pos o pos _) ((Marks.thick_le o pos.le le le_rfl).trans ?_))
    refine le_trans (le_of_eq ?_) (Marks.thick_le (ξ := Z.pos (z * g) + P) o (nonneg_of_mul_nonneg_left (pos.le.trans le) (exp_pos _)) le_rfl ?_)
    · simp only [PrimeDivisors.thick, exp_add]; ring
    · rw [Z.pos_mul (z * g), Z.pos_pow, T.pos_θ]; push_cast; nlinarith [i.cast_nonneg (α := ℝ)]

end GaussianFoundations.SlidingFunctions.Max

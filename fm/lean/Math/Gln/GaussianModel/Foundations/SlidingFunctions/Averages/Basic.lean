import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Frobenius
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z) [T.Calculus]
  {m m' : Z → L.SubspaceFlag} {κ : Z → ℝ} {y : L.SubspaceFlag} {α : Type*} [MeasurableSpace α]

@[fun_prop] theorem bddFlags_avg {t : α → ℝ} {z : α → Z} (h : Marked m) (a : Measurable t) (b : Measurable z) : BddFlags fun x => T.avg m (t x) (z x) :=
  .of_le ((T.sqMeasurable_avg (m := fun _ : ℝ × Z => m) (h.measurable.comp measurable_snd) (fun _ => h) measurable_fst measurable_snd).comp (a.prodMk b) :)
    (fun _ => T.norm_avg_le h ..) (T.bddReal_total h.norm b)

@[fun_prop] theorem sqMeasurable_avg_comp {t : α → ℝ} {z : α → Z} (h : Marked m) (a : Measurable t) (b : Measurable z) :
    SqMeasurable fun x => T.avg m (t x) (z x) := (T.bddFlags_avg h a b).1

theorem height_avg_ne_top (h : Marked m) (t z) : (T.avg m t z).height ≠ ∞ := ne_top_of_le_ne_top (by simp) (T.height_avg_le h t z)

theorem bddReal_height_avg (h : Marked m) (t) : BddReal fun z => (T.avg m t z).height.toReal / exp (Z.pos z - t) :=
  .of_le (g := fun z => T.total (‖m ·‖) z ^ 2 / 4) (by fun_prop) (by fun_prop) fun z => by
    rw [abs_of_nonneg (by positivity), div_le_iff₀' (exp_pos _), ← mul_div_assoc]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (T.height_avg_le h t z)

@[simp] theorem avg_zero (t z) : T.avg (fun _ => 0) t z = 0 :=
  Flag.norm_eq_zero.1 (le_antisymm (by simpa using T.norm_avg_le .zero t z) (by simp))

theorem avg_congr (h : Marked m) (h' : Marked m') (t z) (e : ∀ᵐ ω ∂weights D, m (T.θ ω * z⁻¹) = m' (T.θ ω * z⁻¹)) : T.avg m t z = T.avg m' t z :=
  d2_eq_zero.1 (le_antisymm ((T.d2_avg_le h h' t z).trans_eq (integral_eq_zero_of_ae (e.mono fun _ e => by simp [e]))) (by simp))

theorem avg_const (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ) (n : y.In (Neutral ·)) (t z) : T.avg (fun ζ => κ ζ • y) t z = T.total κ z • y := by
  have h := k.marked (.const y)
  have q := T.total_nonneg p z
  have a := T.le_pair_avg h t z n
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) (T.norm_avg_le h t z) 2
  simp only [pair_smul_left _ _ (p _), Flag.norm_smul _ (p _), total_mul_const, pair_self] at a b
  refine eq_of_le_pair ?_
  rw [pair_smul_right _ _ q, Flag.norm_smul _ q]; nlinarith

theorem d2_avg_unit (h : Marked m) (t t' z) : d2 (T.avg m t z) (T.avg m t' z) ≤ 2 * |t' - t| * T.total (‖m ·‖) z := by
  simpa using T.d2_avg_move h h t t' z z

theorem mean_d2_avg_le (h : Marked m) (h' : Marked m') (t ξ) : ∫ z in unitBand Z ξ, d2 (T.avg m t z) (T.avg m' t z) ≤ 4 * ∫ ζ, d2 (m ζ) (m' ζ) :=
  (integral_mono (BddReal.integrable (by fun_prop)) (BddReal.integrable (by fun_prop)) (T.d2_avg_le h h' t)).trans
    (T.mean_total_le (h.d2 h').integrable_volume (h.d2 h').measurable (by simp) ξ)

theorem two_mul_resp_le (h : Marked m) (t z) (f : y.height ≠ ∞) :
    2 * (T.resp m t z y - y.height.toReal / exp (Z.pos z - t)) - ‖y‖ ^ 2 ≤ ‖T.avg m t z‖ ^ 2 - d2 (T.avg m t z) y ^ 2 := by
  linarith [T.resp_le h t z f, d2_sq (T.avg m t z) y]

theorem avg_further (h : Marked m) (h' : Marked m') (t z) (d : ∀ ζ, m ζ = 0 ∨ m' ζ = 0) :
    ‖T.avg (fun ζ => m ζ + m' ζ) t z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 - 2 * T.resp m' t z (T.avg m t z) ∈ Icc 0 (T.total (‖m' ·‖) z ^ 2) := by
  have e (y) : T.resp (fun ζ => m ζ + m' ζ) t z y = T.resp m t z y + T.resp m' t z y := Eq.trans
    (integral_congr_ae (.of_forall fun ω => by rcases d (T.θ ω * z⁻¹) with e | e <;> simp [e]))
    (integral_add (T.integrable_resp h z y) (T.integrable_resp h' z y))
  simpa [e, d2_comm (m _)] using Icc_subset_Icc_left (sq_nonneg _) (T.avg_rise h (h.add h') t z)

end GaussianFoundations.SlidingFunctions.Frobenius

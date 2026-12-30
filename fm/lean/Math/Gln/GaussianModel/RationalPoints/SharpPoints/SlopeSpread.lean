import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Points.Spread
open MeasureTheory Lin.Sub
open scoped ENNReal
variable (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

def size : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ∂μ

def sym : Measure ℝ := μ ∗ μ.neg

instance instIsProbabilityMeasureRealNeg : IsProbabilityMeasure μ.neg := ⟨by simp [Measure.neg_apply]⟩
instance : IsProbabilityMeasure (sym μ) := by unfold sym; infer_instance

theorem neg_conv : (μ ∗ ν).neg = μ.neg ∗ ν.neg := Measure.map_conv_addMonoidHom (negAddMonoidHom) measurable_neg

instance : (sym μ).IsNegInvariant := ⟨by rw [sym, neg_conv, Measure.neg_neg, Measure.conv_comm]⟩

theorem sym_conv : sym (μ ∗ ν) = sym μ ∗ sym ν := by
  simp only [sym, neg_conv, Measure.conv_assoc]
  rw [← Measure.conv_assoc ν, Measure.conv_comm ν, Measure.conv_assoc]

theorem size_conv : size (μ ∗ ν) = ∫⁻ x, ∫⁻ y, ‖x + y‖ₑ ∂ν ∂μ := Measure.lintegral_conv (by fun_prop)

theorem size_sym : size (sym μ) = ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ∂μ ∂μ := by
  rw [sym, size_conv]; exact lintegral_congr fun x => lintegral_map (by fun_prop) measurable_neg

theorem khintchine_inequality [μ.IsNegInvariant] [ν.IsNegInvariant] [ρ.IsNegInvariant] : size μ + size ν + size ρ ≤ 2 * size (μ ∗ ν ∗ ρ) := by
  let J (f : ℝ → ℝ → ℝ → ℝ≥0∞) := ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z ∂ρ ∂ν ∂μ
  have e (f : ℝ → ℝ → ℝ → ℝ≥0∞) (h : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) : J f = ∫⁻ p, f p.1 p.2.1 p.2.2 ∂μ.prod (ν.prod ρ) := by
    rw [lintegral_prod _ h.aemeasurable]
    exact lintegral_congr fun x => (lintegral_prod _ (h.comp measurable_prodMk_left).aemeasurable).symm
  have add (f g : ℝ → ℝ → ℝ → ℝ≥0∞) (h : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) (h' : Measurable fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) :
      J (fun x y z => f x y z + g x y z) = J f + J g := by rw [e _ (h.add h'), e _ h, e _ h', lintegral_add_left h]
  have a : J (‖· + · + ·‖ₑ) = size (μ ∗ ν ∗ ρ) := by
    rw [size_conv]; exact lintegral_congr fun x => by rw [Measure.lintegral_conv (by fun_prop)]; simp only [add_assoc]
  have b (f : ℝ → ℝ → ℝ → ℝ≥0∞) : J (fun x y z => f x (-y) z) = J f := lintegral_congr fun x => lintegral_neg_eq_self fun y => ∫⁻ z, f x y z ∂ρ
  have c (f : ℝ → ℝ → ℝ → ℝ≥0∞) : J (fun x y z => f x y (-z)) = J f := lintegral_congr fun x => lintegral_congr fun y => lintegral_neg_eq_self _
  have le : J (fun x y z => (‖x‖ₑ + ‖y‖ₑ + ‖z‖ₑ) + (‖x‖ₑ + ‖y‖ₑ + ‖z‖ₑ)) ≤ J fun x y z => (‖x + y + z‖ₑ + ‖x + y + -z‖ₑ) + (‖x + -y + z‖ₑ + ‖x + -y + -z‖ₑ) :=
    lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun z => by
      simp only [enorm_eq_nnnorm]; norm_cast; rw [← NNReal.coe_le_coe]; push_cast; simp only [Real.norm_eq_abs]; grind
  rw [add _ _ (by fun_prop) (by fun_prop), add (fun x y z => ‖x + y + z‖ₑ + ‖x + y + -z‖ₑ) _ (by fun_prop) (by fun_prop),
    b fun x y z => ‖x + y + z‖ₑ + ‖x + y + -z‖ₑ, add (‖· + · + ·‖ₑ) _ (by fun_prop) (by fun_prop), c (‖· + · + ·‖ₑ), a,
    add _ _ (by fun_prop) (by fun_prop), add _ _ (by fun_prop) (by fun_prop), ← two_mul, ← two_mul, ← two_mul] at le
  simpa [J, size] using (ENNReal.mul_le_mul_iff_right two_ne_zero (by simp)).1 le

theorem jensen [ν.IsNegInvariant] : size μ ≤ size (μ ∗ ν) := by
  rw [size_conv]
  refine lintegral_mono fun x => (ENNReal.mul_le_mul_iff_right two_ne_zero (by simp)).1 ?_
  calc 2 * ‖x‖ₑ = ∫⁻ y, ‖x + y + (x + -y)‖ₑ ∂ν := by simp [show ∀ y, x + y + (x + -y) = 2 * x by intro; ring, enorm_eq_nnnorm]
    _ ≤ ∫⁻ y, ‖x + y‖ₑ + ‖x + -y‖ₑ ∂ν := lintegral_mono fun _ => enorm_add_le ..
    _ = _ := by rw [lintegral_add_left (by fun_prop), lintegral_neg_eq_self (‖x + ·‖ₑ), two_mul]

theorem size_sym_le (w : ℝ) : size (sym μ) ≤ 2 * ∫⁻ x, ‖x + w‖ₑ ∂μ := by
  rw [size_sym]
  refine (lintegral_mono fun x => lintegral_mono fun y => add_sub_add_right_eq_sub x y w ▸ enorm_sub_le).trans ?_
  simp [lintegral_add_left measurable_const, lintegral_add_right _ measurable_const, two_mul]

theorem le_size_sym (i : Integrable (fun x => x) μ) : ∫⁻ x, ‖x - ∫ y, y ∂μ‖ₑ ∂μ ≤ size (sym μ) :=
  (lintegral_mono fun x => by simpa [integral_sub (integrable_const x) i] using enorm_integral_le_lintegral_enorm (μ := μ) (x - ·)).trans (size_sym μ).ge

end Spread

open Spread MeasureTheory
variable {L : Lin} [World L] {ι κ μ ν ρ : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] [Finite ρ]
  {A' A : L.Sub ι} {B' B : L.Sub κ} {C' C : L.Sub μ} {D' D : L.Sub ν} {E' E : L.Sub ρ}

def spread (A' A : L.Sub ι) : ℝ := (size (sym (slopes A' A))).toReal

structure RankOne (A' A : L.Sub ι) : Prop where
  isSubbundlePairRankOne : IsSubbundlePair A' A
  rk_eq : rk A - rk A' = 1

namespace RankOne
variable (a : RankOne A' A) (b : RankOne B' B)
include a

theorem prob : IsProbabilityMeasure (slopes A' A) := isProbabilityMeasure_iff_real.2 ((slopes_univ a.1).trans a.2)

theorem lintegral_eq (w : ℝ) : ∫⁻ x, ‖x + w‖ₑ ∂slopes A' A = .ofReal (h0 A' A w + h1 A' A w) := by
  have i : Integrable (· + w) (slopes A' A) := (integrable_slopes a.1).add (integrable_const w)
  rw [← ofReal_integral_norm_eq_lintegral_enorm i, h0_eq_integral a.1, h1_eq_integral a.1, ← integral_add i.pos_part (by simpa only [neg_add'] using i.neg_part)]
  congr; ext x; simp only [Real.norm_eq_abs]; grind

theorem size_le (w : ℝ) : size (sym (slopes A' A)) ≤ .ofReal (2 * (h0 A' A w + h1 A' A w)) := by
  have := a.prob; simpa [a.lintegral_eq] using size_sym_le (slopes A' A) w

theorem ne_top : size (sym (slopes A' A)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (a.size_le 0)

theorem spread_le (w : ℝ) : spread A' A ≤ 2 * (h0 A' A w + h1 A' A w) :=
  ENNReal.toReal_le_of_le_ofReal (by linarith [h0_nonneg a.1 w, h1_nonneg a.1 w]) (a.size_le w)

theorem le_spread : h0 A' A (ht A - ht A') + h1 A' A (ht A - ht A') ≤ spread A' A := by
  have := a.prob
  rw [spread, ← ENNReal.ofReal_le_iff_le_toReal a.ne_top, ← a.lintegral_eq]
  convert le_size_sym _ (integrable_slopes a.1) using 4; rw [integral_slopes a.1]; ring

include b

theorem adds (p : Adds A' A B' B C' C) : RankOne C' C :=
  have := a.prob; have := b.prob; ⟨p.isSubbundlePair_tensor, by rw [← slopes_univ p.isSubbundlePair_tensor, p.slopes_eq]; simp⟩

theorem spread_le_adds (p : Adds A' A B' B C' C) : spread A' A ≤ spread C' C := by
  have := a.prob; have := b.prob
  exact ENNReal.toReal_mono (a.adds b p).ne_top (by rw [p.slopes_eq, sym_conv]; exact jensen ..)

theorem spread_three (c : RankOne C' C) (p : Adds B' B C' C D' D) (q : Adds A' A D' D E' E) :
    spread A' A + spread B' B + spread C' C ≤ 2 * spread E' E := by
  have := a.prob; have := b.prob; have := c.prob
  have h := khintchine_inequality (sym (slopes A' A)) (sym (slopes B' B)) (sym (slopes C' C))
  rw [← sym_conv, ← sym_conv, ← p.slopes_eq, ← q.slopes_eq] at h
  simpa [ENNReal.toReal_add, a.ne_top, b.ne_top, c.ne_top, spread] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (a.adds (b.adds c p) q).ne_top) h

end RankOne
end GaussianFoundations.Points

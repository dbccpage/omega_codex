import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Variance
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SmoothedSubsheaves

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Set

namespace Grade

theorem lintegral_two_mul_posPart_sub (y : ℝ) : ∫⁻ u in Ioi 0, .ofReal (2 * max (y - u) 0) = .ofReal (max y 0 ^ 2) := by
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right y 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_eq_zero measurableSet_Ioi fun u (m : max y 0 < u) => by simp [(max_lt_iff.1 m).1.le], add_zero,
    setLIntegral_congr_fun (g := fun u => .ofReal (2 * (max y 0 - u))) measurableSet_Ioc fun u m => by dsimp only; congr 2; grind,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u m => mul_nonneg zero_le_two (sub_nonneg.2 m.2)),
    ← intervalIntegral.integral_of_le (le_max_right ..), intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left fun u => u, integral_id]
  congr 1; ring

theorem lintegral_sq_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} (m : Measurable f) (i : Integrable f μ) (j : Integrable f ν)
    (h : ∀ u, ∫ σ, max (f σ - u) 0 ∂μ ≤ ∫ σ, max (f σ - u) 0 ∂ν) : ∫⁻ σ, .ofReal (max (f σ) 0 ^ 2) ∂μ ≤ ∫⁻ σ, .ofReal (max (f σ) 0 ^ 2) ∂ν := by
  have e {μ : Measure ℝ} [IsFiniteMeasure μ] (i : Integrable f μ) :
      ∫⁻ σ, .ofReal (max (f σ) 0 ^ 2) ∂μ = ∫⁻ u in Ioi 0, .ofReal (2 * ∫ σ, max (f σ - u) 0 ∂μ) := by
    simp only [← lintegral_two_mul_posPart_sub, ← integral_const_mul]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    exact lintegral_congr fun u => (ofReal_integral_eq_lintegral_ofReal ((i.sub (integrable_const u)).pos_part.const_mul 2) (.of_forall (by simp))).symm
  rw [e i, e j]; exact lintegral_mono fun u => by grw [h u]

end Grade

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι]

namespace Piece

def mean (P : Piece c U) (X Y : L.Sub ι) : Form U := (rk Y - rk X)⁻¹ • (P.htForm X - P.htForm Y)

def tangent (P : Piece c U) (x v : U) (X : L.Sub ι) : ℝ :=
  rk X * P.form.ch x v - (P.form x * P.htForm X v + P.htForm X x * P.form v - 2 * inner ℝ (P.form.kappa x v) ((P.htForm X).kappa x v))

namespace Fin
variable {P : Piece c U} {X Y : L.Sub ι} {x : U} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y)
include h h' l

theorem smul_mean : (rk Y - rk X) • P.mean X Y = P.htForm X - P.htForm Y := by
  rcases l.eq_or_lt with rfl | l
  exacts [by simp, smul_inv_smul₀ (sub_pos.2 (rk_strictMono l)).ne' _]

theorem mul_mean (x) : (rk Y - rk X) * P.mean X Y x = P.ht x X - P.ht x Y := by
  simpa only [Form.smul_apply, Form.sub_apply, h.htForm_apply, h'.htForm_apply] using congrArg (· x) (h.smul_mean h' l)

theorem deg_mean (x) : P.vars.deg (P.probe x) Y - P.vars.deg (P.probe x) X = (rk Y - rk X) * (P.form + P.mean X Y) x := by
  have := h.mul_mean h' l x
  simp only [Piece.ht, Piece.rk, Form.add_apply] at this ⊢; linarith

theorem rk_sub_mul_ch_mean_le (x v) : (rk Y - rk X) * (P.form + P.mean X Y).ch x v ≤
    P.tangent x v Y - P.tangent x v X + (rk Y - rk X) * (P.mean X Y x * P.mean X Y v) := by
  simp only [tangent, eq_add_of_sub_eq (h.smul_mean h' l).symm, Form.chernForm_apply, Form.add_apply, Form.smul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, norm_add_sq_real]
  linear_combination ‖(P.mean X Y).kappa x v‖ ^ 2 * GaussianFoundations.rk_mono l

theorem integrable_law (x a) : Integrable (fun σ => σ - a) (P.law x X Y) :=
  (integrable_map_measure (by fun_prop) (by fun_prop)).2 (((integrable_slopes (h.isSubbundlePair_ev_of_le h' l x)).add (integrable_const _)).sub (integrable_const a))

theorem sq_mean (m : MemLp (fun σ => σ) 2 (P.law x X Y)) :
    P.sq x X Y (P.form x) = P.sq x X Y ((P.form + P.mean X Y) x) + (rk Y - rk X) * P.mean X Y x ^ 2 := by
  have := P.finite_law x X Y
  have i (a : ℝ) : Integrable (fun σ => (σ - a) ^ 2) (P.law x X Y) := (m.sub (memLp_const a)).integrable_sq
  have j := h.integrable_law h' l x (P.form x)
  have a := h.toHas.h0_sub_h1 h'.toHas x 0
  simp only [h.h0_eq_integral h' l, h.h1_eq_integral h' l, add_zero, sub_zero, zero_mul, ← h.mul_mean h' l, ← integral_sub j.pos_part j.neg_part,
    max_zero_sub_eq_self] at a
  rw [← sub_eq_iff_eq_add', sq, sq, ← integral_sub (i _) (i _)]
  trans ∫ σ, 2 * P.mean X Y x * (σ - P.form x) - P.mean X Y x ^ 2 ∂P.law x X Y
  · congr 1; ext; rw [Form.add_apply]; ring
  · rw [integral_sub (j.const_mul _) (integrable_const _), integral_const_mul, a, integral_const, h.law_univ h' l, smul_eq_mul]; ring

theorem sq_between (m : MemLp (fun σ => σ) 2 (P.law x X P.top)) (m' : MemLp (fun σ => σ) 2 (P.law x P.bot Y)) :
    MemLp (fun σ => σ) 2 (P.law x X Y) ∧ P.sq x X Y (P.form x) ≤ P.sq x X P.top (P.form x) + P.sq x P.bot Y (P.form x) := by
  have := P.finite_law (ι := ι) x
  have e {A B : L.Sub ι} (m : MemLp (fun σ => σ) 2 (P.law x A B)) : .ofReal (P.sq x A B (P.form x)) = ∫⁻ σ, .ofReal ((σ - P.form x) ^ 2) ∂P.law x A B :=
    ofReal_integral_eq_lintegral_ofReal (m.sub (memLp_const _)).integrable_sq (.of_forall fun _ => _root_.sq_nonneg _)
  have a := Grade.lintegral_sq_le (by fun_prop) (h.integrable_law h' l x (P.form x)) (h.integrable_law P.fin_top h.le_top x _) fun u => by
    simp only [sub_eq_add_neg _ u]
    rw [← h.h0_eq_integral h' l, ← h.h0_eq_integral P.fin_top h.le_top, h0_eq, h0_eq]
    exact h0_sub_le (h.isSubbundlePair_ev_of_le h' l x) (h'.isSubbundlePair_ev_of_le P.fin_top h'.le_top x) _
  have b := Grade.lintegral_sq_le (f := fun σ => -(σ - P.form x)) (by fun_prop) (h.integrable_law h' l x _).neg (P.fin_bot.integrable_law h' h'.bot_le x _).neg fun u => by
    rw [← h.h1_eq_integral h' l, ← P.fin_bot.h1_eq_integral h' h'.bot_le, h1_eq, h1_eq]
    exact h1_quot_le (P.fin_bot.isSubbundlePair_ev_of_le h h.bot_le x) (h.isSubbundlePair_ev_of_le h' l x) _
  have s (y : ℝ) : y ^ 2 = max y 0 ^ 2 + max (-y) 0 ^ 2 := by rcases le_total y 0 with h | h <;> simp [h]
  have k : ∫⁻ σ, .ofReal ((σ - P.form x) ^ 2) ∂P.law x X Y ≤ .ofReal (P.sq x X P.top (P.form x) + P.sq x P.bot Y (P.form x)) := by
    rw [ENNReal.ofReal_add (P.sq_nonneg ..) (P.sq_nonneg ..), e m, e m']
    refine le_trans ?_ ((add_le_add a b).trans (add_le_add ?_ ?_))
    · rw [← lintegral_add_left (by fun_prop)]; exact lintegral_mono fun σ => by rw [s (σ - _)]; exact ENNReal.ofReal_add_le
    all_goals exact lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (by rw [s (σ - _)]; simp)
  have M : MemLp (fun σ => σ) 2 (P.law x X Y) := by
    have : MemLp (fun σ => σ - P.form x) 2 (P.law x X Y) := (memLp_two_iff_integrable_sq (by fun_prop)).2
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => _root_.sq_nonneg _)).2 (k.trans_lt ENNReal.ofReal_lt_top)⟩
    simpa [Pi.add_def] using this.add (memLp_const (P.form x))
  exact ⟨M, (ENNReal.ofReal_le_ofReal_iff (add_nonneg (P.sq_nonneg ..) (P.sq_nonneg ..))).1 ((e M).trans_le k)⟩

end Fin
end Piece
end GaussianFoundations.Points.Construction.Flat

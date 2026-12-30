import Gln.GaussianModel.RankTwo.Automorphic.Twists.FunctionalEquation

noncomputable section
namespace Automorphic.Standard
open Complex Set Filter Topology Metric Twists ComplexConjugate
open scoped Real
variable {ι : Type} [Fintype ι] {L γ g : ℂ → ℂ} {c s : ℂ} {ρ : ι → ℂ}

def mirror (L : ℂ → ℂ) (s : ℂ) : ℂ := conj (L (1 - conj s))

theorem analyticAt_mirror (h : AnalyticAt ℂ L (1 - conj s)) : AnalyticAt ℂ (mirror L) s :=
  (differentiableOn_mirror fun _ m => AnalyticAt.differentiableAt m).analyticAt
    ((Continuous.tendsto (f := fun s => 1 - conj s) (by fun_prop) s).eventually h.eventually_analyticAt)

theorem differentiable_mirror (h : Differentiable ℂ L) : Differentiable ℂ (mirror L) := fun _ => (analyticAt_mirror (h.analyticAt _)).differentiableAt

theorem eventually_ne_zero (d : Differentiable ℂ L) {z} (n : L z ≠ 0) (s) : ∀ᶠ z in 𝓝[≠] s, L z ≠ 0 := not_frequently.1 fun h =>
  n (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (fun s _ => d.analyticAt s) isPreconnected_univ trivial h trivial)

structure Factor (γ : ℂ → ℂ) (c : ℂ) (ρ : ι → ℂ) : Prop where
  analytic {s : ℂ} : s.re ≤ 1 / 2 → AnalyticAt ℂ γ s
  unit {s : ℂ} : s.re = 1 / 2 → ‖γ s‖ = 1
  step {s : ℂ} : s.re ≤ 1 / 2 → ∀ᶠ z in 𝓝 s, γ (z - 2) = (c * ∏ i, (z - ρ i)) * γ z
  tame : Tame γ (-7 / 2) (1 / 2)

structure Shifts (L : ℂ → ℂ) (c : ℂ) (ρ : ι → ℂ) : Prop where
  entire : Differentiable ℂ L
  tame (a b) : Tame L a b
  divides {s : ℂ} : s.re < 1 / 2 → ∃ Z, AnalyticAt ℂ Z s ∧ L =ᶠ[𝓝 s] Z * mirror L
  step (s : ℂ) : L (s - 2) * mirror L s = (c * ∏ i, (s - ρ i)) * L s * mirror L (s - 2)

theorem Shifts.exists_factor (h : Shifts L c ρ) (n : c ≠ 0) {σ : ℝ} (far : ∀ s : ℂ, σ ≤ s.re → 1 / 2 ≤ ‖L s‖) :
    ∃ γ, Factor γ c ρ ∧ ∀ s : ℂ, s.re ≤ 1 / 2 → L s = γ s * mirror L s := by
  have nz : L σ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le (far _ le_rfl))
  have ne := eventually_ne_zero (differentiable_mirror h.entire) (z := 1 - σ) (by simpa [mirror])
  have ne' := eventually_ne_zero ((differentiable_mirror h.entire).comp (differentiable_id.sub_const 2)) (z := 1 - σ + 2) (by simpa [mirror])
  have line {s : ℂ} (e : s.re = 1 / 2) : ∃ Z, (AnalyticAt ℂ Z s ∧ L =ᶠ[𝓝 s] Z * mirror L) ∧ ‖Z s‖ = 1 := by
    replace e : 1 - conj s = s := Complex.ext (by norm_num [e]) (by simp)
    obtain ⟨k, g, a, n, eq⟩ := (h.entire.analyticAt s).exists_eventuallyEq_pow_smul_nonzero_iff.2
      (not_eventually.2 ((eventually_ne_zero h.entire nz s).frequently.filter_mono nhdsWithin_le_nhds))
    have b := analyticAt_mirror (s := s) (e.symm ▸ a :)
    have m : mirror g s ≠ 0 := by simpa [mirror, e]
    refine ⟨fun z => (-1) ^ k * g z / mirror g z, ⟨(analyticAt_const.mul a).div b m, ?_⟩, by simp [mirror, e, n]⟩
    filter_upwards [eq, (Continuous.tendsto' (f := fun s => 1 - conj s) (by fun_prop) _ _ e).eventually eq, b.continuousAt.eventually_ne m] with z p q r
    rw [Pi.mul_apply, p, show mirror L z = (-(z - s)) ^ k * mirror g z by rw [mirror, q]; simp [mirror, sub_right_comm _ z, e], neg_pow (z - s)]
    field_simp; simp [pow_right_comm _ k, mul_comm]
  let γ (s) := limUnder (𝓝[≠] s) fun z => L z / mirror L z
  have eq {s Z} (a : AnalyticAt ℂ Z s ∧ L =ᶠ[𝓝 s] Z * mirror L) : γ =ᶠ[𝓝 s] Z := by
    filter_upwards [a.1.eventually_analyticAt, a.2.eventually_nhds] with z a e
    refine (a.continuousAt.continuousWithinAt.tendsto.congr' ?_).limUnder_eq
    filter_upwards [ne z, nhdsWithin_le_nhds e] with w n e using eq_div_of_mul_eq n e.symm
  have good {s : ℂ} (l : s.re ≤ 1 / 2) : AnalyticAt ℂ γ s ∧ L =ᶠ[𝓝 s] γ * mirror L := by
    obtain ⟨Z, a⟩ := l.lt_or_eq.elim h.divides fun e => (line e).imp fun _ => And.left
    exact ⟨a.1.congr (eq a).symm, a.2.trans ((eq a).symm.mul .rfl)⟩
  have step {s : ℂ} (l : s.re ≤ 1 / 2) : ∀ᶠ z in 𝓝 s, γ (z - 2) = (c * ∏ i, (z - ρ i)) * γ z := by
    obtain ⟨a, e⟩ := good (s := s - 2) (by simp; linarith)
    have k := (continuous_sub_right (2 : ℂ)).continuousAt (x := s)
    refine ((a.continuousAt.comp (f := (· - 2)) k).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (ContinuousAt.mul (f := fun z => c * ∏ i, (z - ρ i)) (Continuous.continuousAt (by fun_prop)) (good l).1.continuousAt)).1 ?_
    filter_upwards [ne s, ne' s, nhdsWithin_le_nhds (good l).2, nhdsWithin_le_nhds (k.eventually e)] with z m n (p : _ = γ _ * _) (q : _ = γ _ * _)
    refine mul_right_cancel₀ (mul_ne_zero m n) ?_
    have := h.step z
    rw [p, q] at this; dsimp; linear_combination this
  refine ⟨γ, ⟨(good · |>.1), fun e => let ⟨Z, a, u⟩ := line e; (eq a).self_of_nhds ▸ u, step, ?_⟩, fun s l => (good l).2.self_of_nhds⟩
  have d {a b} (l : b ≤ 1 / 2) : DifferentiableOn ℂ γ (re ⁻¹' Icc a b) := fun s m => (good (m.2.trans l)).1.differentiableWithinAt
  obtain ⟨k, le⟩ := exists_nat_ge σ
  refine (?_ : ∀ k : ℕ, ∀ a b : ℝ, b ≤ 1 / 2 → b ≤ 1 - σ + k → Tame γ a b) k _ _ le_rfl (by linarith)
  refine Nat.rec (fun a b l u => ?_) fun k ih a b l u => ?_
  · obtain ⟨C, t⟩ := (Tame.of_le (f := fun _ => 2) (a := a) (b := b) (by fun_prop) 2 0 (by simp)).mul (h.tame a b) |>.bound
    refine ⟨d l, C, fun s m => le_trans ?_ (t s m)⟩
    grw [(good (m.2.trans l)).2.self_of_nhds, Pi.mul_apply, norm_mul, norm_mul, mirror, norm_conj, ← far _ (by simp at u ⊢; linarith [m.2])]; simp; linarith
  obtain ⟨C, t⟩ := (ih (a - 2) (b - 2) (by linarith) (by push_cast at u; linarith)).bound
  obtain ⟨M, near⟩ := ((isCompact_closedBall (0 : ℂ) (‖ρ‖ + 1)).inter_right (isClosed_Icc.preimage continuous_re)).exists_bound_of_continuousOn
    ((d (a := a) l).continuousOn.mono inter_subset_right)
  refine .of_le (d l) (max M ‖c‖⁻¹) |C| fun s m => ?_
  obtain p | p := le_total ‖s‖ (‖ρ‖ + 1)
  · exact (near s ⟨by simpa, m⟩).trans ((le_max_left ..).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
  have one : 1 ≤ ∏ i, ‖s - ρ i‖ := (Finset.prod_const_one (s := .univ)).ge.trans (by
    gcongr with i; linarith [norm_le_pi_norm ρ i, norm_sub_norm_le s (ρ i)])
  replace t := t (s - 2) (by simpa using m)
  rw [show (s - 2).im = s.im by simp] at t
  grw [← le_max_right, ← abs_im_le_norm s, ← le_abs_self C, ← t, (step (m.2.trans l)).self_of_nhds, norm_mul, norm_mul, norm_prod, ← one]; simp [n]

theorem logDeriv_le {δ : ℝ} (p : 0 < δ) (d : DifferentiableOn ℂ g (ball s 2)) (n : g s ≠ 0) (h : ∀ z ∈ ball s 2, ‖g z‖ ≤ (1 + δ) * ‖g s‖) : ‖logDeriv g s‖ ≤ 2 * δ := by
  have m : MapsTo (s + ·) (ball 0 2) (ball s 2) := fun z => by simp
  replace d : DifferentiableOn ℂ (fun z => g (s + z) / g s - 1) (ball 0 2) := ((d.comp (by fun_prop) m).div_const _).sub_const 1
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * δ) one_pos (d.diffContOnCl_ball (closedBall_subset_ball one_lt_two)) fun z e =>
    (borelCaratheodory_zero p d (fun z i => by
      simp only [mem_ofPred_eq, sub_re, one_re]; grw [re_le_norm, norm_div, h _ (m i)]; simp [n]) two_pos (sphere_subset_ball one_lt_two e) (by simp [n])).trans (by
        norm_num [mem_sphere_zero_iff_norm.1 e])
  simpa [deriv_comp_const_add, logDeriv] using this

namespace Factor
variable (h : Factor γ c ρ)
include h

theorem turns : Turns γ fun t => -(logDeriv γ (1 / 2 + t * I)).re := by
  have a (t : ℝ) := h.analytic (s := 1 / 2 + t * I) (by simp)
  have u (t : ℝ) := h.unit (s := 1 / 2 + t * I) (by simp)
  have n t := norm_ne_zero_iff.1 ((u t).trans_ne one_ne_zero)
  have k : Continuous fun t : ℝ => logDeriv γ (1 / 2 + t * I) * I := .mul_const (continuous_iff_continuousAt.2 fun t =>
    ((a t).deriv.div (a t) (n t)).continuousAt.comp (f := fun t : ℝ => 1 / 2 + t * I) (by fun_prop)) _
  obtain ⟨g, d⟩ : ∃ g : ℝ → ℂ, ∀ t : ℝ, HasDerivAt g (logDeriv γ (1 / 2 + t * I) * I) t ∧ g 0 = 0 := ⟨_, fun t => ⟨(k.integral_hasStrictDerivAt 0 t).hasDerivAt, by simp⟩⟩
  have z (t : ℝ) : HasDerivAt (fun t : ℝ => γ (1 / 2 + t * I) / exp (g t)) 0 t :=
    (((a t).differentiableAt.hasDerivAt.comp (t : ℂ) ((hasDerivAt_mul_const I).const_add (1 / 2))).comp_ofReal.div (d t).1.cexp (exp_ne_zero _)).congr_deriv (by
      have := n t; simp only [Function.comp, logDeriv_apply]; generalize γ _ = x at *; field)
  have e (t : ℝ) := (div_eq_iff (exp_ne_zero _)).1 (is_const_of_deriv_eq_zero (z · |>.differentiableAt) (z · |>.deriv) t 0)
  simp only [(d 0).2, exp_zero, div_one] at e
  refine ⟨_, fun t => -(g t).im, u 0, fun t => ⟨(e t).trans ?_, .neg ((imCLM.hasFDerivAt.comp_hasDerivAt t (d t).1).congr_deriv (by simp))⟩⟩
  have := u t
  rw [e, norm_mul, u, one_mul, norm_exp, Real.exp_eq_one_iff] at this
  congr 2; apply Complex.ext <;> simp [this]

theorem steady {T ε κ : ℝ} {m : ℕ} (card : Fintype.card ι = m) (p : 0 < T) (e : ‖c‖ * T ^ m = rexp (2 * κ)) (r : s.re = 1 / 2) (one : T⁻¹ ≤ ε)
    (small : (m + 4) ^ 2 * ε ≤ 1) (near : ∀ i, ‖s - ρ i - T * I‖ ≤ T * ε) : ‖logDeriv γ s + κ‖ ≤ 5 * (m + 4) ^ 2 * ε := by
  have τ := inv_pos.2 p
  have ε₀ := τ.trans_le one
  have m₀ := m.cast_nonneg (α := ℝ)
  have half : ε ≤ 1 / 2 := by grw [← m₀] at small; linarith
  have prod (x : ℝ) : ‖c‖ * ∏ _ : ι, T * rexp x = rexp (2 * κ + m * x) := by simp [card, mul_pow, Real.exp_add, ← e, Real.exp_nat_mul, mul_assoc]
  have nT : ‖T * I‖ = T := by simp [p.le]
  have up (z) : ‖c * ∏ i, (z - ρ i)‖ ≤ rexp (2 * κ + m * (ε + ‖z - s‖ * T⁻¹)) := by
    rw [← prod, norm_mul, norm_prod]; gcongr with i
    grw [show z - ρ i = s - ρ i - T * I + (z - s) + T * I by ring, norm_add₃_le, near, nT, ← Real.add_one_le_exp]; apply le_of_eq; field
  have low i : T * rexp (-2 * ε) ≤ ‖s - ρ i‖ ∧ T / 2 ≤ ‖s - ρ i‖ := by
    have := norm_le_insert (s - ρ i) (T * I)
    grw [nT, near] at this
    have : rexp (-2 * ε) ≤ 1 - ε := by
      grw [neg_mul, Real.exp_neg, ← Real.add_one_le_exp, inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith only [half, ε₀]
    constructor <;> nlinarith
  let E (z : ℂ) := exp (κ * (z - s) + (T⁻¹ : ℝ) * (z - s) ^ 2)
  have nE z : ‖E z‖ = rexp (κ * (z.re - 1 / 2) + T⁻¹ * ((z.re - 1 / 2) ^ 2 - |z.im - s.im| ^ 2)) := by
    rw [norm_exp, add_re, re_ofReal_mul, re_ofReal_mul, sq_abs]; simp [sq, r]
  have t : Tame E (-7 / 2) (1 / 2) := .of_le (by fun_prop) (rexp (|κ| * 4 + T⁻¹ * 16)) 0 fun z ⟨a, b⟩ => by
    rw [nE, zero_mul, Real.exp_zero, mul_one]; gcongr rexp (?_ + _ * ?_)
    · nlinarith only [a, b, neg_abs_le κ, abs_nonneg κ]
    · nlinarith only [a, b, sq_nonneg |z.im - s.im|]
  have bound := (h.tame.mul t).phragmen (by norm_num) (k := 0) (Real.exp_nonneg ((m ^ 2 + 6 * m + 16) * ε)) fun z o => by
    rw [pow_zero, mul_one, norm_mul, nE]
    obtain o | o := o
    · have a := (h.step (s := z + 2) (by simp; linarith)).self_of_nhds
      have b := (h.step (s := z + 2 + 2) (by simp; linarith)).self_of_nhds
      rw [add_sub_cancel_right] at a b
      grw [a, b, norm_mul, up, norm_mul, up, h.unit (by simp; linarith), mul_one, ← Real.exp_add, ← Real.exp_add, norm_le_abs_re_add_abs_im, norm_le_abs_re_add_abs_im]
      norm_num [o, r, -sq_abs]
      nlinarith only [mul_nonneg τ.le (sq_nonneg (|z.im - s.im| - m)), mul_nonneg (sub_nonneg.2 one) (show (0 : ℝ) ≤ m ^ 2 + 2 * m + 16 by positivity), mul_nonneg m₀ ε₀.le]
    rw [h.unit o, one_mul, o, Real.exp_le_exp]
    exact le_trans (b := 0) (by simp; positivity) (by positivity)
  have n i := norm_pos_iff.1 ((half_pos p).trans_le (low i).2)
  have u := h.unit r
  have centre : rexp (-2 * m * ε) ≤ ‖γ (s - 2) * E (s - 2)‖ := calc
    _ ≤ (‖c‖ * ∏ _ : ι, T * rexp (-2 * ε)) * ‖E (s - 2)‖ := by rw [prod, nE, ← Real.exp_add]; norm_num [r]; linarith
    _ ≤ _ := by simp only [(h.step r.le).self_of_nhds, norm_mul, u, mul_one, norm_prod]; gcongr with i; exact (low i).1
  have ne := norm_pos_iff.1 ((Real.exp_pos _).trans_le centre)
  have mem : MapsTo (· - 2) (ball s 2) (re ⁻¹' Icc (-7 / 2) (1 / 2)) := fun z m => by
    have := abs_le.1 ((abs_re_le_norm _).trans (mem_ball_iff_norm.1 m).le)
    simp at this ⊢; constructor <;> linarith
  have key := logDeriv_le (g := fun z => γ (z - 2) * E (z - 2)) (δ := 2 * ((m + 4) ^ 2 * ε)) (by positivity) ((h.tame.mul t).1.comp (by fun_prop) mem) ne fun z i => by
    have := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := (m + 4) ^ 2 * ε) (by rwa [abs_of_pos (by positivity)]))
    rw [abs_of_pos (by positivity)] at this
    grw [bound _ (mem i), ← this, add_sub_cancel, ← centre, ← Real.exp_add]; simp; linarith
  have eq : (fun z => γ (z - 2) * E (z - 2)) =ᶠ[𝓝 s] fun z => c * ((∏ i, (z - ρ i)) * γ z * E (z - 2)) := (h.step r.le).mono fun z e => by simp only [e, mul_assoc]
  simp only [eq.self_of_nhds, mul_ne_zero_iff] at ne
  have := (h.analytic r.le).differentiableAt
  have dE : logDeriv (fun z => E (z - 2)) s = κ - 4 * (T⁻¹ : ℝ) := by
    have d := ((hasDerivAt_id' s).sub_const 2).sub_const s
    rw [logDeriv_apply, ((d.const_mul _).fun_add ((d.fun_pow 2).const_mul _)).cexp.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]; simp; ring
  rw [(logDeriv_congr_nhds eq).self_of_nhds, logDeriv_const_mul _ _ ne.1, logDeriv_fun_mul (f := fun z => (∏ i, (z - ρ i)) * γ z) (g := fun z => E (z - 2)) s
    (mul_ne_zero_iff.2 ne.2.1) ne.2.2 (by fun_prop) (by fun_prop),
    logDeriv_fun_mul (f := fun z => ∏ i, (z - ρ i)) s ne.2.1.1 ne.2.1.2 (by fun_prop) this, logDeriv_fun_prod (f := fun i z => z - ρ i) (fun i _ => n i) (by fun_prop), dE] at key
  have sum : ‖∑ i, logDeriv (· - ρ i) s‖ ≤ m * (2 * T⁻¹) := (norm_sum_le_of_le _ fun i _ =>
    le_of_eq_of_le (by simp [logDeriv]) (inv_anti₀ (half_pos p) (low i).2)).trans (by simp [card, div_eq_mul_inv])
  grw [show logDeriv γ s + κ = ∑ i, logDeriv (· - ρ i) s + logDeriv γ s + (κ - 4 * (T⁻¹ : ℝ)) - ∑ i, logDeriv (· - ρ i) s + (4 * T⁻¹ : ℝ) by push_cast; ring,
    norm_add_le, norm_sub_le, key, sum, norm_real, Real.norm_of_nonneg (by positivity), one]
  nlinarith only [mul_nonneg ε₀.le (sq_nonneg (m + 3 : ℝ)), ε₀]

theorem le {u M D : ℝ} (one : 1 ≤ M) (one' : 1 ≤ D) (e : ‖c‖ ≤ M * rexp (4 * u)) (near : ∀ i, 1 + ‖ρ i‖ ≤ D) (m : s.re ∈ Icc (-3 / 2) (1 / 2)) :
    ‖γ s‖ ≤ rexp (2 * u * (1 / 2 - s.re)) * (M * (6 * D) ^ Fintype.card ι) * (1 + |s.im|) ^ Fintype.card ι := by
  have t : Tame (fun s => exp (2 * u * (s - 1 / 2))) (-3 / 2) (1 / 2) := .of_le (by fun_prop) (rexp (4 * |u|)) 0 fun z ⟨a, b⟩ => by
    simp [norm_exp]; nlinarith only [a, b, neg_abs_le u, abs_nonneg u]
  have sub : Icc (-3 / 2 : ℝ) (1 / 2) ⊆ Icc (-7 / 2) (1 / 2) := Icc_subset_Icc_left (by norm_num)
  have := (Tame.mul ⟨h.tame.1.mono (preimage_mono sub), h.tame.2.imp fun _ h s m => h s (sub m)⟩ t).phragmen (by norm_num) (M := M * D ^ Fintype.card ι)
    (k := Fintype.card ι) (by positivity) (fun z o => ?_) s m
  · rw [norm_mul, norm_exp, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv _ (rexp _), ← Real.exp_neg] at this
    refine this.trans_eq ?_; norm_num; ring_nf
  obtain o | o := o
  · have a := (h.step (s := z + 2) (by simp; linarith)).self_of_nhds
    rw [add_sub_cancel_right] at a
    have : ∏ i, ‖z + 2 - ρ i‖ ≤ ∏ _ : ι, D * (1 + |z.im|) := by
      gcongr with i; grw [norm_sub_le, norm_le_abs_re_add_abs_im]; norm_num [o]; nlinarith [near i, abs_nonneg z.im]
    grw [a, norm_mul, norm_mul, norm_mul, norm_prod, this, e, h.unit (by simp; linarith), norm_exp,
      show (2 * u * (z - 1 / 2)).re = -(4 * u) by simp [o]; ring, Real.exp_neg, Finset.prod_const, mul_pow]
    field_simp; simp
  grw [norm_mul, h.unit o, ← one, ← one', ← abs_nonneg]; simp [norm_exp, o]

end Automorphic.Standard.Factor

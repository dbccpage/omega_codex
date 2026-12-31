import Gln.GaussianModel.SteinbergForms.Automorphic.Landau
import Gln.GaussianModel.SteinbergForms.Automorphic.Hadamard

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Set LSeries Complex ComplexConjugate
open GaussianFoundations.Zeros.LFun (IsEntireOfOrderOne)
open GaussianFoundations.HeckeCharacters₂ (eventually_re eq_of_punctured)

variable {x y : ℕ → ℂ} {m f g A : ℂ → ℂ} {s : ℂ} {σ τ : ℝ}

theorem agree (h : ∀ s : ℂ, σ < s.re → MeromorphicAt f s) (k : ∀ s : ℂ, σ < s.re → MeromorphicAt g s) (e : ∀ s : ℂ, τ < s.re → f =ᶠ[𝓝[≠] s] g)
    (l : σ < s.re) : f =ᶠ[𝓝[≠] s] g := by
  simp only [eventuallyEq_iff_sub (f := f)] at e ⊢
  obtain ⟨z, a, b⟩ := ((eventually_gt_atTop σ).and (eventually_gt_atTop τ)).exists
  exact meromorphicOrderAt_eq_top_iff.1 <| by_contra fun n => MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (f := f - g) (U := {s | σ < s.re}) (y := z)
    (fun s l => (h s l).sub (k s l)) (convex_halfSpace_re_gt σ).isPreconnected l a n (meromorphicOrderAt_eq_top_iff.2 (e z b))

theorem near_re (h : ∀ s : ℂ, σ < s.re → f s = g s) (s : ℂ) (l : σ < s.re) : f =ᶠ[𝓝[≠] s] g := nhdsWithin_le_nhds ((eventually_re l).mono h)

theorem agree_analytic (h : ∀ s : ℂ, σ < s.re → AnalyticAt ℂ f s) (k : ∀ s : ℂ, σ < s.re → AnalyticAt ℂ g s) (e : ∀ s : ℂ, τ < s.re → f s = g s)
    (s : ℂ) (l : σ < s.re) : f s = g s :=
  eq_of_punctured (h s l).continuousAt (k s l).continuousAt (agree (fun s l => (h s l).meromorphicAt) (fun s l => (k s l).meromorphicAt) (near_re e) l)

private theorem sparse_add {a b c : ℝ} {p q r : Prop} (h : 0 ≤ a ∧ (¬p → c ≤ a)) (k : 0 ≤ b ∧ (¬q → c ≤ b)) (e : p → q → r) :
    0 ≤ a + b ∧ (¬r → c ≤ a + b) :=
  ⟨add_nonneg h.1 k.1, fun n => (em p).elim (fun x => le_add_of_nonneg_of_le h.1 (k.2 (mt (e x) n))) fun x => le_add_of_le_of_nonneg (h.2 x) k.1⟩

structure HasDivisor (x : ℕ → ℂ) (m : ℂ → ℂ) : Prop where
  bound : x ∈ mangoldt
  symm (ρ) : m (1 - conj ρ) = m ρ
  sparse : ∃ w : ℂ → ℝ, Summable w ∧ ∀ ρ, 0 ≤ w ρ ∧ (m ρ ≠ 0 → (1 + ‖ρ‖)⁻¹ ^ 2 ≤ w ρ)
  poles : ∃ G, (∀ s : ℂ, 1 < s.re → G =ᶠ[𝓝[≠] s] LSeries x) ∧
    ∀ ρ : ℂ, 0 < ρ.re → MeromorphicAt G ρ ∧ Tendsto (fun s => (s - ρ) * G s) (𝓝[≠] ρ) (𝓝 (m ρ))
  hadamard : ∃ R : ℝ → ℂ, Tendsto R atTop (𝓝 0) ∧ ∀ᵐ t : ℝ, HasSum (fun ρ => m ρ / (2 + t * I - ρ) ^ 2) (LSeries (logMul x) (2 + t * I) + R t)

def divided : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | ∃ m, HasDivisor x m}
  zero_mem' := ⟨0, zero_mem _, by simp, ⟨0, summable_zero, by simp⟩, ⟨0, by simp, fun _ _ => ⟨.const 0 _, by simp⟩⟩, fun _ => 0, by simp [logMul, LSeries, term]⟩
  add_mem' := by
    rintro x y ⟨m, b, symm, ⟨w, sum, le⟩, ⟨G, e, g⟩, R, r, h⟩ ⟨m', b', symm', ⟨w', sum', le'⟩, ⟨G', e', g'⟩, R', r', h'⟩
    refine ⟨m + m', add_mem b b', by simp [symm, symm'], ⟨_, sum.add sum', fun ρ => sparse_add (le ρ) (le' ρ) (by simp +contextual)⟩,
      ⟨G + G', fun s l => ((e s l).add (e' s l)).trans (near_re (fun s l => (LSeries_add (summable_mangoldt b l) (summable_mangoldt b' l)).symm) s l),
        fun ρ p => ⟨(g ρ p).1.add (g' ρ p).1, by simpa [mul_add] using (g ρ p).2.add (g' ρ p).2⟩⟩, fun t => R t + R' t, by simpa using r.add r', ?_⟩
    filter_upwards [h, h'] with t h h'
    have k {x} (b : x ∈ mangoldt) := LSeriesSummable_logMul_of_lt_re (abscissa_lt (s := 2 + t * I) (fun _ => summable_mangoldt b) (by simp))
    rw [show logMul (x + y) = logMul x + logMul y from funext fun _ => mul_add .., LSeries_add (k b) (k b'), add_add_add_comm]
    simpa only [Pi.add_apply, add_div] using h.add h'
  smul_mem' := by
    rintro c x ⟨m, b, symm, ⟨w, sum, le⟩, ⟨G, e, g⟩, R, r, h⟩
    refine ⟨c • m, mangoldt.smul_mem c b, by simp [symm], ⟨w, sum, fun ρ => (le ρ).imp_right (· ∘ right_ne_zero_of_mul)⟩,
      ⟨(c * G ·), fun s l => (e s l).mono fun s e => by simp [e], fun ρ p => ⟨.mul (.const c _) (g ρ p).1, by simpa [mul_left_comm c] using (g ρ p).2.const_mul c⟩⟩,
      (c * R ·), by simpa using r.const_mul c, h.mono fun t h => ?_⟩
    rw [show logMul (c • x) = c • logMul x from funext fun _ => mul_left_comm .., LSeries_smul, ← mul_add]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc] using h.mul_left c

namespace HasDivisor
variable (h : HasDivisor x m)
include h

theorem re_le {ρ} (n : m ρ ≠ 0) : ρ.re ≤ 1 := not_lt.1 fun l => n <| by
  obtain ⟨G, e, g⟩ := h.poles
  simpa using tendsto_nhds_unique (g ρ (one_pos.trans l)).2
    ((((continuous_sub_right ρ).tendsto ρ).mul (analytic_mangoldt h.bound l).continuousAt).mono_left nhdsWithin_le_nhds |>.congr' (.mul .rfl (e ρ l).symm))

variable (k : y ∈ tame ⊓ mangoldt) (same : ∀ᶠ p : ℕ in atTop, p.Prime → x p = y p)
include k same

theorem summable : Summable (‖m ·‖ ^ 2) := by
  obtain ⟨G, e, g⟩ := h.poles
  obtain ⟨q, ⟨C, b⟩, z, t, split⟩ := exists_squares (sub_mem h.bound k.2) (by simpa only [Pi.sub_apply, sub_eq_zero])
  obtain ⟨σ, half, P, f, ne, a, eq⟩ := tame.add_mem k.1 t.1
  have E (s : ℂ) (l : 1 / 2 < s.re) : AnalyticAt ℂ (fun s => LSeries q (2 * s)) s := (analytic_mangoldt ⟨C, b⟩ (by simp; linarith)).comp (f := (2 * ·)) (by fun_prop)
  have path (ρ : ℂ) : Tendsto (fun δ : ℝ => ρ + δ / 2) (𝓝[>] 0) (𝓝[≠] ρ) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun δ p => by simpa using p.out.ne'⟩
  have zero {f : ℂ → ℂ} {ρ} (c : ContinuousAt f ρ) : Tendsto (fun δ : ℝ => δ * f (ρ + δ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0)).tendsto.mul (c.continuousWithinAt.tendsto.comp (path ρ))
  have lim (ρ : ℂ) (l : 1 / 2 ≤ ρ.re) (n : P.eval ρ ≠ 0) : Tendsto (fun δ : ℝ => δ * LSeries q (2 * (ρ + δ / 2))) (𝓝[>] 0) (𝓝 (2 * m ρ)) := by
    obtain ⟨mero, res⟩ := g ρ (by linarith)
    refine sub_zero (2 * m ρ) ▸ (((res.comp (path ρ)).const_mul 2).sub (zero ((a ρ (half.trans_le l)).fun_div (analytic_eval P) n).continuousAt)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, (path ρ).eventually (mero.eventually_analyticAt.and (nhdsWithin_le_nhds (P.continuousAt.eventually_ne n)))] with δ p ⟨an, n⟩
    replace l : 1 / 2 < (ρ + δ / 2).re := by simp; linarith [p.out]
    have F (s : ℂ) (l : 1 / 2 < s.re) := (a s (half.trans l)).fun_add ((analytic_eval P).fun_mul (E s l))
    have := eq_of_punctured ((analytic_eval P).fun_mul an).continuousAt (F _ l).continuousAt <| agree (τ := 1)
      (fun s l => (analytic_eval P).meromorphicAt.fun_mul (g s (by linarith)).1) (fun s l => (F s l).meromorphicAt) (fun s l =>
        (EventuallyEq.rfl.fun_mul (e s l)).trans (near_re (fun s l => by
          rw [(eq s l).2, LSeries_add (summable_mangoldt k.2 l) (summable_mangoldt t.2 l), ← mul_add, add_assoc, ← split s l,
            LSeries_sub (summable_mangoldt h.bound l) (summable_mangoldt k.2 l), add_sub_cancel]) s l)) l
    rw [eq_sub_of_add_eq this.symm, ← mul_sub, mul_div_cancel_left₀ _ n, Function.comp]; ring
  have off (ρ : ℂ) (l : 1 / 2 < ρ.re) (n : P.eval ρ ≠ 0) : m ρ = 0 := by simpa using tendsto_nhds_unique (lim ρ l.le n) (zero (f := fun s => LSeries q (2 * s)) (E ρ l).continuousAt)
  have line : Summable ({ρ : ℂ | ρ.re = 1 / 2 ∧ P.eval ρ ≠ 0}.indicator (‖2 * m ·‖ ^ 2)) := by
    refine summable_of_sum_le (c := C ^ 2) (indicator_nonneg fun _ _ => sq_nonneg _) fun T => ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    have e {ρ : ℂ} (h : ρ.re = 1 / 2) : ⟨1 / 2, 2 * ρ.im / 2⟩ = ρ := Complex.ext h.symm (by simp)
    refine le_trans ?_ (bessel b (T := {ρ ∈ T | ρ.re = 1 / 2 ∧ P.eval ρ ≠ 0}.image (2 * ·.im)) (r := fun t => 2 * m ⟨1 / 2, t / 2⟩) ?_)
    · rw [Finset.sum_image fun a c b d k => by rw [← e (Finset.mem_filter.1 c).2.1, ← e (Finset.mem_filter.1 d).2.1]; simp only [k]]
      exact (Finset.sum_congr (by ext; simp) fun ρ c => by rw [e (Finset.mem_filter.1 c).2.1]).le
    refine Finset.forall_mem_image.2 fun ρ c => ?_
    obtain ⟨-, l, n⟩ := Finset.mem_filter.1 c
    rw [e l]
    convert lim ρ l.ge n using 4
    apply Complex.ext <;> simp [l]; ring
  have roots := (Polynomial.finite_setOfPred_isRoot ne).eventually_cofinite_notMem
  refine line.of_norm_bounded_eventually ?_
  filter_upwards [roots, (Function.Involutive.injective (f := fun ρ : ℂ => 1 - conj ρ) fun _ => by simp).tendsto_cofinite.eventually roots] with ρ n n'
  obtain l | l | l := lt_trichotomy ρ.re (1 / 2)
  · simpa [← h.symm ρ, off _ (by simp; linarith) n'] using indicator_nonneg (fun _ _ => sq_nonneg _) _
  · rw [indicator_of_mem (by exact ⟨l, n⟩)]; simp; nlinarith [sq_nonneg ‖m ρ‖]
  · simpa [off ρ l n] using indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem eq_zero : x = 0 := by
  obtain ⟨w, sum, le⟩ := h.sparse
  obtain ⟨R, r, e⟩ := h.hadamard
  have weight {ρ} (n : m ρ ≠ 0) : (1 + |ρ.im|)⁻¹ ^ 2 ≤ 4 * w ρ := by
    have : |ρ.re| ≤ 1 := abs_le.2 ⟨by have := h.re_le ((h.symm ρ).trans_ne n); simp at this; linarith, h.re_le n⟩
    grw [← (le ρ).2 n, show 1 + ‖ρ‖ ≤ 2 * (1 + |ρ.im|) by linarith [norm_le_abs_re_add_abs_im ρ, abs_nonneg ρ.im], mul_inv]; linarith
  have total : Summable fun ρ => ‖m ρ‖ / (1 + |ρ.im|) := ((h.summable k same).add (sum.mul_left 4)).of_nonneg_of_le (fun _ => by positivity) fun ρ => by
    by_cases n : m ρ = 0
    · simpa [n] using (le ρ).1
    · rw [div_eq_mul_inv]; nlinarith [weight n, sq_nonneg (‖m ρ‖ - (1 + |ρ.im|)⁻¹), sq_nonneg ‖m ρ‖, (le ρ).1]
  ext n
  by_cases big : n ≤ 1
  · obtain ⟨C, b⟩ := h.bound
    have := b n
    interval_cases n <;> simpa using this
  refine (mul_eq_zero.1 (eq_zero_of_sparse (LSeriesSummable_logMul_of_lt_re (abscissa_lt (fun _ => summable_mangoldt h.bound) (by simp))) (fun _ => norm_nonneg _) total
    (fun ε p => ?_) (by omega))).resolve_left (by rw [← natCast_log]; exact ofReal_ne_zero.2 (Real.log_pos (mod_cast not_le.1 big)).ne')
  obtain ⟨T, small⟩ := eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 r ε p)
  refine ⟨T, e.mono fun t e l => (norm_le_add_norm_add _ (R t)).trans ((add_comm ..).trans_le (add_le_add (small t l).le (e.norm_le_of_bounded (Summable.hasSum ?_) fun ρ => ?_)))⟩
  · refine (total.mul_right (2 + |t|)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (poisson_pos ..).le) fun ρ => ?_
    rw [div_mul, poisson, ← div_eq_mul_inv]; gcongr
    rw [div_le_iff₀ (by positivity), ← sq_abs]
    nlinarith [abs_sub_abs_le_abs_sub ρ.im t, abs_sub_comm t ρ.im, sq_nonneg (|t - ρ.im| - 1), mul_nonneg (sq_nonneg |t - ρ.im|) (abs_nonneg t), abs_nonneg (t - ρ.im)]
  by_cases n : m ρ = 0; simp [n]
  rw [norm_div, poisson, ← div_eq_mul_inv, norm_pow, Complex.sq_norm, normSq_apply]; gcongr _ / ?_
  simp; nlinarith [h.re_le n]

end HasDivisor

theorem order_ne_top (d : Differentiable ℂ f) (ne : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := fun h =>
  ne (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => d.analyticAt z) analyticOnNhd_const (analyticOrderAt_eq_top.1 h))

theorem analytic_mirror (h : AnalyticAt ℂ f (1 - conj s)) : AnalyticAt ℂ (fun s => conj (f (1 - conj s))) s :=
  analyticAt_iff_eventually_differentiableAt.2 <| (((continuous_conj.tendsto s).const_sub 1).eventually h.eventually_analyticAt).mono fun z a => by
    simpa only [conj_conj] using! (a.differentiableAt.comp (conj z) (differentiableAt_id.const_sub 1)).conj_conj

theorem order_mirror (d : Differentiable ℂ f) (ne : f ≠ 0) : analyticOrderAt (fun s => conj (f (1 - conj s))) s = analyticOrderNatAt f (1 - conj s) := by
  obtain ⟨g, a, n, e⟩ := (d.analyticAt _).analyticOrderAt_ne_top.1 (order_ne_top d ne (1 - conj s))
  generalize analyticOrderNatAt f _ = k at e
  refine (analytic_mirror (d.analyticAt _)).analyticOrderAt_eq_natCast.2 ⟨_, (analyticAt_const (v := (-1) ^ k)).fun_mul (analytic_mirror a), by simpa, ?_⟩
  filter_upwards [((continuous_conj.tendsto s).const_sub 1).eventually e] with z e
  simp [e, ← mul_assoc, ← mul_pow]

theorem exists_sparse (h : IsEntireOfOrderOne f) (ne : f ≠ 0) :
    ∃ w : ℂ → ℝ, Summable w ∧ ∀ ρ, 0 ≤ w ρ ∧ (analyticOrderNatAt f ρ ≠ 0 → (1 + ‖ρ‖)⁻¹ ^ 2 ≤ w ρ) := by
  obtain ⟨u, n⟩ := Function.ne_iff.1 ne
  refine ⟨_, (hadamard h n).summable.norm.mul_right ((1 + ‖u‖) ^ 2), fun ρ => ⟨by positivity, fun k => ?_⟩⟩
  have : 0 < ‖u - ρ‖ := norm_sub_pos_iff.2 fun e => n (e ▸ apply_eq_zero_of_analyticOrderNatAt_ne_zero k)
  grw [norm_div, Complex.norm_natCast, ← Nat.one_le_iff_ne_zero.2 k, norm_pow,
    show ‖u - ρ‖ ≤ (1 + ‖ρ‖) * (1 + ‖u‖) by nlinarith [norm_sub_le u ρ, norm_nonneg u, norm_nonneg ρ]]
  field_simp; simp

theorem residue_logDeriv (d : Differentiable ℂ f) (ne : f ≠ 0) (ρ) :
    MeromorphicAt (logDeriv f) ρ ∧ Tendsto (fun s => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ)) := by
  obtain ⟨B, a, v, e⟩ := GaussianFoundations.HeckeCharacters₂.logDeriv_local (d.analyticAt ρ) (order_ne_top d ne ρ)
  refine ⟨(d.analyticAt ρ).deriv.meromorphicAt.div (d.analyticAt ρ).meromorphicAt, v ▸ a.continuousAt.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [e, eventually_mem_nhdsWithin] with s e n
  rw [e, mul_div_cancel₀ _ (sub_ne_zero.2 n)]

theorem mem_divided {ε κ : ℂ} (b : logMul y ∈ mangoldt) (h : IsEntireOfOrderOne f) (k : IsEntireOfOrderOne g) (ne : g ≠ 0) (a : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ A s)
    (small : Tendsto (fun t : ℝ => deriv (deriv A) (2 + t * I)) atTop (𝓝 0)) (e : ∀ s : ℂ, σ < s.re → f s = g s * exp (LSeries y s + A s))
    (equation : ∀ s, f s * conj (g (1 - conj s)) = exp (ε + κ * s) * g s * conj (f (1 - conj s))) : logMul y ∈ divided := by
  have c {s : ℂ} := abscissa_lt (s := s) fun _ => summable_mangoldt b
  have c' {s : ℂ} (l) := abscissaOfAbsConv_logMul ▸ c (s := s) l
  replace e := agree_analytic (σ := 1) (fun s _ => h.1.analyticAt s)
    (fun s l => (k.1.analyticAt s).fun_mul ((LSeries_analyticOnNhd y s (c' l)).fun_add (a s (one_pos.trans l))).cexp') e
  have most : ∀ᵐ t : ℝ, g (2 + t * I) ≠ 0 := (((countable_iUnion fun n : ℕ => (finite_zeros k.1 ne n).countable).preimage
    (f := fun t : ℝ => 2 + t * I) fun _ _ => by simp).ae_notMem _).mono fun t n z => n (mem_iUnion.2 ⟨_, Nat.le_ceil _, z⟩)
  have ne' : f ≠ 0 := fun z => have ⟨t, n⟩ := most.exists; by simpa [z, n] using e (2 + t * I)
  have first (s : ℂ) (l : 1 < s.re) (n : g s ≠ 0) : logDeriv g s - logDeriv f s + deriv A s = LSeries (logMul y) s := by
    rw [logDeriv_apply, logDeriv_apply, (((k.1 s).hasDerivAt.fun_mul ((LSeries_hasDerivAt (c' l)).fun_add
      (a s (one_pos.trans l)).differentiableAt.hasDerivAt).cexp).congr_of_eventuallyEq ((eventually_re l).mono e)).deriv, e s l]
    field_simp; ring
  have F := residue_logDeriv h.1 ne'
  have G := residue_logDeriv k.1 ne
  refine ⟨fun ρ => analyticOrderNatAt g ρ - analyticOrderNatAt f ρ, b, fun ρ => ?_, ?_, ⟨fun s => logDeriv g s - logDeriv f s + deriv A s, fun s l => ?_,
    fun ρ p => ⟨((G ρ).1.sub (F ρ).1).add (a ρ p).deriv.meromorphicAt, ?_⟩⟩, _, small, most.mono fun t n => ?_⟩
  · have E : AnalyticAt ℂ (fun s => exp (ε + κ * s)) ρ := by fun_prop
    have := (analyticOrderAt_mul (h.1.analyticAt ρ) (analytic_mirror (k.1.analyticAt _))).symm.trans <|
      (congrArg (analyticOrderAt · ρ) (funext equation)).trans (analyticOrderAt_mul (E.mul (k.1.analyticAt ρ)) (analytic_mirror (h.1.analyticAt _)))
    rw [order_mirror k.1 ne, order_mirror h.1 ne', ← Pi.mul_def, analyticOrderAt_mul E (k.1.analyticAt ρ), E.analyticOrderAt_eq_zero.2 (exp_ne_zero _), zero_add,
      ← Nat.cast_analyticOrderNatAt (order_ne_top k.1 ne ρ), ← Nat.cast_analyticOrderNatAt (order_ne_top h.1 ne' ρ)] at this
    rw [sub_eq_sub_iff_add_eq_add, add_comm]; norm_cast at this ⊢
  · obtain ⟨w, sum, le⟩ := exists_sparse h ne'
    obtain ⟨w', sum', le'⟩ := exists_sparse k ne
    exact ⟨_, sum.add sum', fun ρ => sparse_add (le ρ) (le' ρ) (by simp +contextual)⟩
  · filter_upwards [(k.1.analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left (mt analyticOrderAt_eq_top.2 (order_ne_top k.1 ne s)),
      nhdsWithin_le_nhds (eventually_re l)] with s n l using first s l n
  · simpa [mul_add, mul_sub] using ((G ρ).2.sub (F ρ).2).add ((((continuous_sub_right ρ).tendsto ρ).mul (a ρ p).deriv.continuousAt).mono_left nhdsWithin_le_nhds)
  have l : 1 < (2 + t * I).re := by simp
  have n' : f (2 + t * I) ≠ 0 := by simpa [e _ l]
  have := (((GaussianFoundations.Zeros.Zeta.differentiableAt_logDeriv k.1 n).hasDerivAt.fun_sub (GaussianFoundations.Zeros.Zeta.differentiableAt_logDeriv h.1 n').hasDerivAt).fun_add
    (a _ (one_pos.trans l)).deriv.differentiableAt.hasDerivAt).unique <| (LSeries_hasDerivAt (c l)).congr_of_eventuallyEq <|
      ((eventually_re l).and (k.1.continuous.continuousAt.eventually_ne n)).mono fun s z => first s z.1 z.2
  convert (hadamard k n).sub (hadamard h n') using 1
  · simp only [sub_div]
  · linear_combination this

end SteinbergForms.Analysis

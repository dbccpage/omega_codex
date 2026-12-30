import Mathlib

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open Filter Topology MeasureTheory ComplexConjugate
open Complex (I exp)

variable {f g : ℂ → ℂ}

def Mostly (P : ℂ → Prop) : Prop := ∀ z, ∀ᶠ s in 𝓝[≠] z, P s

theorem line_injective (σ : ℂ) : Function.Injective fun t : ℝ => σ + t * I := fun a b h => by simpa using h

theorem tendsto_line (σ : ℂ) (t : ℝ) : Tendsto (fun t : ℝ => σ + t * I) (𝓝[≠] t) (𝓝[≠] (σ + t * I)) :=
  (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin fun _ h => (line_injective σ).ne h

theorem Mostly.ae {P : ℂ → Prop} (h : Mostly P) (σ : ℂ) : ∀ᵐ t : ℝ, P (σ + t * I) := by
  refine measure_null_of_locally_null _ fun t _ => ⟨{t}, ?_, by simp⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 ((tendsto_line σ t).eventually (h _)))] with u a b
  exact by_contra fun n => a (b n)

theorem ae_add {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a : ℝ) : ∀ᵐ t, P (a + t) := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae h

theorem frequently_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a : ℝ) : ∃ᶠ t in 𝓝[≠] a, P t :=
  frequently_nhdsWithin_iff.2 (mem_closure_iff_frequently.1 (volume.dense_of_ae (h.and (volume.ae_ne a)) a))

theorem mostly_or (h : Meromorphic f) : Mostly (f · = 0) ∨ Mostly (f · ≠ 0) := by
  refine or_iff_not_imp_left.2 fun n z => ?_
  obtain ⟨y, n⟩ := not_forall.1 n
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h z)).1 <|
    h.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (x := y) trivial trivial (mt meromorphicOrderAt_eq_top_iff.1 n)

theorem mostly_eq (a : Meromorphic f) (b : Meromorphic g) {σ : ℂ} (h : ∀ᵐ t : ℝ, f (σ + t * I) = g (σ + t * I)) : Mostly fun s => f s = g s := by
  obtain k | k := mostly_or (a.sub b)
  · simpa [sub_eq_zero] using k
  · obtain ⟨t, p, q⟩ := (h.and (k.ae σ)).exists
    simp [p] at q

theorem Mostly.eq (h : Mostly fun s => f s = g s) {z} (a : ContinuousAt f z) (b : ContinuousAt g z) : f z = g z :=
  tendsto_nhds_unique_of_eventuallyEq (a.mono_left nhdsWithin_le_nhds) (b.mono_left nhdsWithin_le_nhds) (h z)

theorem mostly_ne (h : Meromorphic f) {z} (c : ContinuousAt f z) (n : f z ≠ 0) : Mostly (f · ≠ 0) :=
  (mostly_or h).resolve_left fun k => n (k.eq c continuousAt_const)

def mirror (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (1 - conj s))

theorem mirror_line (σ t : ℝ) : mirror f (σ + t * I) = conj (f (1 - σ + t * I)) := by
  simp only [mirror, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf

theorem mirror_half (t : ℝ) : mirror f (1 / 2 + t * I) = conj (f (1 / 2 + t * I)) := by
  convert mirror_line (f := f) (1 / 2) t using 3 <;> norm_num

theorem analyticAt_mirror {s} (h : AnalyticAt ℂ f (1 - conj s)) : AnalyticAt ℂ (mirror f) s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  filter_upwards [(Continuous.tendsto (f := fun s => 1 - conj s) (by fun_prop) s).eventually h] with z d
  simpa [Function.comp_def] using! (d.comp (conj z) (f := (1 - ·)) (by fun_prop)).conj_conj

theorem meromorphic_mirror (h : Meromorphic f) : Meromorphic (mirror f) := fun s => by
  obtain ⟨n, a⟩ := h (1 - conj s)
  refine ⟨n, (analyticAt_const (v := (-1 : ℂ) ^ n).mul (analyticAt_mirror a)).congr (.of_forall fun z => ?_)⟩
  simp [mirror, ← mul_assoc, ← mul_pow]

theorem meromorphic_of_entire (h : Differentiable ℂ f) : Meromorphic f := fun s => (h.analyticAt s).meromorphicAt

theorem meromorphic_add (h : Meromorphic f) (a : ℂ) : Meromorphic fun s => f (s + a) := fun s =>
  (h _).comp_analyticAt (g := (· + a)) (by fun_prop)

structure HasRate (h : ℝ → ℂ) (m : ℝ) (r : ℝ → ℝ) : Prop where
  continuous : Continuous r
  out : ∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (r t) t) ∧ ∀ᵐ t, h t = exp (m - φ t * I)

namespace HasRate

variable {h k : ℝ → ℂ} {m n : ℝ} {r q : ℝ → ℝ}

theorem congr (a : HasRate h m r) (e : ∀ᵐ t, h t = k t) : HasRate k m r :=
  ⟨a.1, a.2.imp fun _ b => ⟨b.1, EventuallyEq.trans (.symm e) b.2⟩⟩

theorem mul (a : HasRate h m r) (b : HasRate k n q) : HasRate (fun t => h t * k t) (m + n) fun t => r t + q t := by
  obtain ⟨c, φ, d, e⟩ := a
  obtain ⟨c', ψ, d', e'⟩ := b
  refine ⟨c.add c', _, fun t => (d t).add (d' t), ?_⟩
  filter_upwards [e, e'] with t e e'
  rw [e, e', ← Complex.exp_add]; congr 1; simp; ring

theorem hasRate_const_mul_exp {c : ℂ} (n : c ≠ 0) (k : ℝ) : HasRate (fun t => c * exp (-(k * t * I))) (Real.log ‖c‖) fun _ => k := by
  refine ⟨continuous_const, fun t => k * t - c.arg, fun t => by simpa using ((hasDerivAt_id t).const_mul k).sub_const c.arg, .of_forall fun t => ?_⟩
  conv_lhs => rw [← Complex.exp_log n, ← Complex.exp_add, Complex.log]
  congr 1; push_cast; ring

theorem prod {ι : Type} (s : Finset ι) {h : ι → ℝ → ℂ} {m r} (a : ∀ i ∈ s, HasRate (h i) (m i) (r i)) :
    HasRate (fun t => ∏ i ∈ s, h i t) (∑ i ∈ s, (m : ι → ℝ) i) fun t => ∑ i ∈ s, (r : ι → ℝ → ℝ) i t := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasRate_const_mul_exp one_ne_zero 0
  | cons i s _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (a i (by simp)).mul (ih fun j k => a j (by simp [k]))

theorem add (a : HasRate h m r) (u : ℝ) : HasRate (fun t => h (u + t)) m fun t => r (u + t) := by
  obtain ⟨c, φ, d, e⟩ := a
  exact ⟨by fun_prop, fun t => φ (u + t), fun t => (d _).comp_const_add u t, ae_add e u⟩

theorem norm (a : HasRate h m r) : ∀ᵐ t, ‖h t‖ = Real.exp m := by
  obtain ⟨-, φ, -, e⟩ := a
  exact e.mono fun t e => by simp [e, Complex.norm_exp]

theorem eq_deriv (a : HasRate h m r) {t} {z : ℂ} (c : ∀ᶠ u in 𝓝 t, ContinuousAt h u) (b : HasDerivAt h z t) : z / h t = -(r t * I) := by
  obtain ⟨-, φ, d, e⟩ := a
  have d (t) := (((d t).ofReal_comp.mul_const I).const_sub (m : ℂ)).cexp
  have e : h =ᶠ[𝓝 t] fun t => exp (m - φ t * I) := c.mono fun u c =>
    tendsto_nhds_unique_of_frequently_eq c (d u).continuousAt ((frequently_of_ae e u).filter_mono nhdsWithin_le_nhds)
  rw [b.unique ((d t).congr_of_eventuallyEq e), e.eq_of_nhds, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem unique (a : HasRate h m r) (b : HasRate h n q) : m = n ∧ r = q := by
  obtain ⟨t, x, y⟩ := (a.norm.and b.norm).exists
  obtain ⟨φ, d, e⟩ := a.out
  have d (t) := (((d t).ofReal_comp.mul_const I).const_sub (m : ℂ)).cexp
  refine ⟨Real.exp_injective (x.symm.trans y), funext fun t => ?_⟩
  have c := Eventually.of_forall (f := 𝓝 t) fun u => (d u).continuousAt
  simpa using ((a.congr e).eq_deriv c (d t)).symm.trans ((b.congr e).eq_deriv c (d t))

theorem of_deriv (d : ∀ t, HasDerivAt h (k t) t) (c : Continuous k) (e : ∀ᵐ t, ‖h t‖ = Real.exp m) : ∃ r, HasRate h m r := by
  have b : Continuous h := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have e (t) : ‖h t‖ = Real.exp m := congrFun (volume.eq_of_ae_eq e b.norm continuous_const) t
  have n (t) : h t ≠ 0 := norm_ne_zero_iff.1 (by simp [e])
  have c := c.div₀ b n
  let l (t) := Complex.log (h 0) + ∫ u in 0..t, k u / h u
  have D (t) : HasDerivAt l (k t / h t) t := (c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have z (t) : HasDerivAt (fun t => exp (l t) / h t) 0 t := ((D t).cexp.div (d t) (n t)).congr_deriv (by simp [mul_assoc, n])
  have p (t) : exp (l t) = h t := (div_eq_one_iff_eq (n t)).1 <|
    (is_const_of_deriv_eq_zero (fun t => (z t).differentiableAt) (fun t => (z t).deriv) t 0).trans (by simp [l, Complex.exp_log, n])
  refine ⟨fun t => -(k t / h t).im, (Complex.continuous_im.comp c).neg, fun t => -(l t).im,
    fun t => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (D t)).neg, .of_forall fun t => ?_⟩
  have e := e t
  rw [← p, Complex.norm_exp, Real.exp_eq_exp] at e
  simp [← p, ← e]

end HasRate

theorem hasDerivAt_line {σ : ℂ} {t : ℝ} (a : AnalyticAt ℂ f (σ + t * I)) : HasDerivAt (fun t : ℝ => f (σ + t * I)) (deriv f (σ + t * I) * I) t :=
  (a.differentiableAt.hasDerivAt.comp (t : ℂ) ((hasDerivAt_mul_const I).const_add σ)).comp_ofReal

theorem exists_rate (a : Meromorphic f) {σ : ℂ} {m} (e : ∀ᵐ t : ℝ, ‖f (σ + t * I)‖ = Real.exp m) : ∃ r, HasRate (fun t => f (σ + t * I)) m r := by
  let g := toMeromorphicNFOn f .univ
  have b : Mostly fun s => g s = f s := fun z => a.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
  have e : ∀ᵐ t : ℝ, ‖g (σ + t * I)‖ = Real.exp m := by filter_upwards [e, b.ae σ] with t e b; rwa [b]
  have A (t : ℝ) : AnalyticAt ℂ g (σ + t * I) :=
    (meromorphicNFOn_toMeromorphicNFOn f .univ trivial).meromorphicOrderAt_nonneg_iff_analyticAt.1 <| not_lt.1 fun n => by
      obtain ⟨u, p, q⟩ := ((frequently_of_ae e t).and_eventually ((tendsto_norm_cobounded_atTop.comp
        ((tendsto_cobounded_of_meromorphicOrderAt_neg n).comp (tendsto_line σ t))).eventually_gt_atTop (Real.exp m))).exists
      exact q.ne' p
  refine (HasRate.of_deriv (fun t => hasDerivAt_line (A t)) (continuous_iff_continuousAt.2 fun t => ?_) e).imp fun r k => k.congr (b.ae σ)
  exact ((A t).deriv.continuousAt.comp (f := fun t : ℝ => σ + t * I) (by fun_prop)).mul_const I

theorem HasRate.logDeriv_eq {σ : ℂ} {m r} {t : ℝ} (h : HasRate (fun t => f (σ + t * I)) m r) (a : AnalyticAt ℂ f (σ + t * I)) :
    logDeriv f (σ + t * I) = -r t := by
  have c : Continuous fun t : ℝ => σ + t * I := by fun_prop
  have := h.eq_deriv (((c.tendsto t).eventually a.eventually_analyticAt).mono fun u a => a.continuousAt.comp (x := u) c.continuousAt) (hasDerivAt_line a)
  rw [logDeriv_apply]
  exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination this)

end SteinbergRankThree.Analysis.Standard

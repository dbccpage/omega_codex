import Mathlib

noncomputable section
namespace Automorphic.Rankin
open Filter Topology Set
open Complex (I)
variable {A : ℝ} {f g : ℂ → ℂ} {s : ℂ} {U : Set ℂ}

def strip (A : ℝ) : Set ℂ := {s | |s.re - 4| < A}

theorem isOpen_strip (A) : IsOpen (strip A) := isOpen_lt (by fun_prop) continuous_const
theorem convex_strip (A) : Convex ℝ (strip A) := (convex_ball (4 : ℝ) A).linear_preimage Complex.reLm
theorem four_mem_strip (h : s ∈ strip A) : 4 ∈ strip A := by simpa [strip] using (abs_nonneg _).trans_lt h

theorem eqOn_of_line (o : IsOpen U) (c : Convex ℝ U) (m : 4 ∈ U) (p : DifferentiableOn ℂ f U) (q : DifferentiableOn ℂ g U)
    (h : ∀ s : ℂ, s.re = 4 → f s = g s) : EqOn f g U := by
  have : Tendsto (fun t : ℝ => 4 + t * I) (𝓝[≠] 0) (𝓝[≠] 4) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).inf (by simp)
  exact (p.analyticOnNhd o).eqOn_of_preconnected_of_frequently_eq (q.analyticOnNhd o) c.isPreconnected m
    (this.frequently (.of_forall fun t => h _ (by simp)))

theorem three_lines {a x τ : ℝ} (d : Differentiable ℂ f) (p : 0 < a) (n : 0 ≤ x) (b : ∀ s : ℂ, |s.re - 4| ≤ A + 1 → ‖f s‖ ≤ a * (1 + |s.im - τ|) ^ 2)
    (l : ∀ s : ℂ, s.re = 4 → ‖f s‖ ≤ Real.exp (-(A + 1) * x) * a * (1 + |s.im - τ|) ^ 2) (h : |s.re - 4| ≤ A) :
    ‖f s‖ ≤ Real.exp (-x) * (a * (Real.exp (1 + (2 * A + 1) ^ 2) * (1 + |s.im - τ|) ^ 2)) := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans h
  obtain ⟨e, e₁, e₂⟩ : ∃ e : ℝ, |e| = A + 1 ∧ (s.re - 4) / e = |s.re - 4| / (A + 1) := by
    obtain k | k := abs_choice (s.re - 4)
    · exact ⟨A + 1, abs_of_pos (by positivity), by rw [k]⟩
    · exact ⟨-(A + 1), by rw [abs_neg, abs_of_pos (by positivity)], by rw [k, div_neg, neg_div]⟩
  have e0 : (e : ℂ) ≠ 0 := mod_cast abs_pos.1 (by linarith)
  have key (z : ℂ) (c : ℝ) (p : 0 ≤ c) (r : |z.re - 4| ≤ A + 1) (b : ‖f z‖ ≤ c * (1 + |z.im - τ|) ^ 2) :
      ‖f z * Complex.exp ((z - s) ^ 2)‖ ≤ c * (Real.exp (1 + (2 * A + 1) ^ 2) * (1 + |s.im - τ|) ^ 2) := by
    have : 1 + |z.im - τ| ≤ Real.exp |z.im - s.im| * (1 + |s.im - τ|) := by
      grw [← Real.add_one_le_exp, abs_sub_le z.im s.im τ]; nlinarith [abs_nonneg (z.im - s.im), abs_nonneg (s.im - τ)]
    grw [norm_mul, b, this, Complex.norm_exp, mul_assoc, mul_pow, mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr _ * (Real.exp ?_ * _)
    have : (z.re - s.re) ^ 2 ≤ (2 * A + 1) ^ 2 := sq_le_sq' (by grind) (by grind)
    simp only [sq (z - s), Complex.mul_re, Complex.sub_re, Complex.sub_im]; push_cast
    nlinarith [sq_abs (z.im - s.im), sq_nonneg (|z.im - s.im| - 1)]
  have mem (z : ℂ) (m : z.re ∈ Icc (0 : ℝ) 1) : |(4 + e * z).re - 4| ≤ A + 1 := by
    simpa [e₁, abs_of_nonneg m.1] using mul_le_of_le_one_right (by positivity) m.2
  have all (z m) := key _ a p.le (mem z m) (b _ (mem z m))
  have re : ((s - 4) / e).re = |s.re - 4| / (A + 1) := by simpa
  have := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (fun z => f (4 + e * z) * Complex.exp ((4 + e * z - s) ^ 2))
    (z := (s - 4) / e) ⟨by rw [re]; positivity, re.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩
    (Differentiable.diffContOnCl (by fun_prop)) ⟨_, forall_mem_image.2 all⟩
    (fun z (m : z.re = 0) => key _ _ (by positivity) (mem z (by simp [m])) (l _ (by simp [m]))) fun z (m : z.re = 1) => all z (by simp [m])
  rw [mul_div_cancel₀ _ e0, add_sub_cancel, sub_self, zero_pow two_ne_zero, Complex.exp_zero, mul_one, mul_assoc,
    Real.mul_rpow (by positivity) (by positivity), mul_assoc, ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one, ← Real.exp_mul, re] at this
  grw [this]
  gcongr Real.exp ?_ * _
  field_simp
  nlinarith

theorem exists_limit (p : 0 < A) {c : ℝ} (n : 0 ≤ c) : ∃ (N : ℕ) (K : ℝ), ∀ (E : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (τ a : ℝ), 0 < a → (∀ j, Differentiable ℂ (E j)) →
    (∀ j (s : ℂ), |s.re - 4| ≤ A + 1 → ‖E j s‖ ≤ a * Real.exp (c * j) * (1 + |s.im - τ|) ^ 2) →
    (∀ j (s : ℂ), s.re = 4 → ‖E j s - g s‖ ≤ a * Real.exp (-N * j) * (1 + |s.im - τ|) ^ 2) →
    ∃ L, TendstoLocallyUniformlyOn E L atTop (strip A) ∧ (∀ s : ℂ, s.re = 4 → L s = g s) ∧ ∀ s ∈ strip A, ‖L s‖ ≤ K * a * (1 + |s.im - τ|) ^ 2 := by
  obtain ⟨N, le⟩ := exists_nat_ge ((A + 1) * (c + 1))
  let u (j : ℕ) := Real.exp (-j) * (2 * c.exp * Real.exp (1 + (2 * A + 1) ^ 2))
  have sum : Summable u := Real.summable_exp_neg_nat.mul_right _
  refine ⟨N, 1 + ∑' j, u j, fun E g τ a pos d b l => ?_⟩
  have step (j) (s) (m : s ∈ strip A) : ‖E (j + 1) s - E j s‖ ≤ u j * (a * (1 + |s.im - τ|) ^ 2) := by
    refine (three_lines (A := A) (τ := τ) (a := 2 * a * Real.exp (c * (j + 1))) (x := (c + 1) * j) ((d (j + 1)).fun_sub (d j)) (by positivity)
      (by positivity) (fun s h => ?_) (fun s h => ?_) (le_of_lt m)).trans_eq ?_
    · grw [norm_sub_le, b _ s h, b j s h, show Real.exp (c * j) ≤ Real.exp (c * (j + 1)) by gcongr; simp]
      push_cast; linarith
    · have (i : ℕ) (h : j ≤ i) : Real.exp (-N * i) ≤ Real.exp (-(A + 1) * ((c + 1) * j)) := by
        simp only [neg_mul, ← mul_assoc]; gcongr
      grw [← sub_sub_sub_cancel_right _ _ (g s), norm_sub_le, l _ s h, l j s h, this j le_rfl, this (j + 1) j.le_succ,
        ← Real.one_le_exp (x := c * (j + 1)) (by positivity)]
      linarith
    · simp only [u, add_mul, mul_add, Real.exp_add, Real.exp_neg, one_mul, mul_one]; field_simp
  have lim : TendstoLocallyUniformlyOn E (fun s => E 0 s + ∑' j, (E (j + 1) s - E j s)) atTop (strip A) := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_strip A)).2 fun K sub c => ?_
    obtain ⟨M, h⟩ := c.bddAbove_image (f := fun s : ℂ => a * (1 + |s.im - τ|) ^ 2) (by fun_prop)
    have := tendstoUniformlyOn_tsum_nat (sum.mul_right M) (s := K) fun j s m =>
      (step j s (sub m)).trans (mul_le_mul_of_nonneg_left (h ⟨s, m, rfl⟩) (by positivity))
    rw [Metric.tendstoUniformlyOn_iff] at this ⊢
    refine fun ε p => (this ε p).mono fun j h s m => (h s m).trans_eq' ?_
    rw [Finset.sum_range_sub (E · s), ← dist_add_left (E 0 s), add_sub_cancel]
  refine ⟨_, lim, fun s h => tendsto_nhds_unique (lim.tendsto_at (a := s) (by simpa [strip, h])) ?_, fun s m => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (l · s h) ?_)
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_neg_of_pos (le.trans_lt' (by positivity))))).const_mul a).mul_const ((1 + |s.im - τ|) ^ 2)
  · grw [norm_add_le, b 0 s ((le_of_lt m).trans (by simp)), tsum_of_norm_bounded (sum.hasSum.mul_right _) (step · s m)]
    simp [add_mul, mul_assoc]

theorem exists_entire (h : ∀ s₀, ∃ (A : ℝ) (T L : ℂ → ℂ), s₀ ∈ strip A ∧ Differentiable ℂ T ∧ DifferentiableOn ℂ L (strip A) ∧ T s₀ ≠ 0 ∧
    ∀ s : ℂ, s.re = 4 → L s = T s * g s) : ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ s : ℂ, s.re = 4 → R s = g s := by
  choose A T L m t l n e using h
  refine ⟨fun s => L s s / T s s, fun s => ?_, fun s r => by simp [e s s r, n]⟩
  have o := (isOpen_strip _).mem_nhds (m s)
  refine (((l s).differentiableAt o).div (t s s) (n s)).congr_of_eventuallyEq ?_
  filter_upwards [o, (t s s).continuousAt.eventually_ne (n s)] with z p q
  refine (div_eq_div_iff (n z) q).2 (eqOn_of_line ((isOpen_strip _).inter (isOpen_strip _)) ((convex_strip _).inter (convex_strip _))
    ⟨four_mem_strip (m z), four_mem_strip p⟩ (((l z).mono inter_subset_left).fun_mul (t s).differentiableOn)
    (((l s).mono inter_subset_right).fun_mul (t z).differentiableOn) (fun x r => ?_) ⟨m z, p⟩)
  rw [e _ x r, e _ x r]; ring

def DvdAt (f g : ℂ → ℂ) (s : ℂ) : Prop := ∃ k, AnalyticAt ℂ k s ∧ ∀ᶠ z in 𝓝 s, g z = k z * f z

theorem isolated (d : Differentiable ℂ f) (n : f ≠ 0) (s) : ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 := not_frequently.1 fun h =>
  n (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => d.analyticAt z) analyticOnNhd_const h)

theorem DvdAt.limit {E : ℕ → ℂ → ℂ} (d : Differentiable ℂ f) (n : f ≠ 0) (e : ∀ j, Differentiable ℂ (E j)) (o : IsOpen U) (m : s ∈ U)
    (t : TendstoLocallyUniformlyOn E g atTop U) (h : ∀ j, DvdAt f (E j) s) : DvdAt f g s := by
  obtain ⟨n, u, a, z, eq⟩ := (d.analyticAt s).exists_eventuallyEq_pow_smul_nonzero_iff.2 ((isolated d n s).frequently.filter_mono nhdsWithin_le_nhds
    |> fun p q => p (q.mono fun _ => not_not.2))
  have lim (i) : TendstoLocallyUniformlyOn (fun j => iteratedDeriv i (E j)) (iteratedDeriv i g) atTop U := by
    induction i with
    | zero => simpa
    | succ i h =>
      simp only [iteratedDeriv_succ]
      exact h.deriv (.of_forall fun j => ((e j).contDiff.differentiable_iteratedDeriv' i).differentiableOn) o
  have b := (t.differentiableOn (.of_forall fun j => (e j).differentiableOn) o).analyticAt (o.mem_nhds m)
  obtain ⟨k, c, ek⟩ := (natCast_le_analyticOrderAt (n := n) b).1 ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero b).2 fun i l =>
    tendsto_nhds_unique ((lim i).tendsto_at m) (tendsto_const_nhds.congr fun j => by
      obtain ⟨k, c, ek⟩ := h j
      refine ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((e j).analyticAt s)).1
        ((natCast_le_analyticOrderAt ((e j).analyticAt s)).2 ⟨_, c.fun_mul a, ?_⟩) i l).symm
      filter_upwards [eq, ek] with z p q using by rw [q, p, mul_smul_comm]))
  refine ⟨_, c.fun_div a z, ?_⟩
  filter_upwards [eq, ek, a.continuousAt.eventually_ne z] with z p q r
  simp only [p, q, smul_eq_mul]; field_simp

theorem DvdAt.glue (d : Differentiable ℂ f) (n : f ≠ 0) (h : ∀ s ∈ U, DvdAt f g s) : ∃ γ, DifferentiableOn ℂ γ U ∧ ∀ s ∈ U, g s = γ s * f s := by
  let γ (s) := limUnder (𝓝[≠] s) fun z => g z / f z
  suffices ∀ s ∈ U, DifferentiableAt ℂ γ s ∧ g s = γ s * f s from ⟨γ, fun s m => (this s m).1.differentiableWithinAt, fun s m => (this s m).2⟩
  intro s m
  obtain ⟨k, a, e⟩ := h s m
  have : γ =ᶠ[𝓝 s] k := by
    filter_upwards [a.eventually_analyticAt, e.eventually_nhds] with z a e
    refine ((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_).limUnder_eq
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, isolated d n z] with x p q using by simp [p, q]
  exact ⟨a.differentiableAt.congr_of_eventuallyEq this, this.eq_of_nhds ▸ e.self_of_nhds⟩

end Automorphic.Rankin

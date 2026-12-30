import Gln.GaussianModel.RankTwo.Automorphic.Twists.LindelofBound
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.Bound
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.FourierTransform

noncomputable section
namespace AutomorphicGLn
open Complex Filter Topology Set MeasureTheory ComplexConjugate GaussianFoundations.Zeros.LFun
open Statement (TwistFunctionalEquation phase)

namespace Input.Continuation
variable {φ a : ℝ → ℂ} {b : ℕ → ℂ} {p : ℕ} {d : ℝ} {s : ℂ} {Ξ g : ℂ → ℂ}

theorem hasSum_deriv_loc (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) (hs : 0 < s.re) :
    HasSum (fun j : ℕ+ => -log p * (b j * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))) (deriv (loc b p) s) := by
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne_zero
  refine (hasSum_deriv_of_summable_norm (summable_powers hp (half_pos hs) d)
    (fun j => (DifferentiableOn.const_cpow (by fun_prop) (.inl h0)).const_mul _) (isOpen_re (s.re / 2))
    (fun j z hz => norm_term_le hp hb (le_of_lt hz) j) (half_lt_self hs)).congr_fun fun j => ?_
  rw [((((hasDerivAt_id' s).const_mul _).const_cpow (.inl h0)).const_mul _).deriv]
  field_simp

theorem pairs_loc (h : IsTest φ) (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) (zero : ∀ j : ℕ, φ (j * Real.log p) = 0) :
    Pairs φ (fun t => deriv (loc b p) (1 / 2 + t * I)) 0 := by
  let : MeasurableSpace ℕ+ := ⊤
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne_zero
  have := h.integral (μ := .count) (r := fun _ => 0)
    (K := fun t (j : ℕ+) => -log p * (b j * (p : ℂ) ^ (-((j : ℕ) : ℂ) * (1 / 2 + t * I))))
    (measurable_from_prod_countable_left fun j => by dsimp only; fun_prop)
    (integrable_count_iff.2 ((summable_powers hp one_half_pos d).mul_left ‖-log (p : ℂ)‖).norm)
    (.of_forall fun j => ⟨fun t => ?_, ?_⟩)
  · convert this using 2 with t
    · have H := hasSum_deriv_loc hp hb (s := 1 / 2 + t * I) (by simp)
      rw [integral_countable (integrable_count_iff.2 H.summable.norm), ← H.tsum_eq]; simp
    · simp
  · have := norm_mul_le_of_le (le_refl ‖-log (p : ℂ)‖)
      (norm_mul_le_of_le (hb j j.2) (norm_power_le (δ := 1 / 2) (s := 1 / 2 + t * I) hp (by simp) j))
    exact this.trans (le_mul_of_one_le_left ((norm_nonneg _).trans this) (by simp))
  · convert h.pairs_const_add_mul_exp 0 (-log p * b j * exp (-(j : ℕ) * log p / 2)) (y := (j : ℕ) * Real.log p) (by positivity) using 2 with t
    · simp only [cpow_def_of_ne_zero h0, zero_add, mul_assoc, ← exp_add]; push_cast; ring_nf
    · simp [zero]

theorem pairs_arch (h : IsTest φ) (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (zero : ∀ x ≤ 1 / 2, φ x = 0) :
    ∃ r, Pairs φ (fun t => arch k1 a (1 / 2 + t * I)) r ∧ ‖r‖ ≤ 3 * d * ∫ x, ‖φ x‖ := by
  have hd := (norm_nonneg _).trans (ha 0)
  refine ⟨_, h.integral (K := fun t ξ => a ξ * k1 (1 / 2 + t * I) ξ) (r := fun ξ => -a ξ * (k2 (1 / 2) ξ / ξ) * φ ξ)
    (by unfold k1; fun_prop) (((dom_k1.integrable (s := 1 / 2) (by simp)).norm.fun_add
      (dom_k2.integrable (s := 1 / 2) (by simp)).norm).const_mul d)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ⟨fun t => ?_, ?_⟩), ?_⟩
  · have := (convex_halfSpace_re_ge (1 / 2 : ℂ).re).norm_image_sub_le_of_norm_hasDerivWithin_le (x := 1 / 2) (y := 1 / 2 + t * I)
      (s := {s : ℂ | (1 / 2 : ℂ).re ≤ s.re})
      (fun s _ => (hasDerivAt_k1 ξ s).hasDerivWithinAt) (fun s hs => norm_k2_mono hξ hs) (by simp) (by simp)
    rw [show ‖1 / 2 + t * I - 1 / 2‖ = |t| by simp] at this
    rw [mul_left_comm]
    refine norm_mul_le_of_le (ha ξ) ?_
    nlinarith [(norm_sub_norm_le _ _).trans this, abs_nonneg t, norm_nonneg (k1 (1 / 2) ξ), norm_nonneg (k2 (1 / 2) ξ)]
  · convert h.pairs_const_add_mul_exp (a ξ * exp (-ξ) / (1 - exp (-2 * ξ))) (-a ξ * (k2 (1 / 2) ξ / ξ)) hξ.le using 2 with t
    rw [k1, k2, mul_div_assoc (ξ : ℂ), mul_div_cancel_left₀ _ (mod_cast hξ.ne'),
      show -(1 / 2 + t * I) * ξ = -(1 / 2) * ξ + -(t * ξ * I) by ring, exp_add]
    ring
  · have i := (h.smooth.continuous.integrable_of_hasCompactSupport h.compact (μ := volume)).norm.const_mul (3 * d)
    rw [← integral_const_mul]
    refine (norm_integral_le_of_norm_le i.restrict (.of_forall fun ξ => ?_)).trans
      (setIntegral_le_integral i (.of_forall fun _ => by positivity))
    rcases le_or_gt ξ (1 / 2) with l | l
    · simp [zero ξ l]
    have hξ : 0 < ξ := by linarith
    rw [mul_comm 3]
    refine norm_mul_le_of_le (norm_mul_le_of_le (by simpa using ha ξ) ?_) le_rfl
    grw [norm_div, norm_k2_le (δ := 0) hξ (by simp), Complex.norm_of_nonneg hξ.le, div_le_iff₀ hξ]
    simp; linarith

theorem order_le (hΞ : Differentiable ℂ Ξ) (symm : ∀ s, conj (Ξ (1 - conj s)) = Ξ s) (s : ℂ) :
    analyticOrderAt Ξ (1 - conj s) ≤ analyticOrderAt Ξ s := by
  refine ENat.forall_natCast_le_iff_le.1 fun k hk => ?_
  rw [natCast_le_analyticOrderAt (hΞ.analyticAt _)] at hk ⊢
  obtain ⟨g, hg, e⟩ := hk
  have c : Tendsto (fun z : ℂ => 1 - conj z) (𝓝 s) (𝓝 (1 - conj s)) := Continuous.tendsto (by fun_prop) s
  refine ⟨fun z => (-1) ^ k * conj (g (1 - conj z)), analyticAt_const.mul ?_, (c.eventually e).mono fun z hz => ?_⟩
  · refine analyticAt_iff_eventually_differentiableAt.2 ((c.eventually hg.eventually_analyticAt).mono fun z hz => ?_)
    simpa [Function.comp_def] using (hz.differentiableAt.hasDerivAt.comp_const_sub 1 (conj z)).conj_conj.differentiableAt
  · rw [← symm, hz]; simp [← mul_assoc, ← mul_pow]

theorem re_logDeriv (hΞ : Differentiable ℂ Ξ) (symm : ∀ s, conj (Ξ (1 - conj s)) = Ξ s) (hs : 1 - conj s = s) :
    (logDeriv Ξ s).re = 0 := by
  have h := ((hΞ _).hasDerivAt.comp_const_sub 1 (conj s)).conj_conj
  simp only [Function.comp_def, symm, conj_conj, hs] at h
  have : conj (logDeriv Ξ s) = -logDeriv Ξ s := by
    conv_rhs => rw [logDeriv_apply, h.deriv, ← symm s, hs]
    simp [logDeriv_apply, neg_div]
  linarith [congrArg re this, conj_re (logDeriv Ξ s), neg_re (logDeriv Ξ s)]

theorem ae_ne_zero (hΞ : Differentiable ℂ Ξ) (ne : Ξ s ≠ 0) : ∀ᵐ t : ℝ, Ξ (1 / 2 + t * I) ≠ 0 := by
  have h := AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hΞ.analyticAt z) ne
  have c := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (mem_codiscrete'.1 h).2
  simpa using (c.preimage (f := fun t : ℝ => 1 / 2 + t * I) fun _ _ e => by simpa using e).ae_notMem volume

theorem phase_eq (hΞ : Differentiable ℂ Ξ) (symm : ∀ s, conj (Ξ (1 - conj s)) = Ξ s) {t : ℝ} {g' : ℂ}
    (hg : HasDerivAt g g' (1 / 2 + t * I)) (ne : Ξ (1 / 2 + t * I) ≠ 0) :
    phase (fun s => Ξ s * exp (g s)) t = g' + conj g' := by
  rw [phase, logDeriv_apply, ((hΞ _).hasDerivAt.fun_mul hg.cexp).deriv, ← div_add_div _ _ ne (exp_ne_zero _), add_re,
    ← logDeriv_apply, re_logDeriv hΞ symm (by simp [map_ofNat]; ring), add_conj]
  simp

end Input.Continuation

open Input.Continuation Automorphic in
theorem exists_continuation (d : ℕ) (bad : Finset ℕ) : ∃ c : ℝ, ∀ {a r Λ} (u : ℕ → ℕ → ℂ), Completed a r 0 Λ → (∀ ξ, ‖a ξ‖ ≤ d) →
    (∀ p, p.Prime → ∀ j, 0 < j → ‖u p j‖ ≤ d ∧ (p ∉ bad → a (j * Real.log p) = u p j)) → ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → L s = exp (∑' p : Nat.Primes, loc (u p) p s)) ∧ AnalyticOnNhd ℂ L {s | 0 < s.re} ∧
      (∀ s : ℂ, 1 / 4 ≤ s.re → ‖L s‖ ≤ c * Real.exp (6 * |r|) * (1 + |s.im|) ^ (600 * d)) ∧ TwistFunctionalEquation (1 / 4) (3 * d) bad L := by
  obtain ⟨P, hP⟩ : ∃ P : Finset Nat.Primes, ∀ p, p ∈ P ↔ (p : ℕ) ∈ bad := ⟨bad.subtype _, fun _ => Finset.mem_subtype⟩
  obtain ⟨c, _, hc⟩ := Twists.convexity d
  refine ⟨Real.exp (∑ p ∈ P, ∑' j : ℕ+, (d + d) * (((p : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) ^ (j : ℕ)) * c, fun {a B Λ} u h ha hu => ?_⟩
  have hm := h.measurable
  obtain ⟨ε, one, fe⟩ := h.symm
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff _).1 one
  let A := -θ / 2 * I
  let b (p j : ℕ) := u p j - a (j * Real.log p)
  have hb (p : Nat.Primes) (j) (hj : 0 < j) : ‖b p j‖ ≤ d + d := norm_sub_le_of_le (hu p p.2 j hj).1 (ha _)
  let Ξ s := Λ s * exp A
  let R s := ∑ p ∈ P, loc (b p) p s - (arch k0 a s + B * s + A)
  have hΞ : Differentiable ℂ Ξ := h.entire.mul_const _
  have symm (s) : conj (Ξ (1 - conj s)) = Ξ s := by
    simp only [Ξ, map_mul, fe s, ← exp_conj, mul_comm (exp (θ * I)), mul_assoc, ← exp_add]
    congr 2; simp [A, map_ofNat]; ring
  have e s : Ξ s * exp (R s) = exp (∑ p ∈ P, loc (b p) p s) * Twists.finite a B Λ s := by
    simp only [Ξ, R, Twists.finite, exp_sub, exp_add]; field_simp
  have hg {s : ℂ} (hs : 0 < s.re) :
      HasDerivAt R (∑ p ∈ P, deriv (loc (b p) p) s - (arch k1 a s + B * 1)) s :=
    .fun_sub (.fun_sum fun p _ => (differentiableOn_loc p.2 (hb p)).hasDerivAt ((isOpen_re 0).mem_nhds hs))
      (((hasDerivAt_archimedean_k0 hm ha hs).fun_add ((hasDerivAt_id' s).const_mul (B : ℂ))).add_const A)
  have hU : AnalyticOnNhd ℂ (fun s => exp (R s)) {s | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hg hs).cexp.differentiableAt.differentiableWithinAt) (isOpen_re 0)
  refine ⟨fun s => Ξ s * exp (R s), fun s hs => ?_, fun s hs => (hΞ.analyticAt s).mul (hU s hs), fun s hs => ?_, fun s hs => ?_, fun φ h₁ h₂ h₃ => ?_⟩
  · have out (p) (hp : p ∉ P) : loc (b p) p s = 0 := (tsum_congr fun j : ℕ+ => by
      simp [b, (hu p p.2 j j.2).2 (mt (hP p).2 hp)]).trans tsum_zero
    have add (p : Nat.Primes) : loc (u p) p s = loc (fun j => a (j * Real.log p)) p s + loc (b p) p s := by
      rw [loc, loc, loc, ← Summable.tsum_add
        ((summable_powers p.2 one_pos d).of_norm_bounded (norm_term_le (b := fun j => a (j * Real.log p)) p.2 (fun _ _ => ha _) hs.le))
        ((summable_powers p.2 one_pos _).of_norm_bounded (norm_term_le p.2 (hb p) hs.le))]
      exact tsum_congr fun j => by ring
    simp only [add, ((hasSum_loc ha hs).add (hasSum_sum_of_ne_finset_zero out)).tsum_eq, e, Twists.finite_eq h hs, ← exp_add]
    ring_nf
  · simp only [e, mul_assoc (Real.exp (∑ p ∈ P, _))]
    exact norm_mul_le_of_le ((norm_exp_le_exp_norm _).trans <| Real.exp_monotone <| norm_sum_le_of_le _ fun p _ =>
      tsum_of_norm_bounded (summable_powers p.2 (by norm_num) _).hasSum (norm_term_le p.2 (hb p) hs)) (hc h ha s hs)
  · have o {s : ℂ} (hs : 0 < s.re) : analyticOrderAt (fun s => Ξ s * exp (R s)) s = analyticOrderAt Ξ s :=
      (analyticOrderAt_mul (hΞ.analyticAt s) (hU s hs)).trans
        (by rw [(hU s hs).analyticOrderAt_eq_zero.2 (exp_ne_zero _), add_zero])
    obtain ⟨l, r⟩ := abs_lt.1 hs
    rw [o (by simp; linarith), o (by linarith)]
    exact (order_le hΞ symm s).antisymm (by simpa using order_le hΞ symm (1 - conj s))
  · have zero (x : ℝ) (hx : x ≤ 1 / 2) : φ x = 0 := image_eq_zero_of_notMem_tsupport fun m => (h₃ x m).1.not_ge hx
    have T : IsTest φ := ⟨h₁, h₂, fun x hx => zero x (by linarith)⟩
    obtain ⟨r, hr, le⟩ := pairs_arch T hm ha zero
    obtain ⟨i, v⟩ := (Pairs.sum P fun p hp => pairs_loc T p.2 (hb p) fun j =>
      image_eq_zero_of_notMem_tsupport fun m => (h₃ _ m).2 p ((hP p).1 hp) p.2 j rfl).add (hr.add (T.const (B * 1))).neg
    simp only [Finset.sum_apply, ← sub_eq_add_neg, zero_sub, add_zero] at i v
    have ae := (ae_ne_zero hΞ (s := 2) (mul_ne_zero (mt (h.riemann 2) (by norm_num)) (exp_ne_zero _))).mono fun t ne =>
      congrArg (· * hat φ t) (phase_eq hΞ symm (hg (by simp)) ne).symm
    refine ⟨i.congr ae, ?_⟩
    rw [integral_congr_ae ae] at v
    unfold hat at v
    rw [v, show ‖2 * Real.pi * -r‖ / (2 * Real.pi) = ‖r‖ by simp [abs_of_pos Real.pi_pos]]
    exact le

end AutomorphicGLn

import Mathlib

open Set Filter Topology Metric

namespace FontaineMazurTheory.Automorphy.Poles

structure Extends (R σ : ℝ) (f G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball 0 R)
  eq : ∀ s ∈ ball (0 : ℂ) R, σ < s.re → G s = f s

def IsDenominator (R : ℝ) (f H : ℂ → ℂ) : Prop := DifferentiableOn ℂ H (ball 0 R) ∧ ∃ G, Extends R 18 (f * H) G

structure IsPole (R : ℝ) (f : ℂ → ℂ) (s : ℂ) : Prop where
  mem : s ∈ ball 0 R
  meromorphic : ∃ H, IsDenominator R f H ∧ H 19 ≠ 0
  zero : ∀ H, IsDenominator R f H → H s = 0

variable {R σ r r' : ℝ} {f g F G H P : ℂ → ℂ} {s z : ℂ}

theorem base_mem (hR : 20 ≤ R) : (19 : ℂ) ∈ ball 0 R := by simp; linarith

theorem isOpen_right (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem eqOn_of_right {U : Set ℂ} (o : IsOpen U) (c : Convex ℝ U) (mem : 19 ∈ U) (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) (h : ∀ s ∈ U, 18 < s.re → F s = G s) : EqOn F G U :=
  (hF.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd o) c.isPreconnected mem
    (eventually_of_mem ((o.inter (isOpen_right 18)).mem_nhds ⟨mem, by norm_num⟩) fun s k => h s k.1 k.2)

theorem eqOn_ball (hR : 20 ≤ R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hG : DifferentiableOn ℂ G (ball 0 R))
    (h : ∀ s ∈ ball (0 : ℂ) R, 18 < s.re → F s = G s) : EqOn F G (ball 0 R) :=
  eqOn_of_right isOpen_ball (convex_ball ..) (base_mem hR) hF hG h

theorem add_mem_ball (hs : s ∈ ball 0 r) (hz : r + ‖z‖ ≤ R) : s + z ∈ ball 0 R := by
  rw [mem_ball_zero_iff] at *; linarith [norm_add_le s z]

theorem Extends.shift (h : Extends R σ f G) (hz : r + ‖z‖ ≤ R) {σ' : ℝ} (hσ : σ ≤ σ' + z.re) :
    Extends r σ' (fun s => f (s + z)) fun s => G (s + z) :=
  ⟨h.1.comp (by fun_prop) fun _ hs => add_mem_ball hs hz,
    fun _ hs k => h.2 _ (add_mem_ball hs hz) (by rw [Complex.add_re]; linarith)⟩

protected theorem Extends.iteratedDeriv (h : Extends R σ f G) (i : ℕ) : Extends R σ (iteratedDeriv i f) (iteratedDeriv i G) :=
  ⟨by rw [iteratedDeriv_eq_iterate]; exact ((h.1.analyticOnNhd isOpen_ball).iterated_deriv i).differentiableOn,
    fun _ hs k => EventuallyEq.iteratedDeriv_eq i
      (eventually_of_mem ((isOpen_ball.inter (isOpen_right σ)).mem_nhds ⟨hs, k⟩) fun s k => h.2 s k.1 k.2)⟩

theorem Extends.mul (h : Extends R σ f G) (hP : Differentiable ℂ P) (eq : ∀ s : ℂ, σ < s.re → g s = f s * P s) :
    Extends R σ g (G * P) :=
  ⟨h.1.mul hP.differentiableOn, fun s hs k => by simp [eq s k, h.2 s hs k]⟩

theorem IsDenominator.exists_extends (hH : IsDenominator R f H) (ne : H 19 ≠ 0) (hR : 20 ≤ R) (h : ∀ s, ¬IsPole R f s) :
    ∃ F, Extends R 18 f F := by
  have : ∀ s ∈ ball (0 : ℂ) R, ∃ H G, DifferentiableOn ℂ H (ball 0 R) ∧ Extends R 18 (f * H) G ∧ H s ≠ 0 := fun s hs => by
    by_contra! k
    exact h s ⟨hs, ⟨H, hH, ne⟩, fun H ⟨d, G, e⟩ => k H G d e⟩
  choose! H G dH hG ne using this
  refine ⟨fun s => G s s / H s s, fun s hs => ?_, fun s hs k => by simp [(hG s hs).2 s hs k, ne s hs]⟩
  have nb := isOpen_ball.mem_nhds hs
  have d := (dH s hs).differentiableAt nb
  refine ((((hG s hs).1.differentiableAt nb).div d (ne s hs)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [nb, d.continuousAt.eventually_ne (ne s hs)] with z hz k
  refine (div_eq_div_iff (ne z hz) k).2 (eqOn_ball hR ((hG z hz).1.mul (dH s hs)) ((hG s hs).1.mul (dH z hz))
    (fun w hw k => ?_) hz)
  simp only [Pi.mul_apply, (hG s hs).2 w hw k, (hG z hz).2 w hw k]; ring

theorem IsPole.mul (h : IsPole R f s) (hP : Differentiable ℂ P) (ne : P s ≠ 0)
    (eq : ∀ s : ℂ, 18 < s.re → g s = f s * P s) : IsPole R g s := by
  obtain ⟨H, ⟨dH, G, hG⟩, k⟩ := h.2
  refine ⟨h.1, ⟨H, ⟨dH, _, hG.mul hP fun s k => by simp [eq s k, mul_right_comm]⟩, k⟩, fun H ⟨dH, G, hG⟩ => ?_⟩
  simpa [ne] using h.3 (P * H) ⟨hP.differentiableOn.mul dH, G, hG.1, fun s hs k => by
    simp [hG.2 s hs k, eq s k, mul_assoc]⟩

theorem IsPole.large (h : IsPole R f s) (hR : 20 ≤ R) (hs : s.re = 1) (hf : DifferentiableOn ℂ f {s | 1 < s.re}) :
    ∃ c > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, c ≤ ε * ‖f (s + ε)‖ := by
  have nb := isOpen_ball.mem_nhds h.1
  obtain ⟨H, hH, ne⟩ := h.2
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 fun k : analyticOrderAt H s = ⊤ => ne
    ((hH.1.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball ..).isPreconnected h.1
      (analyticOrderAt_eq_top.1 k) (base_mem hR))
  clear ne
  have factor {H : ℂ → ℂ} (d : DifferentiableOn ℂ H (ball 0 R)) (k : H s = 0) :
      ∃ H', DifferentiableOn ℂ H' (ball 0 R) ∧ H = (· - s) * H' :=
    ⟨_, (Complex.differentiableOn_dslope nb).2 d, funext fun z => by simpa [k] using (sub_smul_dslope H s z).symm⟩
  induction n generalizing H with
  | zero => exact ((hH.1.analyticAt nb).analyticOrderAt_eq_zero.1 hn.symm (h.3 H hH)).elim
  | succ n ih =>
    obtain ⟨H, dH, rfl⟩ := factor hH.1 (h.3 H hH)
    obtain ⟨G, hG⟩ := hH.2
    by_cases k : G s = 0
    · obtain ⟨G, dG, rfl⟩ := factor hG.1 k
      refine ih H ⟨dH, G, dG, fun z hz k => mul_left_cancel₀ (sub_ne_zero.2 (by rintro rfl; linarith : z ≠ s))
        ((hG.2 z hz k).trans (mul_left_comm ..))⟩ ?_
      rw [analyticOrderAt_mul (by fun_prop) (dH.analyticAt nb), add_comm n] at hn
      exact ENat.add_right_injective_of_ne_top ENat.one_ne_top (by simpa using hn)
    have eq := eqOn_of_right (isOpen_ball.inter (isOpen_right 1)) ((convex_ball 0 R).inter (convex_halfSpace_re_gt 1))
      ⟨base_mem hR, by norm_num⟩ (hG.1.mono inter_subset_left)
      ((hf.mono inter_subset_right).mul (hH.1.mono inter_subset_left)) fun z hz => hG.2 z hz.1
    have lim : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝 s) :=
      (Continuous.tendsto' (by fun_prop) 0 s (by simp)).mono_left nhdsWithin_le_nhds
    refine ⟨‖G s‖ / 2 / (‖H s‖ + 1), by positivity, ?_⟩
    filter_upwards [self_mem_nhdsWithin, lim.eventually_mem nb,
      ((hG.1.differentiableAt nb).continuousAt.tendsto.comp lim).norm.eventually_const_le (half_lt_self (norm_pos_iff.2 k)),
      ((dH.differentiableAt nb).continuousAt.tendsto.comp lim).norm.eventually_le_const (lt_add_one _)]
      with ε (hε : 0 < ε) mem h₁ h₂
    simp only [Function.comp_apply, eq ⟨mem, by simpa [hs]⟩, Pi.mul_apply, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hε.le] at h₁ h₂
    grw [div_le_iff₀ (by positivity), h₁, h₂]; linarith

theorem finite_zeros (hG : DifferentiableOn ℂ G (ball 0 R)) (hR : 20 ≤ R) (ne : G 19 ≠ 0) (hr : r < R) :
    {s | ‖s‖ ≤ r ∧ G s = 0}.Finite := by
  by_contra k
  obtain ⟨z, hz, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact k (isCompact_closedBall 0 r)
    fun s hs => mem_closedBall_zero_iff.2 hs.1
  exact ne ((hG.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball ..).isPreconnected
    (closedBall_subset_ball hr hz) ((accPt_iff_frequently_nhdsNE.1 acc).mono fun _ k => k.2) (base_mem hR))

theorem exists_norm_le_of_mul (hG : DifferentiableOn ℂ G (ball 0 R)) (hR : 20 ≤ R) (ne : G 19 ≠ 0) (h0 : 0 ≤ r)
    (hr : r < r') (hr' : r' < R) : ∃ C > 0, ∀ (f : ℂ → ℂ) M, DifferentiableOn ℂ f (ball 0 r') →
      (∀ s ∈ ball (0 : ℂ) r', ‖f s * G s‖ ≤ M) → ∀ s, ‖s‖ ≤ r → ‖f s‖ ≤ C * M := by
  obtain ⟨ρ, ⟨h₁, h₂⟩, out⟩ := (Ioo_infinite hr).exists_notMem_finite ((finite_zeros hG hR ne hr').image (‖·‖))
  have ρ0 : ρ ≠ 0 := by linarith
  obtain ⟨c, pos, hc⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_forall_le'
    (hG.continuousOn.mono (sphere_subset_ball (h₂.trans hr'))).norm (a := 0) fun s hs => norm_pos_iff.2 fun k =>
      out ⟨s, ⟨(mem_sphere_zero_iff_norm.1 hs).trans_le h₂.le, k⟩, mem_sphere_zero_iff_norm.1 hs⟩
  refine ⟨c⁻¹, by positivity, fun f M hf le s hs => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl_ball (closedBall_subset_ball h₂)) (fun z hz => ?_) (subset_closure (by simp; linarith))⟩
  rw [frontier_ball _ ρ0] at hz
  grw [le_inv_mul_iff₀' pos, hc z hz, ← norm_mul, le z (sphere_subset_ball h₂ hz)]

end FontaineMazurTheory.Automorphy.Poles

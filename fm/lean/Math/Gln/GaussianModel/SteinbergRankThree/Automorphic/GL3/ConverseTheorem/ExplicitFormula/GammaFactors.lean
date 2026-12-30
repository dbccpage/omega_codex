import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ClassicalFactors

noncomputable section
namespace AutomorphicGLn.Input
open Complex Filter Topology Set MeasureTheory GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun

variable {a a' : ℝ → ℂ} {d d' : ℝ} {s κ : ℂ} {μ : Multiset ℂ}

theorem arch_add (am : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (am' : Measurable a') (ha' : ∀ ξ, ‖a' ξ‖ ≤ d')
    (hs : 0 < s.re) : arch k1 (a + a') s = arch k1 a s + arch k1 a' s := by
  simpa only [arch, Pi.add_apply, add_mul] using integral_add (dom_k1.integrable_mul am ha hs) (dom_k1.integrable_mul am' ha' hs)

theorem arch_sub (am : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (am' : Measurable a') (ha' : ∀ ξ, ‖a' ξ‖ ≤ d')
    (hs : 0 < s.re) : arch k1 (a - a') s = arch k1 a s - arch k1 a' s := by
  simpa only [arch, Pi.sub_apply, sub_mul] using integral_sub (dom_k1.integrable_mul am ha hs) (dom_k1.integrable_mul am' ha' hs)

theorem norm_arch_sub_le (am : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ 1) (hs : 2 ≤ s.re) {R : ℝ} (hR : ‖s - 2‖ ≤ R) :
    ‖arch k1 a s - arch k1 a 2‖ ≤ 2 * Real.log (1 + R) + 1 := by
  have h0 := (norm_nonneg _).trans hR
  have right {s : ℂ} (hs : 2 ≤ s.re) : ‖arch k1 a (s + R) - arch k1 a s‖ ≤ Real.log (1 + R) := by
    have f {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (fun x : ℝ => arch k1 a (s + x) - arch k1 a s) (arch k2 a (s + x)) x :=
      ((hasDerivAt_archimedean_k1 am ha (by simp; linarith)).comp_const_add s x).comp_ofReal.sub_const _
    have g {x : ℝ} (hx : 0 ≤ x) := ((hasDerivAt_id' x).const_add 1).log (by positivity)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := R)
      (fun x hx => (f hx.1).continuousAt.continuousWithinAt) (fun x hx => (f hx.1).hasDerivWithinAt) (by simp)
      (fun x hx => (g hx.1).continuousAt.continuousWithinAt) (fun x hx => (g hx.1).hasDerivWithinAt)
      (fun x hx => (norm_archimedean_k2_le ha (by simp; linarith [hx.1])).trans
        (one_div_le_one_div_of_le (by linarith [hx.1]) (by simp; linarith))) ⟨h0, le_rfl⟩
  have up := (convex_halfSpace_re_ge (2 + R)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / (1 + R))
    (s := {s : ℂ | 2 + R ≤ s.re}) (f := arch k1 a) (f' := arch k2 a)
    (fun (s : ℂ) (hs : 2 + R ≤ s.re) => (hasDerivAt_archimedean_k1 am ha (by linarith)).hasDerivWithinAt)
    (fun (s : ℂ) (hs : 2 + R ≤ s.re) => (norm_archimedean_k2_le ha (by linarith)).trans
      (one_div_le_one_div_of_le (a := 1 + R) (by linarith) (by linarith)))
    (x := 2 + R) (y := s + R) (by simp) (by simpa)
  have : 1 / (1 + R) * ‖s + R - (2 + R)‖ ≤ 1 := by
    rw [add_sub_add_right_eq_sub, one_div_mul_eq_div, div_le_one] <;> linarith
  have h1 := right hs
  have h2 := right (s := 2) (by simp)
  simp only [← dist_eq_norm] at *
  linarith [dist_triangle4 (arch k1 a s) (arch k1 a (s + R)) (arch k1 a (2 + R)) (arch k1 a 2),
    dist_comm (arch k1 a s) (arch k1 a (s + R))]

theorem hasDerivAt_gamma (hκ : 0 ≤ κ.re) : ∃ B, ∀ s : ℂ, 0 < s.re →
    HasDerivAt (fun s => Gammaℝ (s + κ)) ((arch k1 (decay κ) s + B) * Gammaℝ (s + κ)) s := by
  obtain ⟨B, hB⟩ := factorAtInfinity_exp hκ
  have g0 : Gamma ((1 + κ) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e (s : ℂ) (hs : 0 < s.re) : Gammaℝ (s + κ) =
      Gamma ((1 + κ) / 2) * exp (arch k0 (decay κ) s - (s - 1) * B + log Real.pi * (-(s + κ) / 2)) := by
    have : arch k0 (decay κ) s = arch k0 (fun ξ => exp (-κ * ξ)) s :=
      setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) => by simp [decay, abs_of_pos hξ]
    rw [exp_add, exp_sub, this, ← factorAtInfinity_eq, hB s hs, Gammaℝ_def, cpow_def_of_ne_zero (by simp)]
    field_simp
  refine ⟨-B - log Real.pi / 2, fun s hs => ?_⟩
  have i := hasDerivAt_id' s
  refine (((((hasDerivAt_archimedean_k0 measurable_decay (norm_decay hκ) hs).fun_sub ((i.sub_const 1).mul_const B)).fun_add
    (((i.add_const κ).fun_neg.div_const 2).const_mul (log Real.pi))).cexp.const_mul _).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_re 0).mem_nhds hs) e)).congr_deriv ?_
  rw [e s hs]; ring

theorem logDeriv_gamma (hκ : 0 ≤ κ.re) : ∃ B, ∀ s : ℂ, 0 < s.re → logDeriv Gammaℝ (s + κ) = arch k1 (decay κ) s + B := by
  obtain ⟨B, hB⟩ := hasDerivAt_gamma hκ
  refine ⟨B, fun s hs => ?_⟩
  rw [logDeriv_apply, ← deriv_comp_add_const, (hB s hs).deriv,
    mul_div_cancel_right₀ _ (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))]

def gam (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun m => logDeriv Gammaℝ (s + m)).sum

theorem hasDerivAt_gammas (hμ : ∀ m ∈ μ, 0 ≤ m.re) (hs : 0 < s.re) :
    HasDerivAt (fun s => (μ.map fun m => Gammaℝ (s + m)).prod) (gam μ s * (μ.map fun m => Gammaℝ (s + m)).prod) s := by
  induction μ using Multiset.induction with
  | empty => simpa [gam] using hasDerivAt_const s (1 : ℂ)
  | cons κ μ ih =>
    obtain ⟨hκ, hμ⟩ := Multiset.forall_mem_cons.1 hμ
    obtain ⟨B, hB⟩ := hasDerivAt_gamma hκ
    have : Gammaℝ (s + κ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp only [gam, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
    refine ((hB s hs).differentiableAt.hasDerivAt.fun_mul (ih hμ)).congr_deriv ?_
    rw [deriv_comp_add_const, logDeriv_apply]; field_simp

theorem gam_eq (hμ : ∀ m ∈ μ, 0 ≤ m.re) : ∃ (a : ℝ → ℂ) (d : ℝ) (B : ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧
    ∀ s : ℂ, 0 < s.re → gam μ s = arch k1 a s + B := by
  induction μ using Multiset.induction with
  | empty => exact ⟨0, 0, 0, measurable_const, by simp, by simp [gam, arch]⟩
  | cons κ μ ih =>
    obtain ⟨hκ, hμ⟩ := Multiset.forall_mem_cons.1 hμ
    obtain ⟨B, hB⟩ := logDeriv_gamma hκ
    obtain ⟨a, d, B', am, ha, h⟩ := ih hμ
    refine ⟨decay κ + a, 1 + d, B + B', measurable_decay.add am, fun ξ => norm_add_le_of_le (norm_decay hκ ξ) (ha ξ),
      fun s hs => ?_⟩
    rw [gam, Multiset.map_cons, Multiset.sum_cons, ← gam, h s hs, hB s hs, arch_add measurable_decay (norm_decay hκ) am ha hs]
    ring

theorem norm_gam_le : ∃ K ≥ 0, ∀ (μ : Multiset ℂ) (τ R : ℝ), 1 ≤ R → |τ| ≤ R → (∀ m ∈ μ, 0 ≤ m.re ∧ ‖m‖ ≤ R) →
    ‖gam μ (3 + τ * I)‖ ≤ μ.card * (K + 2 * Real.log R) := by
  obtain ⟨B, hB⟩ := logDeriv_gamma (κ := 0) le_rfl
  refine ⟨‖arch k1 (decay 0) 2 + B‖ + 2 * Real.log 4 + 1, by positivity, fun μ τ R h1 hτ hμ => ?_⟩
  rw [← nsmul_eq_mul, ← μ.card_map fun m => ‖logDeriv Gammaℝ (3 + τ * I + m)‖]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun m hm => ?_)
  obtain ⟨m0, mR⟩ := hμ m hm
  have h2 : 2 ≤ (3 + τ * I + m).re := by simp; linarith
  have := norm_arch_sub_le measurable_decay (norm_decay (κ := 0) le_rfl) h2 (R := 4 * R - 1) <| by
    rw [show 3 + τ * I + m - 2 = 1 + τ * I + m by ring]
    exact norm_add₃_le.trans (by simp; linarith)
  rw [add_sub_cancel, Real.log_mul (by simp) (by positivity), ← add_sub_add_right_eq_sub _ _ B,
    ← hB _ (by linarith), add_zero] at this
  exact (norm_le_insert' _ (arch k1 (decay 0) 2 + B)).trans (by linarith)

end AutomorphicGLn.Input

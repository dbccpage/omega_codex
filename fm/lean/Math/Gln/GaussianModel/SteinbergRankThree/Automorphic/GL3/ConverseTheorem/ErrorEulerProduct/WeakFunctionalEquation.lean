import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionProperties
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.GammaFactors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.Bound

noncomputable section
namespace AutomorphicGLn.Converse.Error
open Complex ComplexConjugate Filter Topology Set MeasureTheory AutomorphicGLn.Input AutomorphicGLn.Input.Continuation GaussianFoundations.Zeros.LFun

variable {φ : ℝ → ℂ} {s z ε : ℂ} {Ξ Λ : ℂ → ℂ} {η : ℝ}

theorem pairs_gamma (h : IsTest φ) (hz : 0 < z.re) (zero : ∀ x ≤ 1 / 2, φ x = 0) :
    ∃ r, Pairs φ (fun t => logDeriv Gammaℝ (z + t * I)) r ∧ ‖r‖ ≤ 3 * ∫ x, ‖φ x‖ := by
  suffices ∃ r, Pairs φ (fun t => ∫ ξ in Ioi 0, k1 (z + t * I) ξ) r ∧ ‖r‖ ≤ 3 * ∫ x, ‖φ x‖ by
    obtain ⟨r, p, b⟩ := this
    obtain ⟨B, e⟩ := logDeriv_gamma (κ := 0) le_rfl
    refine ⟨_, pairs_congr (p.add (h.const B)) (.of_forall fun t => congrArg re ?_), by rwa [add_zero]⟩
    simpa [arch, decay] using (e (z + t * I) (by simpa)).symm
  refine ⟨_, h.integral (K := fun t ξ => k1 (z + t * I) ξ) (r := fun ξ => -(k2 z ξ / ξ) * φ ξ)
    (by unfold k1; fun_prop) ((dom_k1.integrable hz).norm.fun_add (dom_k2.integrable hz).norm)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (hξ : 0 < ξ) => ⟨fun t => ?_, ?_⟩), ?_⟩
  · have := (convex_halfSpace_re_ge z.re).norm_image_sub_le_of_norm_hasDerivWithin_le (x := z) (y := z + t * I)
      (s := {s : ℂ | z.re ≤ s.re})
      (fun s _ => (hasDerivAt_k1 ξ s).hasDerivWithinAt) (fun s hs => norm_k2_mono hξ hs) (by simp) (by simp)
    rw [show ‖z + t * I - z‖ = |t| by simp] at this
    nlinarith [(norm_sub_norm_le _ _).trans this, abs_nonneg t, norm_nonneg (k1 z ξ), norm_nonneg (k2 z ξ)]
  · convert h.pairs_const_add_mul_exp (exp (-ξ) / (1 - exp (-2 * ξ))) (-(k2 z ξ / ξ)) hξ.le using 2 with t
    rw [k1, k2, mul_div_assoc (ξ : ℂ), mul_div_cancel_left₀ _ (mod_cast hξ.ne'),
      show -(z + t * I) * ξ = -z * ξ + -(t * ξ * I) by ring, exp_add]
    ring
  · have i := (h.smooth.continuous.integrable_of_hasCompactSupport h.compact (μ := volume)).norm.const_mul 3
    rw [← integral_const_mul]
    refine (norm_integral_le_of_norm_le i.restrict (.of_forall fun ξ => ?_)).trans
      (setIntegral_le_integral i (.of_forall fun _ => by positivity))
    rcases le_or_gt ξ (1 / 2) with l | l
    · simp [zero ξ l]
    have hξ : 0 < ξ := by linarith
    refine norm_mul_le_of_le ?_ le_rfl
    grw [norm_neg, norm_div, norm_k2_le (δ := 0) hξ hz.le, Complex.norm_of_nonneg hξ.le, div_le_iff₀ hξ]
    simp; linarith

theorem pairs_gam (h : IsTest φ) {μ : Multiset ℂ} (hμ : ∀ m ∈ μ, 0 < (z + m).re) (zero : ∀ x ≤ 1 / 2, φ x = 0) :
    ∃ r, Pairs φ (fun t => gam μ (z + t * I)) r ∧ ‖r‖ ≤ 3 * μ.card * ∫ x, ‖φ x‖ := by
  induction μ using Multiset.induction with
  | empty => exact ⟨0, h.const 0, by simp⟩
  | cons m μ ih =>
    rw [Multiset.forall_mem_cons] at hμ
    obtain ⟨r, p, b⟩ := pairs_gamma h hμ.1 zero
    obtain ⟨r', p', b'⟩ := ih hμ.2
    exact ⟨r + r', by simpa only [gam, Multiset.map_cons, Multiset.sum_cons, add_right_comm z m] using p.add p',
      (norm_add_le_of_le b b').trans_eq (by rw [Multiset.card_cons]; push_cast; ring)⟩

def outer (f : ℕ) (μ : Multiset ℂ) (s : ℂ) : ℂ := (f : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod

theorem outer_spec {f : ℕ} (hf : 0 < f) {μ : Multiset ℂ} (hμ : ∀ m ∈ μ, 0 < (s + m).re) :
    outer f μ s ≠ 0 ∧ HasDerivAt (outer f μ) ((gam μ s + log f / 2) * outer f μ s) s := by
  have h0 : (f : ℂ) ≠ 0 := mod_cast hf.ne'
  induction μ using Multiset.induction with
  | empty =>
    rw [show outer f 0 = fun s => (f : ℂ) ^ (s / 2) from funext fun s => mul_one _]
    exact ⟨by simp [hf.ne'], (((hasDerivAt_id' s).div_const 2).const_cpow (.inl h0)).congr_deriv (by simp [gam]; ring)⟩
  | cons m μ ih =>
    rw [Multiset.forall_mem_cons] at hμ
    obtain ⟨ne, d⟩ := ih hμ.2
    have ne' := Gammaℝ_ne_zero_of_re_pos hμ.1
    have d' : DifferentiableAt ℂ Gammaℝ (s + m) := by simpa using (differentiable_Gammaℝ_inv _).fun_inv (inv_ne_zero ne')
    rw [show outer f (m ::ₘ μ) = fun s => Gammaℝ (s + m) * outer f μ s by ext; simp only [outer, Multiset.map_cons, Multiset.prod_cons]; ring]
    refine ⟨mul_ne_zero ne' ne, ((d'.hasDerivAt.comp_add_const s m).fun_mul d).congr_deriv ?_⟩
    simp only [gam, Multiset.map_cons, Multiset.sum_cons]
    rw [logDeriv_apply Gammaℝ (s + m)]; field_simp; ring

theorem equation_of_meromorphic (hη : 0 < η) (hΛ : Meromorphic Λ) (hΞ : AnalyticOnNhd ℂ Ξ {s | 1 / 2 - η < s.re})
    (eq : ∀ s : ℂ, 2 < s.re → Λ s = Ξ s) (symm : Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s)))
    (hs : |s.re - 1 / 2| < η) : Ξ s = ε * conj (Ξ (1 - conj s)) := by
  have near (z : ℂ) (hz : 1 / 2 - η < z.re) : Λ =ᶠ[𝓝[≠] z] Ξ := by
    refine ((meromorphicOrderAt_eq_top_iff (f := Λ - Ξ)).1 (not_not.1 fun ne => ?_)).mono fun _ => sub_eq_zero.1
    refine (hΛ.meromorphicOn.sub hΞ.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected (y := 3)
      (convex_halfSpace_re_gt _).isPreconnected hz (show 1 / 2 - η < (3 : ℂ).re by rw [re_ofNat]; linarith) ne
      (meromorphicOrderAt_eq_top_iff.2 (Eventually.filter_mono nhdsWithin_le_nhds ?_))
    exact ((continuous_re.tendsto 3).eventually_const_lt (u := 2) (by norm_num)).mono fun z hz => sub_eq_zero.2 (eq z hz)
  have := abs_lt.1 hs
  have a : 1 / 2 - η < s.re := by linarith
  have b : 1 / 2 - η < (1 - conj s).re := by rw [sub_re, one_re, conj_re]; linarith
  have c : Tendsto (fun z : ℂ => 1 - conj z) (𝓝 s) (𝓝 (1 - conj s)) := Continuous.tendsto (by fun_prop) s
  have c' : Tendsto (fun z : ℂ => 1 - conj z) (𝓝[≠] s) (𝓝[≠] (1 - conj s)) :=
    c.inf (tendsto_principal_principal.2 fun z hz e => hz ((starRingEnd ℂ).injective (sub_right_injective e)))
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] s) ((hΞ s a).continuousAt.mono_left nhdsWithin_le_nhds)
    ((((hΞ _ b).continuousAt.tendsto.comp c).star.const_mul ε).mono_left nhdsWithin_le_nhds) ?_
  have e := mem_codiscrete.1 symm s
  rw [disjoint_principal_right, compl_compl] at e
  filter_upwards [near s a, c'.eventually (near _ b), e] with z x y (e : Λ z = _)
  simp [← x, ← y, e]

variable (hΞ : AnalyticOnNhd ℂ Ξ {s | |s.re - 1 / 2| < η}) (symm : ∀ s : ℂ, |s.re - 1 / 2| < η → Ξ s = ε * conj (Ξ (1 - conj s)))

theorem abs_reflect (s : ℂ) : |(1 - conj s).re - 1 / 2| = |s.re - 1 / 2| := by
  rw [abs_sub_comm, sub_re, one_re, conj_re]; congr 1; ring

theorem isOpen_strip (η : ℝ) : IsOpen {s : ℂ | |s.re - 1 / 2| < η} := isOpen_lt (by fun_prop) continuous_const

include hΞ symm

theorem order_reflect (hs : |s.re - 1 / 2| < η) : analyticOrderAt Ξ (1 - conj s) = analyticOrderAt Ξ s := by
  suffices h : ∀ s : ℂ, |s.re - 1 / 2| < η → analyticOrderAt Ξ (1 - conj s) ≤ analyticOrderAt Ξ s from
    (h s hs).antisymm (by simpa using h _ ((abs_reflect s).trans_lt hs))
  refine fun s hs => ENat.forall_natCast_le_iff_le.1 fun k hk => ?_
  obtain ⟨g, hg, e⟩ := (natCast_le_analyticOrderAt (hΞ _ ((abs_reflect s).trans_lt hs))).1 hk
  have c : Tendsto (fun z : ℂ => 1 - conj z) (𝓝 s) (𝓝 (1 - conj s)) := Continuous.tendsto (by fun_prop) s
  refine (natCast_le_analyticOrderAt (hΞ _ hs)).2 ⟨fun z => (-1) ^ k * ε * conj (g (1 - conj z)), analyticAt_const.mul ?_, ?_⟩
  · refine analyticAt_iff_eventually_differentiableAt.2 ((c.eventually hg.eventually_analyticAt).mono fun z hz => ?_)
    simpa [Function.comp_def] using (hz.differentiableAt.hasDerivAt.comp_const_sub 1 (conj z)).conj_conj.differentiableAt
  · filter_upwards [c.eventually e, (isOpen_strip η).mem_nhds hs] with z hz m
    rw [symm z m, hz, smul_eq_mul, smul_eq_mul, map_mul, map_pow,
      show conj (1 - conj z - (1 - conj s)) = (z - s) * -1 by simp, mul_pow]
    ring

theorem re_logDeriv_eq_zero (hη : 0 < η) (t : ℝ) : (logDeriv Ξ (1 / 2 + t * I)).re = 0 := by
  have hs : 1 - conj (1 / 2 + t * I) = 1 / 2 + t * I := by simp [map_ofNat]; ring
  have m : |(1 / 2 + t * I).re - 1 / 2| < η := by simpa
  generalize 1 / 2 + t * I = s at *
  rcases eq_or_ne ε 0 with rfl | ne
  · simp [logDeriv_apply, symm s m]
  have h := ((hΞ _ ((abs_reflect s).trans_lt m)).differentiableAt.hasDerivAt.comp_const_sub 1 (conj s)).conj_conj.const_mul ε
  simp only [Function.comp_def, conj_conj, hs] at h
  have h := h.congr_of_eventuallyEq (f₁ := Ξ) (mem_of_superset ((isOpen_strip η).mem_nhds m) symm)
  have : conj (logDeriv Ξ s) = -logDeriv Ξ s := by
    conv_rhs => rw [logDeriv_apply, h.deriv, symm s m, hs, mul_div_mul_left _ _ ne]
    simp [logDeriv_apply, neg_div]
  linarith [congrArg re this, conj_re (logDeriv Ξ s), neg_re (logDeriv Ξ s)]

omit hΞ symm in
theorem weak_equation {L : ℂ → ℂ} {f : ℕ} {μ : Multiset ℂ} (hη : 0 < η) (hf : 0 < f) (hμ : ∀ m ∈ μ, η - 1 / 2 ≤ m.re)
    (hL : Differentiable ℂ L) (hΛ : Meromorphic Λ) (eq : ∀ s : ℂ, 2 < s.re → Λ s = outer f μ s * L s)
    (symm : Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s))) (y : ℝ) (ne : L (2 + y * I) ≠ 0) :
    (∀ s : ℂ, |s.re - 1 / 2| < η →
      analyticOrderAt (fun s => L (s + y * I)) (1 - conj s) = analyticOrderAt (fun s => L (s + y * I)) s) ∧
    ∀ φ, IsTest φ → tsupport φ ⊆ Ioi (1 / 2) →
      ∃ r, Pairs φ (fun t => logDeriv (fun s => L (s + y * I)) (1 / 2 + t * I)) r ∧ ‖r‖ ≤ 3 * μ.card * ∫ x, ‖φ x‖ := by
  have pos {s : ℂ} (hs : 1 / 2 - η < s.re) (m) (hm : m ∈ μ) : 0 < (s + m).re := by rw [add_re]; linarith [hμ m hm]
  have mem {s : ℂ} (hs : |s.re - 1 / 2| < η) : 1 / 2 - η < (s + y * I).re := by
    rw [show (s + y * I).re = s.re by simp]; linarith [(abs_lt.1 hs).1]
  have spec {s : ℂ} (hs : |s.re - 1 / 2| < η) := outer_spec hf (pos (mem hs))
  have g : AnalyticOnNhd ℂ (fun s => outer f μ (s + y * I)) {s | |s.re - 1 / 2| < η} := DifferentiableOn.analyticOnNhd
    (fun s hs => ((spec hs).2.comp_add_const s _).differentiableAt.differentiableWithinAt) (isOpen_strip η)
  have l : Differentiable ℂ fun s => L (s + y * I) := by fun_prop
  have an := g.mul fun s _ => l.analyticAt s
  have sy (s : ℂ) (hs : |s.re - 1 / 2| < η) := equation_of_meromorphic (Ξ := fun s => outer f μ s * L s) (s := s + y * I) hη hΛ
    (DifferentiableOn.analyticOnNhd (fun s hs => ((outer_spec hf (pos hs)).2.differentiableAt.mul (hL s)).differentiableWithinAt)
      (isOpen_lt continuous_const continuous_re)) eq symm (by simpa using hs)
  simp only [show ∀ s, 1 - conj (s + y * I) = 1 - conj s + y * I by intro s; simp; ring] at sy
  constructor
  · have o {s : ℂ} (hs : |s.re - 1 / 2| < η) :
        analyticOrderAt (fun s => outer f μ (s + y * I) * L (s + y * I)) s = analyticOrderAt (fun s => L (s + y * I)) s :=
      (analyticOrderAt_mul (g s hs) (l.analyticAt s)).trans (by rw [(g s hs).analyticOrderAt_eq_zero.2 (spec hs).1, zero_add])
    exact fun s hs => (o ((abs_reflect s).trans_lt hs)).symm.trans ((order_reflect an sy hs).trans (o hs))
  · intro φ h u
    obtain ⟨r, p, b⟩ := pairs_gam h (pos (mem (s := 1 / 2) (by simpa)))
      fun x hx => image_eq_zero_of_notMem_tsupport fun m => hx.not_gt (u m)
    refine ⟨_, pairs_congr (p.add (h.const (log f / 2))).neg ?_, by rwa [add_zero, norm_neg]⟩
    filter_upwards [ae_ne_zero_line hη (fun s _ => l.analyticAt s) ne] with t ht
    have m : |(1 / 2 + t * I).re - 1 / 2| < η := by simpa
    have := re_logDeriv_eq_zero an sy hη t
    rw [logDeriv_apply, (((spec m).2.comp_add_const _ _).fun_mul (l _).hasDerivAt).deriv, ← div_add_div _ _ (spec m).1 ht,
      mul_div_cancel_right₀ _ (spec m).1, add_re, add_right_comm (1 / 2) (t * I)] at this
    rw [neg_re, logDeriv_apply, add_right_comm (1 / 2) (t * I)]
    linarith

end AutomorphicGLn.Converse.Error

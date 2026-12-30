import Gln.GaussianModel.RankTwo.Automorphic.Twists.LindelofBound
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open Complex Set Filter Topology Metric MeasureTheory ComplexConjugate GaussianFoundations.Zeros.LFun Automorphic Automorphic.Twists
open scoped Real

theorem landau {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (d : Differentiable ℂ f) (near : ‖z‖ ≤ 6 / 7) (ne : f 0 ≠ 0)
    (edge : ∀ w, ‖w‖ = 1 → ‖f w‖ ≤ rexp M * ‖f 0‖) (left : ∀ w, ‖w‖ ≤ 1 → f w = 0 → w.re < z.re) : -1456 * (M + 1) ≤ (logDeriv f z).re := by
  have max {f : ℂ → ℂ} {C} (d : Differentiable ℂ f) (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ C) {z} (m : ‖z‖ ≤ 1) : ‖f z‖ ≤ C :=
    norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 1)) d.diffContOnCl (by simpa [frontier_ball] using h) (by simpa [closure_ball])
  obtain ⟨n, lt⟩ := exists_nat_gt (14 * M)
  induction n generalizing f M with
    have pos : 0 ≤ M := by simpa [ne] using max d edge (z := 0) (by simp)
  | zero => simp at lt; linarith
  | succ n ih =>
  by_cases! free : ∀ w ∈ ball 0 (13 / 14), f w ≠ 0
  · have := GaussianFoundations.HeckeCharacters₂.norm_logDeriv_le (s := z) (δ := 1 / 14) (M := M + 1) d (by simp) (by linarith) free
      (fun w m => (max d edge (by linarith [mem_ball_zero_iff.1 m])).trans (by gcongr; simp)) (by simp; linarith)
    exact le_trans (le_of_eq (by ring)) (neg_le_of_abs_le ((abs_re_le_norm _).trans this))
  obtain ⟨w, i, zero⟩ := free
  rw [mem_ball_zero_iff] at i
  have eq (u) : f u = (u - w) * dslope f w u := by rw [← smul_eq_mul, sub_smul_dslope, zero, sub_zero]
  have e : Differentiable ℂ (dslope f w) := differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 d.differentiableOn)
  generalize dslope f w = g at eq e
  have low {u : ℂ} (h : ‖u‖ ≤ 1) : 1 / 14 ≤ ‖1 - conj w * u‖ := by grw [← norm_sub_norm_le, norm_mul, norm_conj, h, i]; norm_num
  have unit {u : ℂ} (h : ‖u‖ ≤ 1) : 1 - conj w * u ≠ 0 := norm_pos_iff.1 (by linarith [low h])
  have z₁ : ‖z‖ ≤ 1 := by linarith
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 (eq z ▸ fun h => (left z z₁ h).false)
  have := ih (f := fun u => (1 - conj w * u) * g u) (M := M - 1 / 14) (by fun_prop) (by simpa using right_ne_zero_of_mul (eq 0 ▸ ne)) (fun u o => ?_)
    (fun u h k => left u h (by simp [eq u, (mul_eq_zero.1 k).resolve_left (unit h)])) (by push_cast at lt; linarith)
  · rw [logDeriv_fun_mul z (unit z₁) n₂ (by fun_prop) (e z), add_re] at this
    rw [funext eq, logDeriv_fun_mul z n₁ n₂ (by fun_prop) (e z), add_re]
    have a : 0 ≤ (logDeriv (· - w) z).re := by
      simpa [logDeriv_apply] using div_nonneg (sub_nonneg.2 (left w (by linarith) zero).le) (normSq_nonneg (z - w))
    have b : (logDeriv (fun u => 1 - conj w * u) z).re ≤ 13 := by
      grw [re_le_norm, logDeriv_apply, ((hasDerivAt_const_mul (conj w)).const_sub 1).deriv, norm_div, norm_neg, norm_conj, ← low z₁, i]; norm_num
    linarith
  have : 1 - conj w * u = conj (u - w) * u := by simp [sub_mul, conj_mul', o]
  calc _ = ‖f u‖ := by simp only [this, eq u, norm_mul, norm_conj, o, mul_one]
    _ ≤ _ := by
      grw [edge u o, eq 0, norm_mul, zero_sub, norm_neg, i, sub_eq_add_neg M, Real.exp_add, ← Real.add_one_le_exp (-_)]; norm_num [mul_assoc]

variable {a b : ℝ → ℂ} {d : ℕ} {r : ℝ} {s : ℂ} {Λ : ℂ → ℂ}

theorem logDeriv_div_exp {f g : ℂ → ℂ} {y} (h : DifferentiableAt ℂ f s) (n : f s ≠ 0) (k : HasDerivAt g y s) :
    logDeriv (fun s => f s / exp (g s)) s = logDeriv f s - y := by
  rw [logDeriv_apply, (h.hasDerivAt.fun_div k.cexp (exp_ne_zero _)).deriv, logDeriv_apply]; field_simp

theorem finite_positive (h : Completed a r 0 Λ) (b : ∀ ξ, ‖a ξ‖ ≤ d) (l : 1 / 2 < s.re) {M : ℝ}
    (le : ∀ z : ℂ, 1 / 4 ≤ z.re → ‖z - s‖ ≤ 4 → ‖finite a r Λ z‖ ≤ rexp M) : -1456 * (M + 2051 * d + 1) ≤ 7 / 4 * (logDeriv (finite a r Λ) s).re := by
  let u (w : ℂ) := s + 3 / 2 + 7 / 4 * w
  let R z := arch k0 a z - arch k1 a s * z
  let E z := Λ z / exp ((arch k1 a s + r) * z)
  have := h.entire
  have dE : Differentiable ℂ E := this.div (by fun_prop) fun _ => exp_ne_zero _
  have eq (z) : ‖E z‖ = ‖finite a r Λ z‖ * rexp (R z).re := by
    rw [← norm_exp, ← norm_mul]; simp only [E, R, finite, add_mul, exp_add, exp_sub]; field_simp
  have mem {w} (o : ‖w‖ ≤ 1) : 1 / 4 ≤ (u w).re ∧ ‖u w - s‖ ≤ 4 :=
    ⟨by simp [u]; linarith [abs_le.1 ((abs_re_le_norm w).trans o)], by
      grw [show u w - s = 3 / 2 + 7 / 4 * w by ring, norm_add_le, norm_mul, o]; norm_num⟩
  have flat {w} (o : ‖w‖ ≤ 1) : |(R (u w) - R s).re| ≤ 64 * d * 4 * 4 := by
    grw [abs_re_le_norm, ((convex_halfSpace_re_ge (1 / 4)).inter (convex_closedBall s 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := R) (C := 64 * d * 4)
      (fun z m => ((hasDerivAt_archimedean_k0 h.measurable b (by linarith [m.1.out])).sub (hasDerivAt_const_mul _)).hasDerivWithinAt)
      (fun z m => by grw [norm_arch_one_sub_le h.measurable b m.1 (by linarith), mem_closedBall_iff_norm.1 m.2]) ⟨by simp; linarith, by simp⟩
      ⟨(mem o).1, mem_closedBall_iff_norm.2 (mem o).2⟩, (mem o).2]
  have zero {w} (e : E (u w) = 0) : s.re + 3 / 2 + 7 / 4 * w.re = 1 / 2 := by simpa [u] using h.riemann (u w) (by simpa [E] using e)
  refine (landau (f := E ∘ u) (z := -6 / 7) (dE.comp (by fun_prop)) (by norm_num) (fun e => by have := zero e; simp at this; linarith) (fun w o => ?_)
    fun w _ e => by norm_num; linarith [zero e]).trans_eq ?_
  · have two : 2 ≤ (u 0).re := by simp [u]; linarith
    grw [Function.comp, Function.comp, eq, eq, le _ (mem o.le).1 (mem o.le).2, finite_eq h (by linarith), norm_exp]
    have p := abs_le.1 (flat o.le); have q := abs_le.1 (flat (w := 0) (by simp))
    simp only [← Real.exp_add, Real.exp_le_exp, sub_re] at p q ⊢
    linarith [abs_le.1 ((abs_re_le_norm _).trans (norm_logSeries (s := u 0) b 0 (by simpa)))]
  have n : Λ s ≠ 0 := fun z => l.ne' (h.riemann s z)
  unfold finite
  rw [logDeriv_comp (dE _) (by fun_prop), show u (-6 / 7) = s by ring, ((hasDerivAt_const_mul _).const_add _).deriv,
    logDeriv_div_exp (this s) n (hasDerivAt_const_mul _),
    logDeriv_div_exp (this s) n ((hasDerivAt_archimedean_k0 h.measurable b (by linarith)).fun_add (hasDerivAt_const_mul _))]
  simp [mul_comm]

theorem norm_archimedeanFactor_sub_le (d B c : ℝ) {η : ℝ} (p : 0 < η) : ∀ᶠ δ in 𝓝 0, ∀ a b : ℝ → ℂ, Measurable a → Measurable b → (∀ ξ, ‖a ξ‖ ≤ d) → (∀ ξ, ‖b ξ‖ ≤ d) →
    (∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖a ξ - b ξ‖ ≤ c * δ * ξ) → ∀ t : ℝ, |t| ≤ B → ‖arch k0 a (1 / 2 + t * I) - arch k0 b (1 / 2 + t * I)‖ ≤ η := by
  obtain ⟨k, int, le⟩ := dom_k0.bound (δ := 1 / 4) (2 + B) (by simp)
  have m := int.aestronglyMeasurable
  have lim : Continuous fun δ => ∫ ξ in Ioi 0, min |d + d| |c * δ * ξ| * k ξ :=
    continuous_of_dominated (bound := fun ξ => |d + d| * ‖k ξ‖) (fun δ => .mul (by fun_prop) m)
      (fun δ => .of_forall fun ξ => norm_mul_le_of_le (by rw [Real.norm_of_nonneg (by positivity)]; simp) le_rfl) (int.norm.const_mul _) (.of_forall (by fun_prop))
  filter_upwards [(lim.tendsto' 0 0 (by simp)).eventually_le_const p] with δ small a b ma mb ha hb near t l
  rw [arch, arch, ← integral_sub (dom_k0.integrable_mul ma ha (by simp)) (dom_k0.integrable_mul mb hb (by simp))]
  refine (norm_integral_le_of_norm_le (int.bdd_mul (c := |d + d|) (by fun_prop)
    (.of_forall fun ξ => by rw [Real.norm_of_nonneg (by positivity)]; simp)) ?_).trans small
  filter_upwards [near, ae_restrict_mem measurableSet_Ioi] with ξ near p
  rw [← sub_mul]
  refine norm_mul_le_of_le (le_min ((norm_sub_le_of_le (ha ξ) (hb ξ)).trans (le_abs_self _)) (near.trans (le_abs_self _))) (le _ (by norm_num) ?_ ξ p)
  grw [dist_le_norm_add_norm, norm_add_le]; simp; linarith

end SteinbergRankThree.Analysis.Covers

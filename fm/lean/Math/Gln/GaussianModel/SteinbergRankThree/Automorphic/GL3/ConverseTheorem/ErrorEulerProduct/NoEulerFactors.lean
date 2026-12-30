import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionProperties
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.PhaseComparison

noncomputable section
namespace AutomorphicGLn.Converse.Error
open AutomorphicGLn.Statement Complex ComplexConjugate Filter Topology Metric MeasureTheory AutomorphicGLn.Input.Continuation

variable {k : Type} [Field k] [NumberField k] {η H c B : ℝ} {U : Set ℝ} {a : Power k → ℂ} {L : ℂ → ℂ} {s : ℂ} {φ : ℝ → ℂ}

theorem hasDerivAt_partialSum (a : Power k → ℂ) (x : ℝ) (s : ℂ) :
    HasDerivAt (partialSum a x) (-∑ n ∈ upTo k x, term a s n * deg n) s := by
  rw [← Finset.sum_neg_distrib]
  exact .fun_sum fun n _ => (((hasDerivAt_neg' s).mul_const (deg n : ℂ)).cexp.const_mul _).congr_deriv (by rw [term]; ring)

theorem pairs_terms (h : IsTest φ) (a : Power k → ℂ) (T : Finset (Power k)) :
    Pairs φ (fun t => ∑ n ∈ T, term a (1 / 2 + t * I) n * deg n) (∑ n ∈ T, term a (1 / 2) n * deg n * φ (deg n)) := by
  induction T using Finset.cons_induction with
  | empty => exact h.const 0
  | cons n T _ ih =>
    simp only [Finset.sum_cons]
    convert (h.pairs_const_add_mul_exp 0 (term a (1 / 2) n * deg n) (deg_pos n).le).add ih using 3 with t
    rw [term, term, show -(1 / 2 + t * I) * deg n = -(1 / 2) * deg n + -(t * deg n * I) by ring, exp_add]; ring

theorem second_moment (h : IsTest φ) : Integrable fun t => (1 + t ^ 2) * ‖hat φ t‖ := by
  obtain ⟨f, e⟩ := h.exists_schwartz
  refine (h.integrable.norm.add (((f.integrable_pow_mul volume 2).comp_div (R := 2 * Real.pi) (by positivity)).const_mul
    ((2 * Real.pi) ^ 2))).congr (.of_forall fun t => ?_)
  simp [hat_eq, e, div_pow]; field_simp

variable (k) in
def zeta₀ : ℝ := ∑' n : Power k, Real.exp (-(9 / 8) * deg n)

variable (k) in
theorem zeta₀_nonneg : 0 ≤ zeta₀ k := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem re_of_mem {t R : ℝ} (h : s ∈ closedBall (2 + t * I) R) : 2 - R ≤ s.re := by
  have : 2 - s.re ≤ R := le_trans (by simp) ((re_le_norm _).trans (mem_closedBall_iff_norm'.1 h))
  linarith

variable [IsImaginaryQuadratic k]

theorem IsGood.tail (h : IsGood η H c U a L) (hη : 0 < η) (hs : 7 / 4 ≤ s.re) (x : ℝ) :
    ‖∑' n, term a s n - partialSum a x s‖ ≤ c * Real.exp (-x / 8) * zeta₀ k := by
  have := h.nonneg
  rw [← (h.summable hη (by linarith)).sum_add_tsum_compl (s := upTo k x), partialSum, add_sub_cancel_left, _root_.tsum_subtype]
  refine tsum_of_norm_bounded ((summable_deg k (by norm_num)).hasSum.mul_left _) fun n => ?_
  by_cases m : deg n ≤ x
  · rw [Set.indicator_of_notMem (by simpa using m), norm_zero]; positivity
  grw [norm_indicator_le_norm_self, h.norm_term_le hη, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [deg_pos n])) this

theorem IsGood.near (h : IsGood η H c U a L) (hη : 0 < η) (half : η ≤ 1 / 2) (hH : 0 ≤ H) (hB : 0 ≤ B) {E : ℂ → ℂ}
    (hE : Differentiable ℂ E) (b : ∀ s : ℂ, 1 / 2 - η ≤ s.re → ‖E s‖ ≤ B * (1 + ‖s‖)) {t X : ℝ}
    (hX : (c + B) * (5 + |t|) + c * zeta₀ k ≤ X) : Near (η / 4) (H + X) t fun s => exp (E s) * L s := by
  have hc := h.nonneg
  have z := mul_nonneg hc (zeta₀_nonneg k)
  have two : ‖2 + t * I‖ ≤ 2 + |t| := (norm_add_le _ _).trans (by simp)
  refine ⟨fun s hs => (hE.analyticAt s).cexp.mul (h.analytic s (show 1 / 2 - η ≤ s.re by linarith [re_of_mem hs])), fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have m : 1 / 2 - η ≤ s.re := by linarith [re_of_mem hs]
    grw [norm_mul, norm_exp_le_exp_norm, b s m, h.bound s m, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [show ‖s‖ ≤ 4 + |t| by linarith [norm_le_of_mem_closedBall hs]]
  · have x := h.tail hη (s := 2 + t * I) (by norm_num) 0
    rw [partialSum, Finset.sum_eq_zero fun n m => absurd (mem_upTo.1 m) (deg_pos n).not_ge] at x
    simp only [sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at x
    rw [h.eq _ (by norm_num), ← exp_add, norm_exp, ← Real.exp_add]
    have := (abs_le.1 ((abs_re_le_norm _).trans (norm_add_le_of_le (b (2 + t * I) (by norm_num; linarith)) x))).1
    exact Real.one_le_exp (by nlinarith [abs_nonneg t])
  · have o {s : ℂ} (a : AnalyticAt ℂ L s) : analyticOrderAt (fun s => exp (E s) * L s) s = analyticOrderAt L s :=
      (analyticOrderAt_mul (hE.analyticAt s).cexp a).trans
        (by rw [(hE.analyticAt s).cexp.analyticOrderAt_eq_zero.2 (exp_ne_zero _), zero_add])
    replace hs : |s.re - 1 / 2| < η := by linarith
    rw [o (h.analyticAt hs).1, o (h.analyticAt hs).2, h.symm s hs]

structure AreClose (η H c : ℝ) (U : Set ℝ) (B x : ℝ) (a a' : Power k → ℂ) (L L' : ℂ → ℂ) : Prop where
  left : IsGood η H c U a L
  right : IsGood η H c U a' L'
  bound (s : ℂ) : 1 / 2 - η ≤ s.re → ‖partialSum (a - a') x s‖ ≤ B * (1 + ‖s‖)

variable (k) in
theorem phase_sub (hη : 0 < η) (half : η ≤ 1 / 2) : ∃ C, ∀ c ≥ 0, ∀ B ≥ 0, ∃ C', ∀ H ≥ 1, ∀ x ≥ C * H,
    ∀ U (a a' : Power k → ℂ) L L', AreClose η H c U B x a a' L L' → ∀ᵐ t : ℝ,
      |(logDeriv L (1 / 2 + t * I) + -logDeriv L' (1 / 2 + t * I) + ∑ n ∈ upTo k x, term (a - a') (1 / 2 + t * I) n * deg n).re| ≤
        C' / H * (1 + t ^ 2) := by
  obtain ⟨C₁, pos, bound⟩ := phase_bound (r := η / 4) (by positivity) (by linarith)
  obtain ⟨C₂, close⟩ := phase_close (r := η / 4) (by positivity) (by linarith)
  refine ⟨8 * (2 * |C₂| + 3), fun c hc B hB => ?_⟩
  have z := mul_nonneg hc (zeta₀_nonneg k)
  obtain ⟨b, hb⟩ : ∃ b, b = 5 * (c + B) + 4 * (c * zeta₀ k) + 1 := ⟨_, rfl⟩
  refine ⟨8 * C₁ * b ^ 2 + 1, fun H hH x hx U a a' L L' h => ?_⟩
  filter_upwards [h.left.ae_ne_zero hη, h.right.ae_ne_zero hη] with t ne ne'
  have H₀ : 0 < H := by linarith
  have b₁ : 1 ≤ b := by linarith
  have bX : b ≤ b * (1 + |t|) := le_mul_of_one_le_right (by linarith) (by simp)
  have hX : (c + B) * (5 + |t|) + c * zeta₀ k ≤ b * (1 + |t|) := by nlinarith [abs_nonneg t, show c + B ≤ b by linarith]
  have n := h.left.near hη half H₀.le hB (differentiable_const 0) (fun s _ => by rw [norm_zero]; positivity) hX
  simp only [exp_zero, one_mul] at n
  have n' := h.right.near hη half H₀.le hB (fun s => (hasDerivAt_partialSum _ _ s).differentiableAt) h.bound hX
  suffices |(logDeriv L (1 / 2 + t * I)).re - (logDeriv (fun s => exp (partialSum (a - a') x s) * L' s) (1 / 2 + t * I)).re| * H ≤
      (8 * C₁ * b ^ 2 + 1) * (1 + t ^ 2) by
    rw [div_mul_eq_mul_div, le_div_iff₀ H₀]
    rw [← sub_re] at this
    convert this using 4
    simp only [logDeriv_apply, ((hasDerivAt_partialSum (a - a') x _).cexp.fun_mul (h.right.differentiableAt hη t).hasDerivAt).deriv]
    generalize 1 / 2 + t * I = s at ne ne' ⊢
    field_simp; ring
  rcases le_total H (b * (1 + |t|)) with l | l
  · grw [abs_sub, bound _ (by linarith) t _ n, bound _ (by linarith) t _ n']
    calc _ ≤ (C₁ * (b * (1 + |t|) + b * (1 + |t|)) + C₁ * (b * (1 + |t|) + b * (1 + |t|))) * (b * (1 + |t|)) := by gcongr
      _ = 8 * C₁ * b ^ 2 * ((1 + |t|) ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by nlinarith [sq_nonneg (1 - |t|), sq_abs t]) (by positivity) (by positivity)
  replace n := n.mono (H' := 2 * H) (by linarith)
  replace n' := n'.mono (H' := 2 * H) (by linarith)
  refine (mul_le_mul_of_nonneg_right (close _ (by linarith) t _ _ n n' (fun s hs => ?_) ne (mul_ne_zero (exp_ne_zero _) ne')) H₀.le).trans ?_
  · have re := re_of_mem hs
    obtain ⟨d, hd⟩ : ∃ d, d = ∑' n, term a s n - partialSum a x s - (∑' n, term a' s n - partialSum a' x s) := ⟨_, rfl⟩
    have small : 2 * ‖d‖ ≤ Real.exp (H + -x / 8) := by
      grw [hd, norm_sub_le, h.left.tail hη (by linarith), h.right.tail hη (by linarith), Real.exp_add,
        ← show 4 * (c * zeta₀ k) ≤ Real.exp H by linarith [Real.add_one_le_exp H]]
      exact le_of_eq (by ring)
    have : L s = exp (partialSum (a - a') x s) * L' s * exp d := by
      rw [h.left.eq s (by linarith), h.right.eq s (by linarith), ← exp_add, ← exp_add, hd, partialSum_sub]; congr 1; ring
    have p := mul_nonneg (abs_nonneg C₂) H₀.le
    have one : ‖d‖ ≤ 1 := by linarith [Real.exp_le_one_iff.2 (show H + -x / 8 ≤ 0 by linarith)]
    rw [this, ← mul_sub_one]
    refine (norm_mul_le_of_le (n'.bound s (closedBall_subset_closedBall (by linarith) hs)) ((norm_exp_sub_one_le one).trans small)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) H₀.le]
  · refine le_trans ?_ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (sq_nonneg t)))
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * H)]

def level (n : Power k) : Finset (Power k) := {m ∈ upTo k (deg n) | size m = size n}

omit [IsImaginaryQuadratic k] in
theorem mem_level {m n : Power k} : m ∈ level n ↔ size m = size n := by
  simp +contextual [level, deg]

variable (k) in
theorem one_size (hη : 0 < η) (half : η ≤ 1 / 2) : ∃ C, ∀ c, ∀ B ≥ 0, ∀ n : Power k, ∀ U ∈ 𝓝 (deg n), ∀ ε > 0, ∀ᶠ H in atTop,
    ∀ x ≥ C * H, deg n ≤ x → ∀ a a' L L', AreClose η H c U B x a a' L L' → ‖∑ m ∈ level n, (a m - a' m) / (m.2 : ℕ)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := phase_sub k hη half
  refine ⟨C, fun c B hB n U hU ε hε => ?_⟩
  rcases lt_or_ge c 0 with hc | hc
  · exact .of_forall fun _ _ _ _ _ _ _ _ h => absurd h.left.nonneg hc.not_ge
  obtain ⟨C', hC⟩ := hC c hc B hB
  have κ : 0 < ‖exp (-(1 / 2) * deg n) * deg n‖ := norm_pos_iff.2 (mul_ne_zero (exp_ne_zero _) (mod_cast (deg_pos n).ne'))
  have κε := half_pos (mul_pos hε κ)
  obtain ⟨ρ, ⟨sub, small⟩, (hρ : 0 < ρ)⟩ := ((((eventually_closedBall_subset (inter_mem hU (eventually_eq_size n))).and
    ((Continuous.tendsto' (f := fun ρ : ℝ => 4 * c * ρ) (by fun_prop) 0 0 (by simp)).eventually_lt_const κε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨φ, t, supp, one, int⟩ : ∃ φ, IsTest φ ∧ tsupport φ ⊆ closedBall (deg n) ρ ∧ φ (deg n) = 1 ∧ ∫ x, ‖φ x‖ ≤ 2 * ρ := by
    have m := lt_min hρ (deg_pos n)
    let b : ContDiffBump (deg n) := ⟨_, _, half_pos m, half_lt_self m⟩
    refine ⟨ofReal ∘ b, ⟨ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left ofReal_zero, fun x hx => ?_⟩,
      (tsupport_comp_subset ofReal_zero _).trans (b.tsupport_eq.le.trans (closedBall_subset_closedBall (min_le_left _ _))),
      congrArg ofReal (b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)), ?_⟩
    · exact congrArg ofReal (b.zero_of_le_dist ((min_le_right _ _).trans (by rw [Real.dist_eq]; linarith [neg_le_abs (x - deg n)])))
    · simp only [Function.comp, Complex.norm_of_nonneg b.nonneg]
      grw [b.integral_le_measure_closedBall volume, Real.volume_real_closedBall b.rOut_pos.le]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two
  filter_upwards [eventually_ge_atTop 1, ((tendsto_const_nhds (x := C' * ∫ t, (1 + t ^ 2) * ‖hat φ t‖)).div_atTop
    tendsto_id).eventually_lt_const κε] with H hH large x hx nx a a' L L' h
  obtain ⟨r, p, l⟩ := h.left.transform φ t fun _ m => (sub (supp m)).1
  obtain ⟨r', p', l'⟩ := h.right.transform φ t fun _ m => (sub (supp m)).1
  have e : ∑ m ∈ upTo k x, term (a - a') (1 / 2) m * deg m * φ (deg m) =
      (∑ m ∈ level n, (a m - a' m) / (m.2 : ℕ)) * (exp (-(1 / 2) * deg n) * deg n) := by
    have d {m} (hm : m ∈ level n) : deg m = deg n := by simp [deg, mem_level.1 hm]
    rw [Finset.sum_mul, ← Finset.sum_subset (s₁ := level n) (fun m hm => mem_upTo.2 ((d hm).trans_le nx)) fun m _ hm => ?_]
    · exact Finset.sum_congr rfl fun m hm => by rw [term, d hm, one, Pi.sub_apply]; ring
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (x := deg m) fun i => hm (mem_level.2 ((sub (supp i)).2 _ (mod_cast size_pos m) rfl)), mul_zero]
  have eq := ((p.add p'.neg).add (pairs_terms t (a - a') (upTo k x))).2
  have := (congrArg norm eq).ge.trans (norm_integral_le_of_norm_le ((second_moment t).const_mul (2 * (C' / H)))
    ((hC H hH x hx U a a' L L' h).mono fun t ht => by
      rw [add_conj, norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_two, ← mul_assoc, mul_assoc 2 (C' / H)]; gcongr))
  rw [e, integral_const_mul, norm_mul, show ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi by simp] at this
  refine le_of_mul_le_mul_right ?_ κ
  rw [← norm_mul]
  generalize (∑ m ∈ level n, (a m - a' m) / (m.2 : ℕ)) * _ = z at this
  have tri := norm_add_le_of_le (norm_sub_le (r + -r' + z) r) (le_refl ‖r'‖)
  rw [show r + -r' + z - r + r' = z by ring] at tri
  rw [id, mul_div_right_comm] at large
  nlinarith [mul_le_mul_of_nonneg_left int hc, mul_le_mul_of_nonneg_right Real.two_le_pi (norm_nonneg (r + -r' + z)), norm_nonneg (r + -r' + z)]

end AutomorphicGLn.Converse.Error

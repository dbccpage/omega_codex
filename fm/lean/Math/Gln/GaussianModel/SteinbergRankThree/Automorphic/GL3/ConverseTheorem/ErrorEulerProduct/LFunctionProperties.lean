import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.FourierTransform

noncomputable section
namespace AutomorphicGLn.Converse.Error
open AutomorphicGLn.Statement Complex ComplexConjugate Filter MeasureTheory AutomorphicGLn.Input.Continuation

variable {k : Type} [Field k] [NumberField k] {η H H' c c' : ℝ} {U U' : Set ℝ} {a a' : Power k → ℂ} {L L' : ℂ → ℂ} {s : ℂ}

def term (a : Power k → ℂ) (s : ℂ) (n : Power k) : ℂ := a n / (n.2 : ℕ) * exp (-s * deg n)

def partialSum (a : Power k → ℂ) (x : ℝ) (s : ℂ) : ℂ := ∑ n ∈ upTo k x, term a s n

theorem partialSum_sub (a a' : Power k → ℂ) (x : ℝ) (s : ℂ) : partialSum (a - a') x s = partialSum a x s - partialSum a' x s := by
  simp [partialSum, term, sub_div, sub_mul]

theorem euler_eq (a : Power k → ℂ) (s : ℂ) : euler a s = exp (∑' n, term a s n) := by
  simp only [euler, term, size_cpow, neg_mul, exp_neg, ← div_eq_mul_inv, div_div]

theorem norm_term_le (a : Power k → ℂ) (s : ℂ) (n : Power k) : ‖term a s n‖ ≤ ‖a n‖ * Real.exp (-s.re * deg n) :=
  norm_mul_le_of_le (by rw [norm_div, norm_natCast]; exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 n.2.2))
    (by simp [norm_exp])

theorem pairs_congr {φ F G : ℝ → ℂ} {r : ℂ} (h : Pairs φ F r) (e : ∀ᵐ t, (F t).re = (G t).re) : Pairs φ G r := by
  have : (fun t => (F t + conj (F t)) * hat φ t) =ᵐ[volume] fun t => (G t + conj (G t)) * hat φ t :=
    e.mono fun t e => by simp only [add_conj, e]
  exact ⟨h.1.congr this, (integral_congr_ae this).symm.trans h.2⟩

structure IsGood (η H c : ℝ) (U : Set ℝ) (a : Power k → ℂ) (L : ℂ → ℂ) : Prop where
  coeff (n) : ‖a n‖ ≤ c * Real.exp ((1 / 2 - 3 * η) * deg n)
  eq (s : ℂ) : 3 / 2 < s.re → L s = exp (∑' n, term a s n)
  analytic : AnalyticOnNhd ℂ L {s | 1 / 2 - η ≤ s.re}
  bound (s : ℂ) : 1 / 2 - η ≤ s.re → ‖L s‖ ≤ Real.exp (H + c * (1 + ‖s‖))
  symm (s : ℂ) : |s.re - 1 / 2| < η → analyticOrderAt L (1 - conj s) = analyticOrderAt L s
  transform (φ) : IsTest φ → tsupport φ ⊆ U →
    ∃ r, Pairs φ (fun t => logDeriv L (1 / 2 + t * I)) r ∧ ‖r‖ ≤ c * ∫ x, ‖φ x‖

theorem ae_ne_zero_line (hη : 0 < η) (h : AnalyticOnNhd ℂ L {s | 1 / 2 - η ≤ s.re}) (ne : L 2 ≠ 0) :
    ∀ᵐ t : ℝ, L (1 / 2 + t * I) ≠ 0 := by
  have d := (h.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_halfSpace_re_ge _).isPreconnected).resolve_left
    fun e => ne (e (show 1 / 2 - η ≤ (2 : ℂ).re by rw [re_ofNat]; linarith))
  have c := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin (s := {s | L s = 0}) d)
  filter_upwards [(c.preimage (f := fun t : ℝ => 1 / 2 + t * I) fun _ _ e => by simpa using e).ae_notMem volume]
    with t ht e using ht ⟨e, by simpa using hη.le⟩

theorem isGood_one : IsGood η 0 0 U (0 : Power k → ℂ) 1 where
  coeff := by simp
  eq := by simp [term]
  analytic := analyticOnNhd_const
  bound := by simp
  symm s _ := by simp only [(analyticOrderAt_eq_zero (f := (1 : ℂ → ℂ))).2 (.inr one_ne_zero)]
  transform φ h _ := ⟨0, by simpa [Pi.one_def] using h.const 0, by simp⟩

namespace IsGood
variable (h : IsGood η H c U a L)
include h

theorem nonneg : 0 ≤ c :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.coeff (Classical.arbitrary _))) (Real.exp_pos _)

theorem mono (hH : H ≤ H') (hU : U' ⊆ U) : IsGood η H' c U' a L :=
  { h with bound := fun s hs => (h.bound s hs).trans (by gcongr), transform := fun φ t u => h.transform φ t (u.trans hU) }

variable (hη : 0 < η)
include hη

theorem ae_ne_zero : ∀ᵐ t : ℝ, L (1 / 2 + t * I) ≠ 0 :=
  ae_ne_zero_line hη h.analytic (h.eq 2 (by norm_num) ▸ exp_ne_zero _)

omit hη in
theorem analyticAt (hs : |s.re - 1 / 2| < η) : AnalyticAt ℂ L s ∧ AnalyticAt ℂ L (1 - conj s) := by
  have := abs_lt.1 hs
  constructor <;> apply h.analytic <;> simp only [Set.mem_ofPred_eq, sub_re, one_re, conj_re] <;> linarith

theorem differentiableAt (t : ℝ) : DifferentiableAt ℂ L (1 / 2 + t * I) :=
  (h.analyticAt (by simpa)).1.differentiableAt

theorem norm_term_le (s : ℂ) (n : Power k) : ‖term a s n‖ ≤ c * Real.exp (-(s.re - 1 / 2) * deg n) := by
  have := h.nonneg
  grw [Error.norm_term_le, h.coeff, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [deg_pos n])) this

variable [IsImaginaryQuadratic k]

theorem summable (hs : 3 / 2 < s.re) : Summable (term a s) :=
  ((summable_deg k (by linarith)).mul_left c).of_norm_bounded (h.norm_term_le hη s)

theorem mul (h' : IsGood η H' c' U a' L') : IsGood η (H + H') (c + c') U (a + a') (L * L') where
  coeff n := (norm_add_le_of_le (h.coeff n) (h'.coeff n)).trans_eq (add_mul _ _ _).symm
  eq s hs := by
    rw [Pi.mul_apply, h.eq s hs, h'.eq s hs, ← exp_add, ← (h.summable hη hs).tsum_add (h'.summable hη hs)]
    simp only [term, Pi.add_apply, add_div, add_mul]
  analytic := h.analytic.mul h'.analytic
  bound s hs := (norm_mul_le_of_le (h.bound s hs) (h'.bound s hs)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  symm s hs := by
    have x := h.analyticAt hs
    have y := h'.analyticAt hs
    rw [analyticOrderAt_mul x.1 y.1, analyticOrderAt_mul x.2 y.2, h.symm s hs, h'.symm s hs]
  transform φ t u := by
    obtain ⟨r, p, b⟩ := h.transform φ t u
    obtain ⟨r', p', b'⟩ := h'.transform φ t u
    refine ⟨_, pairs_congr (p.add p') ?_, (norm_add_le_of_le b b').trans_eq (add_mul _ _ _).symm⟩
    filter_upwards [h.ae_ne_zero hη, h'.ae_ne_zero hη] with t x y
    exact congrArg re (logDeriv_mul _ x y (h.differentiableAt hη t) (h'.differentiableAt hη t)).symm

end IsGood

def clear (bad : Finset ℕ) : Set ℝ := {x | 1 / 2 < x ∧ ∀ p ∈ bad, p.Prime → ∀ j : ℕ, x ≠ j * Real.log p}

theorem eventually_eq_size (n : Power k) : ∀ᶠ x in nhds (deg n), ∀ m : ℕ, 0 < m → x = Real.log m → m = size n := by
  filter_upwards [Metric.tendsto_nhds.1 (Real.continuous_exp.tendsto (deg n)) 1 one_pos] with x hx m hm e
  rw [e, exp_deg, Real.exp_log (mod_cast hm), Nat.dist_cast_real] at hx
  exact not_not.1 fun ne => hx.not_ge (Nat.pairwise_one_le_dist ne)

theorem clear_mem_nhds {bad : Finset ℕ} {n : Power k} (hn : below n.1 ∉ bad) : clear bad ∈ nhds (deg n) := by
  filter_upwards [eventually_eq_size n,
    lt_mem_nhds (show 1 / 2 < deg n by linarith [log_two_le_deg n, Real.log_two_gt_d9])] with x hx l
  refine ⟨l, fun p m hp j e => hn ?_⟩
  have e := hx (p ^ j) (pow_pos hp.pos _) (by simpa using e)
  have : below n.1 ∣ p ^ j := by rw [e, below_eq_minFac]; exact Nat.minFac_dvd _
  rwa [Nat.prime_eq_prime_of_dvd_pow (prime_below _) hp this]

end AutomorphicGLn.Converse.Error

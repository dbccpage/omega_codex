import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LandauLemma
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.FejerKernel

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open AutomorphicGLn.Statement Filter Topology Real Metric ComplexConjugate
open Complex (I)
open scoped Nat

variable {k : Type} [Field k] [NumberField k] {a b c : Power k → ℂ}

def weight (l : ℕ) (n : Power k) : ℝ := log (ResidueFieldSize n.1) * deg n ^ l * exp (-2 * deg n) / l !

theorem weight_nonneg (l : ℕ) (n : Power k) : 0 ≤ weight l n := by have := deg_pos n; unfold weight; positivity

def pair (a b : Power k → ℂ) (l : ℕ) : ℂ := ∑' n, weight l n * (a n * conj (b n))

def energy (a : Power k → ℂ) (l : ℕ) : ℝ := ∑' n, weight l n * ‖a n‖ ^ 2

def HasEnergy (a : Power k → ℂ) : Prop := ∀ l, Summable fun n => weight l n * ‖a n‖ ^ 2

theorem energy_nonneg (a : Power k → ℂ) (l : ℕ) : 0 ≤ energy a l := tsum_nonneg fun n => mul_nonneg (weight_nonneg l n) (sq_nonneg _)

theorem pair_self (a : Power k → ℂ) (l : ℕ) : pair a a l = energy a l := by
  simp [pair, energy, Complex.ofReal_tsum, Complex.mul_conj']

theorem conj_pair (a b : Power k → ℂ) (l : ℕ) : conj (pair a b l) = pair b a l := by
  simp [pair, Complex.conj_tsum, mul_comm]

theorem norm_term_le (l : ℕ) {x : ℝ} (hx : 0 < x) (n : Power k) :
    ‖weight l n * (a n * conj (b n))‖ ≤ weight l n * ‖a n‖ ^ 2 / x + x * (weight l n * ‖b n‖ ^ 2) / 4 := by
  have := weight_nonneg l n
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg this, ← sub_nonneg]
  exact le_of_le_of_eq (b := weight l n * (‖a n‖ - x * ‖b n‖ / 2) ^ 2 / x) (by positivity) (by field_simp; ring)

namespace HasEnergy

theorem add (ha : HasEnergy a) (hb : HasEnergy b) : HasEnergy (a + b) := fun l =>
  (((ha l).add (hb l)).mul_left 2).of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg l n) (sq_nonneg _)) fun n => by
    have := weight_nonneg l n
    grw [Pi.add_apply, norm_add_le]
    linarith [mul_nonneg this (sq_nonneg (‖a n‖ - ‖b n‖))]

theorem summable (ha : HasEnergy a) (hb : HasEnergy b) (l : ℕ) : Summable fun n => weight l n * (a n * conj (b n)) :=
  (((ha l).div_const 1).add (((hb l).mul_left 1).div_const 4)).of_norm_bounded (norm_term_le l one_pos)

theorem norm_pair_le (ha : HasEnergy a) (hb : HasEnergy b) (l : ℕ) (x : ℝ) (hx : 0 < x) :
    ‖pair a b l‖ ≤ energy a l / x + x * energy b l / 4 :=
  tsum_of_norm_bounded (((ha l).hasSum.div_const x).add (((hb l).hasSum.mul_left x).div_const 4)) (norm_term_le l hx)

theorem add_pair (ha : HasEnergy a) (hb : HasEnergy b) (hc : HasEnergy c) (l : ℕ) : pair (a + b) c l = pair a c l + pair b c l := by
  simpa only [pair, Pi.add_apply, add_mul, mul_add] using (ha.summable hc l).tsum_add (hb.summable hc l)

theorem pair_add (ha : HasEnergy a) (hb : HasEnergy b) (hc : HasEnergy c) (l : ℕ) : pair c (a + b) l = pair c a l + pair c b l := by
  rw [← conj_pair, ha.add_pair hb hc, map_add, conj_pair, conj_pair]

end HasEnergy

theorem norm_dir_pow_sub_le (ha : Conv a 1) {Z : Multiset ℂ} (hZ : ∀ ρ ∈ Z, ρ.re < 1) {h : ℂ → ℂ} {δ c : ℂ} {r B : ℝ} (r0 : 0 < r)
    (hc : 1 < c.re) (H : ∀ s ∈ closedBall c r, AnalyticAt ℂ h s ∧ ‖h s‖ ≤ B ∧
      (1 < s.re → dir a s = δ * (s - 1)⁻¹ - (Z.map fun ρ => (s - ρ)⁻¹).sum + h s)) (l : ℕ) :
    ‖dir (fun n => a n * (deg n : ℂ) ^ l) c / (l !) - δ * (c - 1)⁻¹ ^ (l + 1) + (Z.map fun ρ => (c - ρ)⁻¹ ^ (l + 1)).sum‖ ≤ B / r ^ l := by
  have key (l : ℕ) : ∀ s ∈ ball c r ∩ {s | 1 < s.re}, dir (fun n => a n * (deg n : ℂ) ^ l) s =
      l ! * (δ * (s - 1)⁻¹ ^ (l + 1) - (Z.map fun ρ => (s - ρ)⁻¹ ^ (l + 1)).sum) + (-1) ^ l * deriv^[l] h s := by
    induction l with
    | zero => exact fun s hs => by simpa using (H s (ball_subset_closedBall hs.1)).2.2 hs.2
    | succ l ih =>
      intro s hs
      have one {ρ : ℂ} (hρ : ρ.re ≤ 1) : HasDerivAt (fun s => (s - ρ)⁻¹ ^ (l + 1)) (-(l + 1) * (s - ρ)⁻¹ ^ (l + 1 + 1)) s := by
        refine ((((hasDerivAt_id' s).sub_const ρ).fun_inv (sub_ne_zero.2 ?_)).fun_pow (l + 1)).congr_deriv ?_
        · rintro rfl; exact hρ.not_gt hs.2
        · generalize s - ρ = y; push_cast; ring
      have all (W : Multiset ℂ) (hW : ∀ ρ ∈ W, ρ.re < 1) : HasDerivAt (fun s => (W.map fun ρ => (s - ρ)⁻¹ ^ (l + 1)).sum)
          (-(l + 1) * (W.map fun ρ => (s - ρ)⁻¹ ^ (l + 1 + 1)).sum) s := by
        induction W using Multiset.induction_on with
        | empty => simpa using hasDerivAt_const s (0 : ℂ)
        | cons ρ W ih =>
          simpa only [Multiset.map_cons, Multiset.sum_cons, mul_add] using
            (one (hW ρ (by simp)).le).fun_add (ih fun ρ h => hW ρ (by simp [h]))
      have dh := (AnalyticOnNhd.iterated_deriv (fun s hs => (H s hs).1) l s (ball_subset_closedBall hs.1)).differentiableAt.hasDerivAt
      have := ((ha.mul_pow l).hasDerivAt hs.2).unique
        ((((((one (ρ := 1) le_rfl).const_mul δ).fun_sub (all Z hZ)).const_mul (l ! : ℂ)).fun_add (dh.const_mul ((-1) ^ l))).congr_of_eventuallyEq
          (((isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)).eventually_mem hs).mono ih))
      simp only [mul_assoc, ← pow_succ] at this
      rw [Function.iterate_succ_apply', Nat.factorial_succ]
      push_cast; linear_combination -this
  have cauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l r0
    ((AnalyticOnNhd.differentiableOn fun s hs => (H s hs).1).diffContOnCl_ball le_rfl) fun s hs => (H s (sphere_subset_closedBall hs)).2.1
  have f0 : (l ! : ℂ) ≠ 0 := mod_cast l.factorial_ne_zero
  rw [key l c ⟨mem_ball_self r0, hc⟩, add_div, mul_div_cancel_left₀ _ f0, show ∀ x y z : ℂ, x - y + z - x + y = z from fun _ _ _ => by ring,
    ← iteratedDeriv_eq_iterate, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity)]
  simpa [mul_div_assoc] using cauchy

variable {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)

def twisted (σ : F.Form) (t : ℝ) : Power k → ℂ := shift (F.seq σ) (-(t * I))

theorem term_twisted (σ τ : F.Form) (t t' : ℝ) (l : ℕ) (n : Power k) : weight l n * (twisted σ t n * conj (twisted τ t' n)) =
    shift (fun n => naive F σ τ n * (deg n : ℂ) ^ l) (2 + (t' - t : ℝ) * I) n / l ! := by
  simp only [shift, twisted, weight, naive, mangoldt, map_mul, ← Complex.exp_conj, neg_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [show -(2 + (t' - t : ℝ) * I) * deg n = (-2 * deg n : ℝ) + t * I * deg n + t' * -I * deg n by push_cast; ring,
    Complex.exp_add, Complex.exp_add]
  push_cast; ring

def AreZeros (σ τ : F.Form) (Z : Multiset ℂ) : Prop := ∀ ρ ∈ Z, ρ.re < 1 ∧ Z.count ρ ≤ analyticOrderNatAt (P.L σ τ) ρ

structure HasPairs (S : Set F.Form) (Y q μ B : ℝ) : Prop where
  energy : ∀ σ ∈ S, ∀ t, HasEnergy (twisted σ t)
  isNeg : ∀ σ ∈ S, ∀ τ ∈ S, ∀ t t' : ℝ, |t| ≤ Y → |t'| ≤ Y → ∀ Z : Multiset ℂ, Z.card ≤ 2 → AreZeros P σ τ Z →
    ∃ W, IsNeg q μ B (fun l => pair (twisted σ t) (twisted τ t') l - pole σ τ * (2 + (t' - t : ℝ) * I - 1)⁻¹ ^ (l + 1) +
      (Z.map fun ρ => (2 + (t' - t : ℝ) * I - ρ)⁻¹ ^ (l + 1)).sum) W

theorem norm_inv_le_one {z : ℂ} (h : 1 ≤ z.re) : ‖z⁻¹‖ ≤ 1 := norm_inv z ▸ inv_le_one_of_one_le₀ (h.trans (Complex.re_le_norm z))

theorem exists_hasPairs [IsImaginaryQuadratic k] (K : ℕ) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 1, ∀ᶠ Y in atTop, ∀ μ ≥ 0, HasPairs P (F.small K Y) Y q μ (C * log Y) := by
  obtain ⟨r, ⟨r1, hr⟩, C, C0, H⟩ := exists_naive P K
  have r0 := one_pos.trans r1
  refine ⟨r⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ r1⟩, C * r + 2, by nlinarith, ?_⟩
  filter_upwards [H, tendsto_log_atTop.eventually_ge_atTop 1] with Y H Y1 μ μ0
  refine ⟨fun σ hσ t l => ?_, fun σ hσ τ hτ t t' ht ht' Z₀ two hZ => ?_⟩
  · have := (((H σ hσ σ hσ).1.mul_pow l).summable (s := 2 + (t - t : ℝ) * I) (by simp)).div_const (l ! : ℂ)
    simp only [← term_twisted, Complex.mul_conj'] at this
    exact_mod_cast this
  obtain ⟨conv, H⟩ := H σ hσ τ hτ
  obtain ⟨Z, _, h, E, H⟩ := H (t' - t) (by linarith [abs_sub t' t])
  have c2 : (2 + (t' - t : ℝ) * I).re = 2 := by simp
  refine ⟨(Z - Z₀).map fun ρ => (2 + (t' - t : ℝ) * I - ρ)⁻¹, ?_, Multiset.forall_mem_map_iff.2 fun ρ m => ?_, fun l => ?_⟩
  · grw [Multiset.card_map, Multiset.card_le_card (Multiset.sub_le_self Z Z₀), E.card]
    gcongr; nlinarith
  · exact norm_inv_le_one (by rw [Complex.sub_re, c2]; linarith [(E.mem ρ (Multiset.mem_of_le (Multiset.sub_le_self _ _) m)).2.1])
  have main := norm_dir_pow_sub_le conv (fun ρ m => (E.mem ρ m).2.1) r0 (by rw [c2]; norm_num) H l
  rw [dir, ← tsum_div_const] at main
  simp only [← term_twisted] at main
  have far : ‖((Z₀ - Z).map fun ρ => (2 + (t' - t : ℝ) * I - ρ)⁻¹ ^ (l + 1)).sum‖ ≤ 2 * r⁻¹ ^ (l + 1) := by
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (r⁻¹ ^ (l + 1)) ?_).trans ?_)
    · simp only [Multiset.forall_mem_map_iff, norm_pow, norm_inv, ← dist_eq_norm']
      intro ρ m
      obtain ⟨lt, le⟩ := hZ ρ (Multiset.mem_of_le (Multiset.sub_le_self _ _) m)
      gcongr
      by_contra! near
      rw [analyticOrderNatAt, E.count ρ (mem_closedBall.2 (by linarith)) (.inr (by rintro rfl; simp at lt))] at le
      exact (Multiset.mem_sub.1 m).not_ge le
    · rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul]
      gcongr; exact mod_cast (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans two
  have e := congrArg (fun W => (W.map fun ρ => (2 + (t' - t : ℝ) * I - ρ)⁻¹ ^ (l + 1)).sum) (Multiset.union_comm Z Z₀)
  simp only [Multiset.union_def, Multiset.map_add, Multiset.sum_add] at e
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le main far).trans ?_)
  · simp only [Multiset.map_map, Function.comp_def, pair]; linear_combination e
  · grw [← show 0 ≤ μ * (l + 1) by positivity, add_zero, add_mul, ← le_mul_of_one_le_right two_pos.le Y1]
    rw [inv_pow]; exact le_of_eq (by field_simp; ring)

end AutomorphicGLn.Converse.Zeros

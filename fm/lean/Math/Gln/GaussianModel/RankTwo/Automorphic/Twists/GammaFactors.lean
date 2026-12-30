import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open scoped Real
variable {z w s μ : ℂ}

structure LogGamma where
  (g D : ℂ → ℂ) (C : ℕ)
  eq {z : ℂ} : 0 < z.re → Gammaℝ z = exp (g z)
  deriv {z : ℂ} : 0 < z.re → HasDerivAt g (D z) z
  le {z : ℂ} {R : ℝ} : 1 / 2 ≤ z.re → 2 ≤ R → ‖z‖ ≤ R → ‖D z‖ ≤ 36 * C * R.log + C
  sub {z w : ℂ} {x : ℝ} : 0 < x → 1 + x ≤ z.re → 1 + x ≤ w.re → ‖D w - D z‖ ≤ C / x * ‖w - z‖

instance : Nonempty LogGamma := by
  obtain ⟨a, d, B, A, m, b, e⟩ := gamma_mem (κ := 0) le_rfl
  obtain ⟨C, c⟩ := exists_nat_ge (max d ‖B‖)
  replace b ξ := (b ξ).trans (le_of_max_le_left c)
  exact ⟨fun s => arch k0 a s + B * s + A, fun s => arch k1 a s + B, C, fun p => by simpa using e _ p,
    fun p => ((hasDerivAt_archimedean_k0 m b p).add (hasDerivAt_const_mul B)).add_const A,
    fun p t l => norm_add_le_of_le (Conductor.norm_arch_le_mul_log m b p t l) (le_of_max_le_right c),
    fun p => (convex_halfSpace_re_ge _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s h => ((hasDerivAt_archimedean_k1 m b (by linarith [h.out])).add_const B).hasDerivWithinAt)
      fun s h => (norm_archimedean_k2_le b (by linarith [h.out])).trans (by gcongr; linarith [h.out])⟩

namespace LogGamma
variable (G : LogGamma)

theorem step (p : 0 < z.re) : G.D (z + 2) = G.D z + z⁻¹ := by
  have d {z : ℂ} (p : 0 < z.re) : HasDerivAt Gammaℝ (Gammaℝ z * G.D z) z :=
    G.eq p ▸ (G.deriv p).cexp.congr_of_eventuallyEq (((GaussianFoundations.HeckeCharacters₂.isOpen_re 0).eventually_mem p).mono fun _ => G.eq)
  have n := ne_zero_of_re_pos p
  have e := ((d (z := z + 2) (by simp; linarith)).comp_add_const z 2).unique
    (((((d p).fun_mul (hasDerivAt_id' z)).div_const 2).div_const (π : ℂ)).congr_of_eventuallyEq ((eventually_ne_nhds n).mono fun _ => Gammaℝ_add_two))
  have := Gammaℝ_ne_zero_of_re_pos p
  rw [Gammaℝ_add_two n] at e
  field_simp at e ⊢; linear_combination e

theorem steps (p : 0 < z.re) {H : ℝ} (q : 0 < H) (l : H ≤ z.im) (n : ℕ) : dist (G.D z) (G.D (z + 2 * n)) ≤ n / H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add_one, ← add_assoc, G.step (by simp; positivity)]
    grw [dist_triangle _ (G.D (z + 2 * n)), ih, dist_self_add_right, norm_inv, ← show H ≤ ‖z + 2 * n‖ from (im_le_norm _).trans' (by simpa)]
    simp [add_div]

theorem steady (p : 0 < μ.re) {k : ℕ} (big : 21 ≤ k) : ∀ᶠ B : ℝ in atTop, ∀ T ∈ Icc (B ^ k) (2 * B ^ k), ‖G.D (μ + T * I)‖ ≤ (36 * G.C * (k + 1) + 1) * B.log ∧
    ∀ y : ℝ, |y - T| ≤ 2 * B ^ 2 → ‖G.D (μ + y * I) - G.D (μ + T * I)‖ ≤ (2 * G.C + 4) / B ^ 9 := by
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop ‖μ‖, Real.tendsto_log_atTop.eventually_ge_atTop (G.C + 1)] with B five m lB T ⟨l, u⟩
  have one : 1 ≤ B := by linarith
  have B₀ := one_pos.trans_le one
  have b₁ : B ≤ B ^ 20 := le_self_pow₀ one (by simp)
  have b₂ : B ^ 2 ≤ B ^ 20 := pow_le_pow_right₀ one (by simp)
  have b₃ : B ^ 20 * 5 ≤ B ^ k := by grw [five, ← pow_succ, ← big]
  have high {y : ℝ} (h : |y - T| ≤ 2 * B ^ 2) := G.steps (z := μ + y * I) (H := B ^ 20) (by simpa) (by positivity)
    (by simp; linarith [abs_le.1 h, abs_le.1 (abs_im_le_norm μ)])
  have self : |T - T| ≤ 2 * B ^ 2 := by simp; positivity
  refine ⟨?_, fun y h => ?_⟩
  · have : B ^ k * 5 ≤ B ^ (k + 1) := by grw [five, pow_succ]
    grw [norm_le_norm_add_const_of_dist_le (high self 1), G.le (R := B ^ (k + 1)) (by simp; linarith) (by linarith), ← one.trans b₁]
    · simp; linarith
    grw [norm_add₃_le]; simp; rw [abs_of_nonneg] <;> linarith
  have x := one_le_pow₀ (n := 11) one
  have re (y : ℝ) : 1 + B ^ 11 ≤ (μ + y * I + 2 * ⌈B ^ 11⌉₊).re := by simp; linarith [Nat.le_ceil (B ^ 11)]
  grw [← dist_eq_norm, dist_triangle4_right _ _ (G.D (μ + y * I + 2 * ⌈B ^ 11⌉₊)) (G.D (μ + T * I + 2 * ⌈B ^ 11⌉₊)), high h, high self, dist_eq_norm,
    G.sub (by positivity) (re T) (re y), add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, norm_real, Real.norm_eq_abs, h,
    Nat.ceil_le_two_mul (by linarith)]
  field_simp; linarith

end LogGamma

variable {ι : Type} [Fintype ι] {r : ℝ} {ν : ι → ℂ}

def gamma (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := exp (r * s) * ∏ i, Gammaℝ (s + ν i)

def ratio (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := conj (gamma r ν (1 - conj s)) * (gamma r ν s)⁻¹

theorem mild_inv (r) (ν : ι → ℂ) : Mild fun s => (gamma r ν s)⁻¹ :=
  ((Mild.prod .univ fun i => mild_gammaℝ.translate (ν i)).mul (.exp (-r))).congr fun s => by simp [gamma, exp_neg]

theorem gamma_eq (G : LogGamma) (h : ∀ i, -1 / 2 < (ν i).re) (l : 1 / 2 ≤ s.re) : gamma r ν s = exp (r * s + ∑ i, G.g (s + ν i)) := by
  rw [gamma, exp_add, exp_sum, Finset.prod_congr rfl fun i _ => G.eq (by simp; linarith [h i])]

theorem ratio_le {M : ℝ} (h : ∀ i, 1 + ‖ν i‖ ≤ M) (e : s.re = -1 / 2) : ‖ratio r ν s‖ ≤ rexp (2 * r) * (M * (1 + |s.im|)) ^ Fintype.card ι := by
  rw [ratio, show 1 - conj s = s + 2 by apply Complex.ext <;> norm_num [e], norm_mul, norm_conj, ← norm_mul, gamma, gamma, mul_inv, mul_mul_mul_comm,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← exp_neg, ← exp_add, norm_mul, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  · simp [norm_exp]; linarith
  grw [norm_mul, norm_inv, inv_gammaℝ, add_right_comm, mul_left_comm, mul_inv_le_one, norm_add_le, norm_le_abs_re_add_abs_im s, e]
  norm_num; nlinarith [h i, norm_nonneg (ν i), abs_nonneg s.im]

theorem tame_gamma (h : -1 / 2 < μ.re) : Tame (fun s => conj (Gammaℝ (1 - conj s + μ))) (-1 / 2) (1 / 2) := by
  have d {z : ℂ} (p : 0 < z.re) : DifferentiableAt ℂ Gammaℝ z := by simpa using (differentiable_Gammaℝ_inv z).fun_inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos p))
  obtain ⟨M, m⟩ := (isCompact_Icc (a := 1 / 2 + μ.re) (b := 2 + μ.re)).exists_bound_of_continuousOn (f := fun x : ℝ => Gammaℝ x) fun x m =>
    ((d (by simp; linarith [m.1])).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  refine .of_le (differentiableOn_mirror (f := fun s => Gammaℝ (s + μ)) fun s m => (d (by simp; linarith [m.2])).comp _ (by fun_prop)) M 0 fun s ⟨l, u⟩ => ?_
  have : (1 - conj s + μ).re ∈ Icc (1 / 2 + μ.re) (2 + μ.re) := by simp; constructor <;> linarith
  generalize 1 - conj s + μ = z at *
  grw [zero_mul, Real.exp_zero, mul_one, ← m _ this, norm_conj]
  simp only [Gammaℝ, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  gcongr ?_ * ?_; simp
  grw [norm_gamma_le (by simp; linarith [this.1]), Real.le_norm_self (Real.Gamma _), ← norm_real, ← Gamma_ofReal]; simp

theorem exists_ratio_le (r) (ν : ι → ℂ) : ∃ M ≥ 1, ∀ s : ℂ, s.re = -1 / 2 → ‖ratio r ν s‖ ≤ M * (1 + |s.im|) ^ Fintype.card ι := by
  obtain ⟨M, m⟩ := Finite.exists_le fun i => 1 + ‖ν i‖
  exact ⟨max (rexp (2 * r) * M ^ Fintype.card ι) 1, by simp, fun s e => by grw [ratio_le m e, ← le_max_left, mul_pow, mul_assoc]⟩

theorem slow_ratio (h : ∀ i, -1 / 2 < (ν i).re) {ε : ℂ} (n : ‖ε‖ = 1) : Slow (fun s => ε * ratio r ν s) (-1 / 2) (1 / 2) := by
  obtain ⟨M, one, le⟩ := exists_ratio_le r ν
  refine Tame.slow (M := M) (k := Fintype.card ι) ?_ (by norm_num) (by linarith) fun s e => ?_
  · convert (Tame.of_mild ((Mild.const ε).mul ((Mild.exp (-r)).translate (-1)))).mul (.prod .univ fun i => tame_gamma (h i)) |>.mul (.of_mild (mild_inv r ν)) using 2
    simp [ratio, gamma, ← exp_conj]; ring_nf
  rw [norm_mul, n, one_mul]
  refine e.elim (le s) fun e => ?_
  grw [ratio, show 1 - conj s = s by apply Complex.ext <;> norm_num [e], ← one.le, ← abs_nonneg]; simpa using mul_inv_le_one

end Automorphic.Twists

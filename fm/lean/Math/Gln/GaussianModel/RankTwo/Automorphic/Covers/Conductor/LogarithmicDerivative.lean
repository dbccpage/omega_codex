import Gln.GaussianModel.Foundations.Motives.Conductors.HeckeDedekindZeros
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ZeroCount

noncomputable section
namespace Automorphic.Conductor
open Complex Set MeasureTheory NumberField GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement (Hecke)
variable {a g : ℝ → ℂ} {d M σ R : ℝ} {s : ℂ}

theorem integral_decay (p : 0 < σ) : ∫ ξ in Ioi (0 : ℝ), Real.exp (-σ * ξ) = σ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos p), neg_div_neg_eq]; simp

theorem norm_integral_decay (p : 0 < σ) (h : ∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖g ξ‖ ≤ M * Real.exp (-σ * ξ)) : ‖∫ ξ in Ioi 0, g ξ‖ ≤ M / σ :=
  (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 p).const_mul M) h).trans_eq (by rw [integral_const_mul, integral_decay p]; rfl)

theorem denom_ne_zero {ξ : ℝ} (p : 0 < ξ) : 1 - exp (-2 * ξ) ≠ 0 := by
  have : Real.exp (-2 * ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact_mod_cast (sub_pos.2 this).ne'

theorem dist_arch_add_two (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (p : 1 / 2 ≤ s.re) : dist (arch k1 a (s + 2)) (arch k1 a s) ≤ 2 * d := by
  rw [dist_eq_norm, arch, arch, ← integral_sub (dom_k1.integrable_mul m b (by simp; linarith)) (dom_k1.integrable_mul m b (by linarith))]
  refine (norm_integral_decay (M := d) one_half_pos (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ (h : 0 < ξ) => ?_)).trans (by linarith)
  have : k1 (s + 2) ξ - k1 s ξ = exp (-s * ξ) := by
    rw [k1, k1, ← sub_div, div_eq_iff (denom_ne_zero h), neg_add, add_mul, exp_add]; ring
  rw [← mul_sub, this]; refine norm_mul_le_of_le (b ξ) ?_
  rw [norm_exp, Real.exp_le_exp]; simp; nlinarith

theorem norm_arch_le_mul_log (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (p : 1 / 2 ≤ s.re) (two : 2 ≤ R) (le : ‖s‖ ≤ R) :
    ‖arch k1 a s‖ ≤ 36 * d * Real.log R := by
  have d0 := (norm_nonneg _).trans (b 0)
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (one_le_two.trans two) one_lt_two
  have h := GaussianFoundations.SlidingFunctions.Consequences.dist_arch_le m b (k + 2) (u := s + 2) (v := 1 + 2) le_rfl (by simp; linarith) (by norm_num)
    (by grw [dist_add_right, dist_le_norm_add_norm, norm_one]; rw [pow_succ] at hi; rw [pow_add]; linarith)
  rw [← dist_zero_right, show 0 = arch k1 a 1 by simp [arch, k1]]
  grw [dist_triangle4 _ (arch k1 a (s + 2)) (arch k1 a (1 + 2)), h, dist_comm, dist_arch_add_two m b p, dist_arch_add_two m b (by norm_num)]
  have l := Real.log_le_log (by positivity) lo
  rw [Real.log_pow] at l
  have : (4 * k + 14 : ℝ) ≤ 36 * Real.log R := by nlinarith [Real.log_le_log two_pos two, Real.log_two_gt_d9, k.cast_nonneg (α := ℝ)]
  push_cast; nlinarith

theorem exists_gammaℝ : ∃ a d c, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧ ∀ s : ℂ, 0 < s.re → HasDerivAt Gammaℝ (Gammaℝ s * (arch k1 a s + c)) s := by
  obtain ⟨a, d, B, A, m, b, e⟩ := gamma_mem (κ := 0) le_rfl
  simp only [add_zero] at e
  refine ⟨a, d, B, m, b, fun s p => ?_⟩
  refine (((((hasDerivAt_archimedean_k0 m b p).fun_add ((hasDerivAt_id' s).const_mul B)).add_const A).cexp).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_re 0).mem_nhds p) e)).congr_deriv ?_
  rw [e s p, mul_one]

variable {F : Type} [Field F] [NumberField F] {ψ φ : Hecke F}

def Within (ψ : Hecke F) (R : ℝ) : Prop := ∀ v, |ψ.t v| ≤ R ∧ |(ψ.n v : ℝ)| ≤ R

theorem Within.mono (h : Within ψ R) (le : R ≤ M) : Within ψ M := fun v => ⟨(h v).1.trans le, (h v).2.trans le⟩

theorem Within.div (h : Within ψ R) (k : Within φ R) : Within (ψ * φ⁻¹) (2 * R) := fun v => by
  simpa [two_mul, ← sub_eq_add_neg] using And.intro ((abs_sub _ _).trans (add_le_add (h v).1 (k v).1)) ((abs_sub _ _).trans (add_le_add (h v).2 (k v).2))

theorem eventually_within (ψ : Hecke F) : ∀ᶠ R in .atTop, Within ψ R :=
  Filter.eventually_all.2 fun _ => (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)

theorem Within.shift_le (h : Within ψ R) (two : 2 ≤ R) {v : InfinitePlace F} {i : ℕ} (m : i ∈ Finset.range v.mult) : ‖ψ.shift v + i‖ ≤ 3 * R := by
  have hi : (i : ℝ) ≤ 2 := mod_cast (Finset.mem_range.1 m).le.trans (by unfold InfinitePlace.mult; split_ifs <;> simp)
  have ho : (ψ.order v : ℝ) ≤ |(ψ.n v : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]; unfold Hecke.order; split_ifs <;> omega
  grw [norm_add_le, Hecke.shift, norm_div, div_le_self (norm_nonneg _) (by rw [Complex.norm_natCast]; exact v.one_le_mult), norm_sub_le]
  simp; linarith [(h v).1, (h v).2]

variable (F) in
theorem exists_gamma_le : ∃ C ≥ (0 : ℝ), ∀ (ψ : Hecke F) (R y : ℝ), 2 ≤ R → 4 ≤ y → Within ψ R →
    ‖logDeriv ψ.gamma y - logDeriv (1 : Hecke F).gamma y‖ ≤ C * min (R / y) (Real.log (y * R)) := by
  obtain ⟨a, d, c, m, b, e⟩ := exists_gammaℝ
  have d0 := (norm_nonneg _).trans (b 0)
  refine ⟨∑ v : InfinitePlace F, ∑ _ ∈ .range v.mult, 144 * d, by positivity, fun ψ R y two four w => ?_⟩
  have re (ψ : Hecke F) (v) (i : ℕ) : y ≤ (y + (ψ.shift v + i)).re := by simpa using add_nonneg (ψ.shift_re v) i.cast_nonneg
  have eq (ψ : Hecke F) : logDeriv ψ.gamma y = ∑ v : InfinitePlace F, ∑ i ∈ .range v.mult, (arch k1 a (y + (ψ.shift v + i)) + c) := by
    have p (v) (i : ℕ) : 0 < (y + (ψ.shift v + i)).re := by linarith [re ψ v i]
    have D (v) (i : ℕ) := (e _ (p v i)).comp_add_const
    unfold Hecke.gamma Hecke.gammaAt
    simp only [Finset.prod_sigma', Finset.sum_sigma']
    rw [logDeriv_fun_prod (f := fun (x : (_ : InfinitePlace F) × ℕ) s => Gammaℝ (s + (ψ.shift x.1 + x.2)))
      (fun x _ => Gammaℝ_ne_zero_of_re_pos (p x.1 x.2)) fun x _ => (D x.1 x.2).differentiableAt]
    exact Finset.sum_congr rfl fun x _ => by rw [logDeriv_apply, (D _ _).deriv, mul_div_cancel_left₀ _ (Gammaℝ_ne_zero_of_re_pos (p _ _))]
  simp only [eq, ← Finset.sum_sub_distrib, Finset.sum_mul, add_sub_add_right_eq_sub]
  refine norm_sum_le_of_le _ fun v _ => norm_sum_le_of_le _ fun i h => ?_
  have w' : Within (1 : Hecke F) R := fun v => by simp; linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]; refine le_min ?_ ?_
  · grw [(convex_halfSpace_re_ge y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := d / (y / 24)) (f := arch k1 a)
      (fun (s : ℂ) (h : _ ≤ s.re) => (hasDerivAt_archimedean_k1 m b (by linarith)).hasDerivWithinAt)
      (fun (s : ℂ) (h : _ ≤ s.re) => (norm_archimedean_k2_le b (by linarith)).trans (by gcongr; linarith)) (re 1 v i) (re ψ v i),
      add_sub_add_left_eq_sub, norm_sub_le, w.shift_le two h, w'.shift_le two h]
    exact le_of_eq (by ring)
  · have le {ψ : Hecke F} (w : Within ψ R) := norm_arch_le_mul_log (s := y + (ψ.shift v + i)) (R := (y * R) ^ 2) m b (by linarith [re ψ v i])
      (by grw [← four, ← two]; norm_num)
      (by grw [norm_add_le, w.shift_le two h, Complex.norm_of_nonneg (by linarith), sq]; nth_grw 2 [← four, ← two]; nlinarith)
    grw [norm_sub_le, le w, le w', Real.log_pow]; push_cast; linarith

end Automorphic.Conductor

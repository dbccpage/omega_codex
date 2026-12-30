import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Formula
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.EulerFactors.LFunctions.SparseMultiplicities

noncomputable section
namespace AutomorphicGLn.Input.Continuation
open Complex Filter Topology Set MeasureTheory GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun

variable {a : ℝ → ℂ} {n : ℝ → ℕ} {d : ℝ} {s z : ℂ}

theorem norm_one_add_le (v : ℂ) : ‖1 + v‖ ≤ Real.exp (v.re + ‖v‖ ^ 2 / 2) := by
  have e : ‖1 + v‖ ^ 2 = 1 + 2 * v.re + ‖v‖ ^ 2 := by simp [Complex.sq_norm, normSq_apply]; ring
  grw [← Real.add_one_le_exp]
  nlinarith [sq_nonneg (‖1 + v‖ - 1)]

theorem norm_elem_le (hz : z.im ≠ 0) (γ : ℝ) (u : ℂ) :
    ‖elem γ u‖ ≤ Real.exp ((logElem γ z + (u - z) * pole γ z).re + ‖(u - z) / (z - γ)‖ ^ 2 / 2) := by
  have := sub_ne (γ := γ) hz
  have l : lin γ u = (1 + (u - z) / (z - γ)) * exp (log (lin γ z)) := by
    rw [exp_log (slitPlane_ne_zero (lin_mem hz))]
    unfold lin
    split_ifs with h
    · field_simp; simp [h, mul_comm]
    · have : (γ : ℂ) ≠ 0 := mod_cast h
      field_simp; ring
  rw [elem, l, norm_mul, norm_mul, norm_exp, norm_exp,
    show logElem γ z + (u - z) * pole γ z = (u - z) / (z - γ) + log (lin γ z) + u / γ by unfold logElem pole; ring]
  grw [norm_one_add_le]
  simp only [← Real.exp_add, add_re, Real.exp_le_exp]; linarith

theorem hasSum_density (hn : Sparse fun γ => n γ) (t : ℝ) : HasSum (fun γ => n γ / (1 + (γ - t) ^ 2)) (density n t) :=
  Summable.hasSum (by simpa [Function.comp_def] using (hn.shift (-t)).summable.comp_injective (sub_left_injective (b := t)))

theorem norm_product_le (hn : Sparse fun γ => n γ) {u : ℂ} (hz : z.im ≤ -1) (hu : ‖u - z‖ ≤ 2) :
    ‖product (fun γ => n γ) u‖ ≤
      Real.exp ((logProd (fun γ => n γ) z + (u - z) * poles (fun γ => n γ) z).re + 2 * density n z.re) := by
  have h := ((hasSum_re ((hn.summable_mul small_logElem z).hasSum.add
    ((hn.summable_mul small_pole z).hasSum.mul_left (u - z)))).add ((hasSum_density hn z.re).mul_left 2)).rexp
  refine le_of_tendsto_of_tendsto' (Sparse.multipliable (n := fun γ => n γ) hn u).hasProd.norm h fun T =>
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun γ _ => ?_
  have : ‖(u - z) / (z - γ)‖ ^ 2 ≤ 2 ^ 2 / (1 + (γ - z.re) ^ 2) := by
    rw [norm_div, div_pow]; gcongr
    simp [Complex.sq_norm, normSq_apply]; nlinarith
  simp only [zpow_natCast, norm_pow, Function.comp]
  grw [norm_elem_le (z := z) (by linarith), this, ← Real.exp_nat_mul]
  refine le_of_eq (congrArg _ ?_)
  simp; ring

theorem norm_k2_mono {ξ : ℝ} (hξ : 0 < ξ) (h : z.re ≤ s.re) : ‖k2 s ξ‖ ≤ ‖k2 z ξ‖ := by
  simp only [k2, norm_div, norm_mul, norm_exp]; gcongr _ * Real.exp ?_ / _
  simp; gcongr

theorem exists_arch_bound (d : ℝ) : ∃ K, ∀ a : ℝ → ℂ, Measurable a → (∀ ξ, ‖a ξ‖ ≤ d) → ∀ s z : ℂ, 1 / 4 ≤ s.re →
    1 / 4 ≤ z.re → ‖s - z‖ ≤ 2 → ‖arch k0 a s - (s - z) * arch k1 a z - arch k0 a z‖ ≤ K := by
  set K := ∫ ξ in Ioi (0 : ℝ), d * ‖k2 (1 / 4) ξ‖
  refine ⟨K * 2 * 2, fun a hm ha s z hs hz h => ?_⟩
  have b2 (w : ℂ) (hw : 1 / 4 ≤ w.re) : ‖arch k2 a w‖ ≤ K :=
    norm_integral_le_of_norm_le ((dom_k2.integrable (by norm_num)).norm.const_mul d)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => norm_mul_le_of_le (ha ξ) (norm_k2_mono hξ (by simpa using hw)))
  have hK := (norm_nonneg _).trans (b2 s hs)
  have b1 (w : ℂ) (hw : 1 / 4 ≤ w.re) : ‖arch k1 a w - arch k1 a z‖ ≤ K * ‖w - z‖ :=
    (convex_halfSpace_re_ge (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (w : ℂ) (hw : 1 / 4 ≤ w.re) => (hasDerivAt_archimedean_k1 hm ha (by linarith)).hasDerivWithinAt) b2 hz hw
  have b0 := ((convex_halfSpace_re_ge (1 / 4)).inter (convex_closedBall z 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := K * 2) (x := z) (y := s)
    (fun w hw => ((hasDerivAt_archimedean_k0 hm ha (lt_of_lt_of_le (by norm_num) hw.1)).fun_sub
      (((hasDerivAt_id' w).sub_const z).mul_const (arch k1 a z))).hasDerivWithinAt)
    (fun w hw => by grw [one_mul, b1 w hw.1, mem_closedBall_iff_norm.1 hw.2]) ⟨hz, by simp⟩ ⟨hs, mem_closedBall_iff_norm.2 h⟩
  grw [h] at b0
  simpa using b0

theorem exists_series_bound {f : ℕ → ℂ} (hf : LSeriesSummable f 2) (d : ℝ) :
    ∃ K, ∀ g : ℕ → ℂ, (∀ k, ‖g k‖ ≤ d) → ∀ s : ℂ, 2 ≤ s.re → ‖LSeries (fun k => f k * g k) s‖ ≤ K := by
  refine ⟨_, fun g hg s hs => tsum_of_norm_bounded (hf.norm.mul_right d).hasSum fun k => ?_⟩
  rw [show LSeries.term (fun k => f k * g k) s k = LSeries.term f s k * g k by unfold LSeries.term; split_ifs <;> ring]
  exact norm_mul_le_of_le (LSeries.norm_term_le_of_re_le_re _ (by simpa) _) (hg k)

theorem exists_log_bound (d : ℝ) : ∃ K, ∀ a : ℝ → ℂ, (∀ ξ, ‖a ξ‖ ≤ d) → ∀ z h : ℂ, 2 ≤ z.re → ‖h‖ ≤ 2 →
    ‖LSeries (logCoeff a) z - h * LSeries (LSeries.logMul (logCoeff a)) z‖ ≤ K := by
  have h := abscissa_lt (a := 1) (d := 1) (s := 2) (by simp) (by simp)
  obtain ⟨K, hK⟩ := exists_series_bound (LSeriesSummable_of_abscissaOfAbsConv_lt_re h) d
  obtain ⟨K', hK'⟩ := exists_series_bound (LSeriesSummable_logMul_of_lt_re h) d
  refine ⟨K + 2 * K', fun a ha z h hz hh => norm_sub_le_of_le ?_ (norm_mul_le_of_le hh ?_)⟩
  · convert hK (fun k => a (Real.log k)) (fun _ => ha _) z hz using 3
    ext; simp only [logCoeff, Pi.one_apply, mul_one]
  · convert hK' (fun k => a (Real.log k)) (fun _ => ha _) z hz using 3
    ext; simp only [LSeries.logMul, logCoeff, Pi.one_apply, mul_one, mul_assoc]

variable {b : ℕ → ℂ} {p : ℕ} {δ : ℝ}

theorem summable_powers (hp : p.Prime) (hδ : 0 < δ) (d : ℝ) : Summable fun j : ℕ+ => d * ((p : ℝ) ^ (-δ)) ^ (j : ℕ) :=
  ((summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (neg_neg_of_pos hδ))).mul_left d).comp_injective PNat.coe_injective

theorem norm_power_le (hp : p.Prime) (hs : δ ≤ s.re) (j : ℕ) : ‖(p : ℂ) ^ (-(j : ℂ) * s)‖ ≤ ((p : ℝ) ^ (-δ)) ^ j := by
  rw [norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_mul_natCast (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (mod_cast hp.one_le) ?_
  simp; nlinarith [j.cast_nonneg (α := ℝ)]

theorem norm_term_le (hp : p.Prime) (hb : ∀ j, 0 < j → ‖b j‖ ≤ d) (hs : δ ≤ s.re) (j : ℕ+) :
    ‖b j / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)‖ ≤ d * ((p : ℝ) ^ (-δ)) ^ (j : ℕ) := by
  refine norm_mul_le_of_le ?_ (norm_power_le hp hs _)
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast j.2)).trans (hb j j.2)

def rest (P : Finset Nat.Primes) (b : ℕ → ℕ → ℂ) (a : ℝ → ℂ) (B A s : ℂ) : ℂ :=
  ∑ p ∈ P, loc (b p) p s - (arch k0 a s + B * s + A)

theorem exists_bound (d d' : ℝ) (P : Finset Nat.Primes) : ∃ c : ℝ, ∀ (a : ℝ → ℂ) (n : ℝ → ℕ) (b : ℕ → ℕ → ℂ) (B A : ℂ),
    LFun.Formula a d 0 (fun γ => n γ) → (∀ (p : Nat.Primes) (j), 0 < j → ‖b p j‖ ≤ d') →
    (∀ s : ℂ, 1 < s.re → logProd (fun γ => n γ) (up s) = LSeries (logCoeff a) s + arch k0 a s + B * s + A) →
    ∀ s : ℂ, 1 / 4 ≤ s.re → ‖product (fun γ => n γ) (up s) * exp (rest P b a B A s)‖ ≤ c * Real.exp (2 * density n s.im) := by
  obtain ⟨K₁, h₁⟩ := exists_arch_bound d
  obtain ⟨K₂, h₂⟩ := exists_log_bound d
  set K₃ := ∑ p ∈ P, ∑' j : ℕ+, d' * (((p : ℕ) : ℝ) ^ (-(1 / 4) : ℝ)) ^ (j : ℕ)
  refine ⟨Real.exp (K₂ + K₁ + K₃), fun a n b B A h hb e s hs => ?_⟩
  obtain ⟨z, hz, im, near⟩ : ∃ z : ℂ, 2 ≤ z.re ∧ z.im = s.im ∧ ‖s - z‖ ≤ 2 := ⟨s + 2, by simp; linarith, by simp, by simp⟩
  have z1 : 1 < z.re := by linarith
  have e' := ((h.sparse.hasDerivAt_logProd (up_im' z1)).comp z (hasDerivAt_up z)).unique
    (((((LSeries_hasDerivAt (abscissa_lt h.bound z1)).fun_add (hasDerivAt_archimedean_k0 h.measurable h.bound (by linarith))).fun_add
      ((hasDerivAt_id' z).const_mul B)).add_const A).congr_of_eventuallyEq (eventually_of_mem ((isOpen_re 1).mem_nhds z1) e))
  have sub : up s - up z = -I * (s - z) := by unfold up; ring
  have h₃ : ‖∑ p ∈ P, loc (b p) p s‖ ≤ K₃ := norm_sum_le_of_le _ fun p _ =>
    tsum_of_norm_bounded (summable_powers p.2 (by norm_num) d').hasSum (norm_term_le p.2 (hb p) hs)
  grw [norm_mul, norm_product_le h.sparse (z := up z) (by simp [up]; linarith) (by simpa [sub])]
  rw [show (up z).re = s.im by simp [up, im], norm_exp, ← Real.exp_add, ← Real.exp_add, add_right_comm, ← add_re]
  gcongr
  refine (re_le_norm _).trans (le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le
    (norm_sub_le_of_le (h₂ a h.bound z _ hz near) (h₁ a h.measurable h.bound s z hs (by linarith) near)) h₃))
  rw [sub, e z z1, rest]; linear_combination (s - z) * e'

end AutomorphicGLn.Input.Continuation

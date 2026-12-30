import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.HilbertTransform
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Mellin.InfinityType

noncomputable section

namespace SteinbergRankThree.Analysis.Second

open NumberField Filter MeasureTheory Complex Set ComplexConjugate Real
open Automorphic.Twists (Slow)
open Automorphic.Fourth.Mellin (raise raise_term primitive_raise archSize_raise one_le_archSize)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {ψ : Hecke F} {δ σ : ℝ}

theorem gauss_le (M : ℝ) (k : ℕ) : ∃ C ≥ 0, ∀ t, rexp (-t ^ 2) * ((1 + |t|) ^ k * rexp (M * (1 + |t|))) ≤ C * wt t := by
  refine ⟨rexp (M + (M + k + 2) ^ 2 / 4), exp_nonneg _, fun t => ?_⟩
  have a : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have b (k : ℕ) : (1 + |t|) ^ k ≤ rexp (k * |t|) := by grw [Real.exp_nat_mul, ← add_one_le_exp, add_comm]
  grw [wt, le_mul_inv_iff₀ (by positivity), a, b, b]
  simp only [← Real.exp_add, exp_le_exp, Nat.cast_ofNat]
  linarith [sq_abs t, sq_nonneg (|t| - (M + k + 2) / 2)]

theorem gauss_pow_le (k : ℕ) : ∃ C ≥ 0, ∀ t, rexp (-t ^ 2) * (1 + |t|) ^ k ≤ C * wt t := by simpa using gauss_le 0 k

theorem norm_gauss (s : ℂ) : ‖cexp (s ^ 2)‖ = rexp (s.re ^ 2) * rexp (-s.im ^ 2) := by
  simp [norm_exp, ← Real.exp_add, sq, sub_eq_add_neg]

def gaussianWeighted (G : ℂ → ℂ) (s : ℂ) : ℂ := cexp (s ^ 2) * G (1 / 2 + s)

theorem gaussianWeighted_mul_I (G) (t : ℝ) : gaussianWeighted G (t * I) = rexp (-t ^ 2) * G (1 / 2 + t * I) := by simp [gaussianWeighted, mul_pow]

theorem norm_damp_eq_gaussian_mul (G) (t : ℝ) : ‖gaussianWeighted G (t * I)‖ = rexp (-t ^ 2) * ‖G (1 / 2 + t * I)‖ := by simp [gaussianWeighted, norm_gauss]

theorem decays {G} (d : DifferentiableOn ℂ G {s | 0 < s.re}) (h : Slow G (1 / 2) (1 / 2 + σ)) : Decays σ (gaussianWeighted G) := by
  obtain ⟨M, _, k, m⟩ := h.bound
  obtain ⟨C, _, c⟩ := gauss_pow_le k
  refine ⟨.mul (by fun_prop) (d.comp (by fun_prop) fun s l => by simp at l ⊢; linarith), rexp (σ ^ 2) * M * C, by positivity, fun s ⟨l, u⟩ => ?_⟩
  grw [gaussianWeighted, norm_mul, norm_gauss, m _ (by simp [l, u]), mul_assoc _ C, ← c, u]
  apply le_of_eq; simp; ring

def head (Z : ℝ) (ψ : Hecke F) (s : ℂ) : ℂ := ∑ 𝔫 ∈ ideals F Z, A.coeff 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s

theorem decays_head (Z) : Decays σ (gaussianWeighted (head A Z ψ)) := by
  have : head A Z ψ = fun s => ∑ 𝔫 ∈ ideals F Z, A.coeff 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (0 : ℂ) * cexp (-s * Real.log 𝔫.absNorm) := by
    simp only [← term_add, zero_add]; rfl
  rw [this]; exact decays (by fun_prop) (.sum _ _ _)

def len (ψ : Hecke F) : ℝ := 1 + Real.log (cond ψ)

theorem one_le_cond (ψ : Hecke F) : 1 ≤ cond ψ := Automorphic.Fourth.Mellin.one_le_cond ψ

theorem one_le_len (ψ : Hecke F) : 1 ≤ len ψ := le_add_of_nonneg_right (log_nonneg (one_le_cond ψ))

theorem exists_norm_gaussianWeighted_le : ∃ k : ℕ, ∀ ψ : Hecke F, ψ.Primitive → ∀ t : ℝ, ‖gaussianWeighted (A.L ψ) (t * I)‖ ≤ rexp (-t ^ 2) * ((1 + |t|) ^ k * rexp (k * len ψ)) := by
  obtain ⟨k, h⟩ := A.bound
  refine ⟨k, fun ψ p t => ?_⟩
  have := one_le_cond ψ
  grw [norm_damp_eq_gaussian_mul, h ψ p _ (by simp), Real.exp_nat_mul, ← mul_pow, len, Real.exp_add, Real.exp_log (by positivity), ← add_one_le_exp 1]
  gcongr _ * ?_ ^ _
  simp; nlinarith [abs_nonneg t]

theorem height_le (p : 0 < δ) (C : ℝ) : ∃ E, ∀ ψ : Hecke F, ψ.Primitive → ∀ t : ℝ,
    C * (1 + |t|) * ‖gaussianWeighted (A.L ψ) (t * I)‖ ≤ δ * len ψ * (‖gaussianWeighted (A.L ψ) (t * I)‖ + E * wt t) := by
  obtain ⟨k, h⟩ := exists_norm_gaussianWeighted_le A
  obtain ⟨E, _, e⟩ := gauss_le (k * (C / δ)) (k + 1)
  refine ⟨|C| / δ * E, fun ψ q t => ?_⟩
  have o := one_le_len ψ
  have := wt_pos t
  obtain l | l := le_total (C * (1 + |t|)) (δ * len ψ)
  · grw [l]; gcongr; exact le_add_of_nonneg_right (by positivity)
  have : len ψ ≤ C / δ * (1 + |t|) := by rwa [div_mul_eq_mul_div, le_div_iff₀' p]
  calc _ ≤ δ * 1 * (0 + |C| / δ * (E * wt t)) := by
        nth_grw 1 [le_abs_self C]
        grw [← e, h ψ q, this, mul_assoc (k : ℝ)]
        generalize rexp (k * _) = y
        apply le_of_eq; field_simp; ring
    _ ≤ _ := by rw [mul_assoc _ E]; gcongr; positivity

theorem im_le (p : ψ.Primitive) (t ξ : ℝ) : |(conj (gaussianWeighted (A.L ψ) (t * I)) * gaussianWeighted (A.L ψ) ((t + ξ : ℝ) * I) * cexp (ξ * I * (A.κ ψ / 2 : ℝ))).im| ≤
    ‖(A.γ ψ t - A.γ ψ (t + ξ) : ℂ)‖ * (‖gaussianWeighted (A.L ψ) (t * I)‖ * ‖gaussianWeighted (A.L ψ) ((t + ξ : ℝ) * I)‖) := by
  have e (t : ℝ) : gaussianWeighted (A.L ψ) (t * I) = A.ε ψ * cexp (-(A.κ ψ * t) * I) * A.γ ψ t * conj (gaussianWeighted (A.L ψ) (t * I)) := by
    rw [gaussianWeighted_mul_I, map_mul, conj_ofReal, mul_left_comm]; congr 1; simpa only [Circle.coe_mul, Circle.coe_exp, ofReal_neg, ofReal_mul] using A.equation t p
  have k (z : ℂ) (a b : Circle) (h : a * z = b * conj z) : |z.im| ≤ ‖(a - b : ℂ)‖ * ‖z‖ := by
    rw [← norm_mul, sub_mul, h, ← mul_sub, norm_mul, norm_sub_rev, sub_conj]; simp; linarith [abs_nonneg z.im]
  refine (k _ (A.γ ψ t) (A.γ ψ (t + ξ)) ?_).trans_eq (by simp [norm_exp])
  have : cexp (-(A.κ ψ * (t + ξ : ℝ)) * I) * cexp (ξ * I * (A.κ ψ / 2 : ℝ)) = cexp (-(A.κ ψ * t) * I) * conj (cexp (ξ * I * (A.κ ψ / 2 : ℝ))) := by
    simp only [← exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I]; push_cast; ring_nf
  rw [map_mul, map_mul, conj_conj]
  conv_lhs => rw [e (t + ξ)]
  conv_rhs => rw [e t]
  linear_combination A.ε ψ * A.γ ψ t * A.γ ψ (t + ξ) * conj (gaussianWeighted (A.L ψ) (t * I)) * conj (gaussianWeighted (A.L ψ) ((t + ξ : ℝ) * I)) * this

theorem nearly_real (p : 0 < δ) : ∃ E, ∀ ψ : Hecke F, ψ.Primitive → ∀ t ξ : ℝ,
    |(conj (gaussianWeighted (A.L ψ) (t * I)) * gaussianWeighted (A.L ψ) (t * I + ξ * I) * cexp (ξ * I * (A.κ ψ / 2 : ℝ))).im| ≤
      |ξ| * δ * len ψ * (2 * (‖gaussianWeighted (A.L ψ) (t * I)‖ ^ 2 + ‖gaussianWeighted (A.L ψ) (t * I + ξ * I)‖ ^ 2) + E * (wt t + wt (t + ξ))) := by
  obtain ⟨C, c⟩ := A.lipschitz δ p
  obtain ⟨E, e⟩ := height_le A p |C|
  refine ⟨E ^ 2 / 2, fun ψ q t ξ => ?_⟩
  have o := one_le_len ψ
  have := one_le_archSize ψ 0
  have l : Real.log (archSize ψ 0) ≤ len ψ := le_add_of_nonneg_of_le zero_le_one
    (log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) (Automorphic.one_le_absNorm ψ.ne_bot)))
  have m : C * (1 + |t| + |t + ξ|) ≤ |C| * (1 + |t| + (1 + |t + ξ|)) := by gcongr <;> simp [le_abs_self]
  grw [← add_mul, ← ofReal_add, im_le A q, c ψ q, l, m, sub_add_cancel_left, abs_neg]
  have a := mul_le_mul_of_nonneg_left (e ψ q t) (show 0 ≤ |ξ| * ‖gaussianWeighted (A.L ψ) ((t + ξ : ℝ) * I)‖ by positivity)
  have b := mul_le_mul_of_nonneg_left (e ψ q (t + ξ)) (show 0 ≤ |ξ| * ‖gaussianWeighted (A.L ψ) (t * I)‖ by positivity)
  generalize ‖gaussianWeighted (A.L ψ) ((t + ξ : ℝ) * I)‖ = y at *
  generalize ‖gaussianWeighted (A.L ψ) (t * I)‖ = x at *
  have w (t) : wt t ^ 2 ≤ wt t := pow_le_of_le_one (wt_pos _).le (wt_le _) two_ne_zero
  grw [← w t, ← w (t + ξ)]
  have : 0 ≤ |ξ| * δ * len ψ * ((x - y) ^ 2 * (3 / 2) + (y - E * wt t) ^ 2 / 2 + (x - E * wt (t + ξ)) ^ 2 / 2) := by positivity
  linear_combination a + b + this

theorem tail_le : ∃ σ ≥ (0 : ℝ), ∃ C ≥ 0, ∀ ψ : Hecke F, ψ.Primitive → ∀ s : ℂ, σ ≤ s.re → ∀ Z > 0,
    ‖head A Z ψ (1 / 2 + s)‖ ≤ C ∧ ‖A.L ψ (1 / 2 + s) - head A Z ψ (1 / 2 + s)‖ ≤ C * rexp (-((s.re - σ) * Real.log Z)) := by
  classical
  obtain ⟨σ₀, h⟩ := A.hasSum
  obtain ⟨σ, z, l⟩ := exists_ge_ge 0 σ₀
  let φ : Hecke F := .power 0 ⊤ top_ne_bot
  let g (𝔫) := ‖A.coeff 𝔫 * φ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + σ : ℂ)‖
  have sg : Summable g := (h φ (φ.primitive_of_top rfl) _ (by simp; linarith)).summable.norm
  refine ⟨σ, z, ∑' 𝔫, g 𝔫, by positivity, fun ψ p s u Z z => ?_⟩
  have le (𝔫) : ‖A.coeff 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + s)‖ ≤ g 𝔫 * rexp (-((s.re - σ) * Real.log 𝔫.absNorm)) := by
    rw [show 1 / 2 + s = 1 / 2 + σ + (s - σ) by ring, term_add]
    simp only [g, norm_mul, norm_div, norm_exp, re_mul_ofReal, neg_re, sub_re, ofReal_re, neg_mul]
    gcongr
    obtain rfl | n := eq_or_ne 𝔫 0
    · simp only [map_zero, le_rfl]
    rw [φ.norm_eq 𝔫 n (Ideal.isCoprime_iff_sup_eq.2 (sup_top_eq _))]
    exact ψ.norm_le 𝔫
  rw [← sub_nonneg] at u
  refine ⟨(norm_sum_le_of_le _ fun 𝔫 _ => (le 𝔫).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)).trans
    (sg.sum_le_tsum _ fun _ _ => norm_nonneg _), ?_⟩
  · rw [exp_le_one_iff, neg_nonpos]; positivity
  refine ((h ψ p (1 / 2 + s) (by simp; linarith)).sub (hasSum_subtype_iff_indicator.1 ((ideals F Z).hasSum _))).norm_le_of_bounded
    (sg.hasSum.mul_right _) fun 𝔫 => ?_
  rw [indicator_apply, ← Series.coeff]
  split_ifs with m
  · rw [sub_self, norm_zero]; positivity
  obtain rfl | n := eq_or_ne 𝔫 0
  · simp only [map_zero, mul_zero, zero_div, sub_self, norm_zero]; positivity
  grw [sub_zero, le]; gcongr
  exact le_of_not_ge fun l => m (Automorphic.mem_ideals.2 ⟨n, l⟩)

theorem far (p : 0 < δ) (K : ℝ) : ∃ σ ≥ (1 : ℝ), ∃ E, ∀ ψ : Hecke F, ψ.Primitive → ∀ Z > 0, (3 / 2 + 4 * δ) * (len ψ - 1) ≤ Real.log Z →
    ∀ x ≤ -(2 * δ * len ψ), ∀ y ≤ (3 / 2 + 2 * δ) * len ψ + K, ∀ (t : ℝ) (s : ℂ), s.re = σ → rexp (δ * len ψ * σ) * (‖gaussianWeighted (A.L ψ) (t * I)‖ *
      (‖gaussianWeighted (A.L ψ) s - gaussianWeighted (head A Z ψ) s‖ * rexp (σ * y) + ‖gaussianWeighted (head A Z ψ) s‖ * rexp (σ * x))) ≤ E * wt t * wt s.im := by
  obtain ⟨σ₀, z, C₀, _, h⟩ := tail_le A
  obtain ⟨k, d⟩ := exists_norm_gaussianWeighted_le A
  obtain ⟨C₁, _, c₁⟩ := gauss_pow_le k
  obtain ⟨C₂, _, c₂⟩ := gauss_pow_le 0
  simp only [pow_zero, mul_one] at c₂
  obtain ⟨σ, o, l, u⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop σ₀).and (eventually_ge_atTop ((k + σ₀ * (3 / 2 + 4 * δ)) / δ)))).exists
  rw [div_le_iff₀ p] at u
  refine ⟨σ, o, C₀ * C₁ * C₂ * rexp (σ ^ 2) * (rexp ((σ - σ₀) * (3 / 2 + 4 * δ) + σ * K) + rexp 0), fun ψ q Z pz lz x lx y ly t s e => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ψ q s (e ▸ l) Z pz
  have := one_le_len ψ
  have := wt_pos t
  have := wt_pos s.im
  replace u := mul_le_mul_of_nonneg_left u (show 0 ≤ len ψ by positivity)
  have a : δ * len ψ * σ + k * len ψ + -((σ - σ₀) * Real.log Z) + σ * y ≤ (σ - σ₀) * (3 / 2 + 4 * δ) + σ * K := by
    linear_combination u + mul_le_mul_of_nonneg_left lz (sub_nonneg.2 l) + σ * ly
  have b : δ * len ψ * σ + k * len ψ + σ * x ≤ 0 := by
    linear_combination u + σ * lx + len ψ * (3 / 2 + 4 * δ) * z.le
  grw [d ψ q, gaussianWeighted, gaussianWeighted, ← mul_sub, norm_mul, norm_mul, norm_gauss, h₁, h₂, e, ← mul_assoc (rexp (-t ^ 2)), c₁, c₂, ← a, ← b]
  simp only [Real.exp_add]; apply le_of_eq; ring

theorem gaussian_le (p : 0 < δ) : ∃ C > (0 : ℝ), ∀ ψ : Hecke F, ψ.Primitive → ∀ Z ≥ cond ψ ^ (3 / 2 + 4 * δ),
    ∫ t : ℝ, ‖gaussianWeighted (A.L ψ) (t * I)‖ ^ 2 ≤ C * (1 + ∫ t : ℝ, ‖gaussianWeighted (head A Z ψ) (t * I)‖ ^ 2) := by
  obtain ⟨η, pos, core⟩ := exists_core
  obtain ⟨K, k⟩ := A.κ_le (4 * δ) (by positivity)
  obtain ⟨σ, o, E₁, right⟩ := far A p |K|
  obtain ⟨E₂, left⟩ := nearly_real A (δ := δ * η / 2) (by positivity)
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge E₁ (η / 2 * E₂)
  obtain ⟨C, c, h⟩ := core ((3 / 2 + 4 * δ + |K|) / δ) E
  refine ⟨C, c, fun ψ q Z z => ?_⟩
  have l := one_le_len ψ
  have := one_le_cond ψ
  have y : A.κ ψ / 2 ≤ (3 / 2 + 2 * δ) * len ψ + |K| := by unfold len; linarith [k ψ q, le_abs_self K, abs_nonneg K]
  refine h _ _ σ (δ * len ψ) (min (A.κ ψ / 2) (-(2 * δ * len ψ))) (A.κ ψ / 2) o (by positivity) (decays (A.holomorphic q) (A.slow q _))
    (decays_head A Z) ?_ (fun t ξ => ?_) fun t s e => ?_
  · obtain m | m := le_total (A.κ ψ / 2) (-(2 * δ * len ψ))
    · rw [min_eq_left m, sub_self, abs_zero]; positivity
    rw [min_eq_right m, abs_of_nonneg (sub_nonneg.2 m), mul_right_comm δ, mul_div_cancel₀ _ p.ne']
    linear_combination y + |K| * l
  · have := wt_pos t
    have := wt_pos (t + ξ)
    grw [left ψ q, ← e₂]; apply le_of_eq; ring
  · have := wt_pos t
    have := wt_pos s.im
    grw [← e₁]
    refine right ψ q Z (lt_of_lt_of_le (by positivity) z) ?_ _ (min_le_right _ _) _ y t s e
    rw [len, add_sub_cancel_left, ← log_rpow (by positivity)]; gcongr

theorem L_raise (p : ψ.Primitive) (τ : ℝ) : EqOn (A.L (raise ψ τ)) (fun s => A.L ψ (s + τ * I)) {s | 0 < s.re} := by
  have o (x) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have q := primitive_raise τ p
  obtain ⟨σ, h⟩ := A.hasSum
  have d : DifferentiableOn ℂ (fun s => A.L ψ (s + τ * I)) {s | 0 < s.re} := (A.holomorphic p).comp (by fun_prop) fun s l => by simpa using l
  refine ((A.holomorphic q).analyticOnNhd (o 0)).eqOn_of_preconnected_of_eventuallyEq (d.analyticOnNhd (o 0))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (max 1 (σ + 1) : ℝ)) (by simp) ?_
  filter_upwards [(o σ).mem_nhds (x := ((max 1 (σ + 1) : ℝ) : ℂ)) (by simp)] with s l
  exact (h _ q s l).unique (by simpa only [raise_term] using h ψ p (s + τ * I) (by simpa))

theorem poly_add (Z c) (ψ : Hecke F) (t u : ℝ) : poly Z c ψ (t + u) = poly Z (fun 𝔫 => c 𝔫 * cexp (-(u * I) * Real.log 𝔫.absNorm)) ψ t :=
  Finset.sum_congr rfl fun 𝔫 _ => by rw [ofReal_add, add_mul, ← add_assoc, term_add]; ring

theorem norm_exp_neg_mul_I_mul (u x : ℝ) : ‖cexp (-(u * I) * x)‖ = 1 := by simp [norm_exp]

@[fun_prop] theorem continuous_poly (Z c) (ψ : Hecke F) : Continuous (poly Z c ψ) := by
  unfold poly; simp only [term_add]; fun_prop

theorem integrable_mul_poly {w : ℝ → ℝ} (i : Integrable w) (Z c) (ψ : Hecke F) (T) : Integrable fun t => w t * ‖poly Z c ψ (T + t)‖ ^ 2 := by
  refine i.mul_bdd (c := (∑ 𝔫 ∈ ideals F Z, ‖c 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 : ℂ)‖) ^ 2) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t => ?_)
  grw [norm_pow, norm_norm, poly, norm_sum_le]
  simp only [term_add, norm_mul _ (cexp _), norm_exp_neg_mul_I_mul, mul_one, le_rfl]

theorem integrable_gauss : Integrable fun t : ℝ => rexp (-t ^ 2) := by simpa using integrable_exp_neg_mul_sq one_pos

instance hasSingle : HasSingle F where
  out {S} A δ p := by
    obtain ⟨C, c, h⟩ := gaussian_le A (δ := δ / 4) (by positivity)
    refine ⟨rexp 1 ^ 2 * C, by positivity, fun ψ q T Z z => ?_⟩
    have r := primitive_raise T q
    have i := (decays (A.holomorphic r) (A.slow r _)).integrable le_rfl
    specialize h _ r Z (by rwa [cond, archSize_raise, Automorphic.Fourth.Mellin.raise_𝔪, mul_div_cancel₀ _ four_ne_zero])
    trans rexp 1 ^ 2 * ∫ t in (0 : ℝ)..1, ‖gaussianWeighted (A.L (raise ψ T)) (t * I)‖ ^ 2
    · have := A.continuous_L q
      rw [← intervalIntegral.integral_const_mul]
      nth_rw 1 [← add_zero T]
      rw [← intervalIntegral.integral_comp_add_left]
      refine intervalIntegral.integral_mono_on zero_le_one (((this.comp (continuous_const_add T)).norm.pow 2).intervalIntegrable _ _)
        (i.const_mul _).intervalIntegrable fun t m => ?_
      rw [← mul_pow, norm_damp_eq_gaussian_mul, L_raise A q T (by simp), ← mul_assoc, ← Real.exp_add]
      grw [← one_le_exp (by nlinarith [m.1, m.2])]
      apply le_of_eq; push_cast; ring_nf
    grw [intervalIntegral.integral_of_le zero_le_one, setIntegral_le_integral i (.of_forall fun _ => sq_nonneg _), h, mul_assoc]
    gcongr _ * (_ * (_ + ?_))
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_mul_poly integrable_gauss ..) (.of_forall fun t => ?_)
    have : head A Z (raise ψ T) (1 / 2 + t * I) = poly Z A.coeff ψ (T + t) := by
      simp only [head, poly, raise_term]; push_cast; ring_nf
    simp only [norm_damp_eq_gaussian_mul, this, mul_pow]
    grw [pow_le_of_le_one (exp_nonneg _) (by simp [sq_nonneg]) two_ne_zero]

end SteinbergRankThree.Analysis.Second

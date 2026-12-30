import Gln.GaussianModel.SteinbergRankThree.Automorphic.SecondMoment.DyadicMoments
import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.EulerFactors

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter MeasureTheory Finset Real Module ComplexConjugate
open Complex (I)
open ENNReal (ofReal)
open Second (archSize_pos archSize_add)
open Sieve (part)
open Automorphic (mem_ideals absNorm_pos)
open Automorphic.Fourth (hsum)
open scoped ContDiff Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) {W : ℝ → ℂ} {ψ : Hecke F} {L C η : ℝ} {𝔡 𝔨 : Ideal (𝓞 F)}

theorem total_le {P P' : Hecke F → Prop} {f g} (z : 0 ≤ C) (h : ∀ ψ, Normal ψ → P ψ → P' ψ ∧ ∀ t, f ψ t ≤ C * g ψ t) : total P f ≤ ofReal C * total P' g := by
  rw [total, total, ← ENNReal.tsum_mul_left]
  gcongr with ψ
  by_cases n : Normal ψ ∧ P ψ
  swap; simp [n]
  obtain ⟨p, le⟩ := h ψ n.1 n.2
  simp only [n, p, and_self, ↓reduceIte, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul z]
  gcongr; apply le

structure IsWindow (W : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ W
  zero : ∀ x ∉ Set.Icc (1.4 : ℝ) 1.6, W x = 0

def mirror (W : ℝ → ℂ) (x : ℝ) : ℂ := conj (W (3 - x))

def kernel (W : ℝ → ℂ) (ξ : ℝ) : ℝ := ‖transform W ξ‖ * (1 + |ξ|) ^ 2

def major (W : ℝ → ℂ) (L : ℝ) (ψ : Hecke F) (t : ℝ) : ℝ := ∫ ξ, kernel W ξ * ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖

theorem kernel_nonneg (W ξ) : 0 ≤ kernel W ξ := by unfold kernel; positivity

theorem major_nonneg (W L ψ t) : 0 ≤ major A W L ψ t := by unfold major kernel; positivity

theorem transform_mirror (ξ : ℝ) : transform (mirror W) ξ = Complex.exp (ξ * (3 : ℝ) * I) * conj (transform W ξ) := transform_reflect 3 ξ

theorem major_mirror : major A (mirror W) = major A W := by ext; simp [major, kernel, transform_mirror, Complex.norm_exp]

theorem norm_exp_sub (x y : ℝ) : ‖Complex.exp (x * I) - Complex.exp (y * I)‖ ≤ |x - y| := by
  simpa [circleMap, dist_eq_norm] using (lipschitzWith_circleMap 0 1).dist_le_mul x y

namespace IsWindow

variable (w : IsWindow W)
include w

theorem compact : HasCompactSupport W := .intro isCompact_Icc w.zero

protected theorem mirror : IsWindow (mirror W) := ⟨Complex.conjCLE.contDiff.comp (w.smooth.comp (by fun_prop)), fun x h => by
  simpa [mirror] using w.zero (3 - x) fun ⟨_, _⟩ => h ⟨by linarith, by linarith⟩⟩

theorem continuous : Continuous (kernel W) := (continuous_transform w.smooth.continuous w.compact).norm.mul (by fun_prop)

theorem integrable {f : ℝ → ℝ} (c : Continuous f) (C) (k : ℕ) (le : ∀ ξ, ‖f ξ‖ ≤ C * (1 + |ξ|) ^ k) : Integrable fun ξ => kernel W ξ * f ξ := by
  obtain ⟨D, z, h⟩ := transform_le w.smooth w.compact (k + 4)
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (le 0)
  refine (integrable_inv_one_add_sq.const_mul (D * C)).mono' (w.continuous.mul c).aestronglyMeasurable (.of_forall fun ξ => ?_)
  grw [norm_mul, norm_of_nonneg (kernel_nonneg ..), kernel, le, h, show 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 by linarith [sq_abs ξ, abs_nonneg ξ]]
  exact le_of_eq (by field_simp; ring)

theorem integrable_L (p : ψ.Primitive) (l : 1 ≤ L) (t) (j : ℕ) : Integrable fun ξ => kernel W ξ * ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖ ^ j := by
  obtain ⟨M, z, k, le⟩ := (A.slow p (1 / 2)).bound
  refine w.integrable (((A.continuous_L p).comp (by fun_prop)).norm.pow j) ((M * (1 + |t|) ^ k) ^ j) (k * j) fun ξ => ?_
  have : 1 + |t + ξ / L| ≤ (1 + |t|) * (1 + |ξ|) := by
    grw [abs_add_le, abs_div, div_le_self (abs_nonneg _) (l.trans (le_abs_self _))]; nlinarith [abs_nonneg t, abs_nonneg ξ]
  replace le (u : ℝ) : ‖A.L ψ (1 / 2 + u * I)‖ ≤ M * (1 + |u|) ^ k := by simpa using le (1 / 2 + u * I)
  grw [norm_pow, norm_norm, le, this, pow_mul, ← mul_pow, mul_assoc, ← mul_pow]

theorem major_sq (p : ψ.Primitive) (l : 1 ≤ L) (t) :
    major A W L ψ t ^ 2 ≤ (∫ ξ, kernel W ξ) * ∫ ξ, kernel W ξ * ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖ ^ 2 := by
  have i := w.integrable_L A p l t
  suffices discrim (∫ ξ, kernel W ξ) (2 * major A W L ψ t) (∫ ξ, kernel W ξ * ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖ ^ 2) ≤ 0 by
    unfold discrim at this; linarith
  refine discrim_le_zero fun x => ?_
  have a := (i 0).mul_const (x * x)
  have b := ((i 1).const_mul 2).mul_const x
  simp only [pow_zero, mul_one, pow_one] at a b
  rw [major, ← integral_const_mul, ← integral_mul_const, ← integral_mul_const, ← integral_add a b, ← integral_add (a.fun_add b) (i 2)]
  exact integral_nonneg fun ξ => (mul_nonneg (kernel_nonneg W ξ) (sq_nonneg (x + ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖))).trans_eq (by ring)

theorem total_major {s : ℝ} (z : 0 ≤ s) : ∃ C ≥ 0, ∀ L ≥ 1, ∀ P (q : Hecke F → ℝ), (∀ ψ, 0 ≤ q ψ) →
    total P (fun ψ t => q ψ * major A W L ψ t ^ 2 / archSize ψ t ^ s) ≤ ofReal C * total P fun ψ t => q ψ * ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / archSize ψ t ^ s := by
  have k := kernel_nonneg W
  have c := w.continuous
  have o : 0 ≤ ∫ ξ, kernel W ξ := integral_nonneg k
  obtain ⟨N, n⟩ := exists_nat_ge s
  let K (ξ) := (∫ ξ, kernel W ξ) * (kernel W ξ * ((1 + |ξ|) ^ finrank ℚ F) ^ N)
  have i : Integrable K := (w.integrable (by fun_prop) 1 (finrank ℚ F * N) fun _ => by rw [norm_of_nonneg (by positivity), one_mul, pow_mul]).const_mul _
  have pos (ξ) : 0 ≤ K ξ := mul_nonneg o (mul_nonneg (k ξ) (by positivity))
  refine ⟨∫ ξ, K ξ, integral_nonneg pos, fun L l P q h => ?_⟩
  rw [total, total, ← ENNReal.tsum_mul_left]
  gcongr with ψ
  split_ifs with m
  swap; simp
  have p := m.1.1
  have := h ψ
  obtain ⟨f, e⟩ : ∃ f : ℝ → ℝ, ∀ t : ℝ, q ψ * ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / archSize ψ t ^ s = f t := ⟨_, fun _ => rfl⟩
  have mf : Measurable f := (funext e : _ = f) ▸
    (((A.continuous_L p).norm.fun_pow 2).measurable.const_mul (q ψ)).fun_div ((Second.continuous_archSize ψ).measurable.pow_const s)
  calc _ ≤ ∫⁻ t, ∫⁻ ξ, ofReal (K ξ) * ofReal (f (t + ξ / L)) := lintegral_mono fun t => ?_
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal i (.of_forall pos), ← lintegral_mul_const _ (by fun_prop)]
      simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right_eq_self fun t => ofReal (f t), e]
  have := archSize_pos ψ t
  grw [w.major_sq A p l, ← integral_const_mul, ← integral_const_mul, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal ((((w.integrable_L A p l t 2).const_mul _).const_mul _).div_const _) (.of_forall fun ξ =>
      div_nonneg (mul_nonneg (h ψ) (mul_nonneg o (mul_nonneg (k ξ) (sq_nonneg _)))) (by positivity))]
  refine lintegral_mono fun ξ => ?_
  have := k ξ
  have := archSize_pos ψ (t + ξ / L)
  have le : archSize ψ (t + ξ / L) ^ s ≤ archSize ψ t ^ s * ((1 + |ξ|) ^ finrank ℚ F) ^ N := by
    grw [archSize_add, abs_div, div_le_self (abs_nonneg _) (l.trans (le_abs_self _)), mul_rpow (by positivity) (by positivity), ← rpow_natCast _ N]
    gcongr; exact one_le_pow₀ (by simp)
  rw [← ENNReal.ofReal_mul (pos ξ)]
  simp only [K, ← e]
  generalize ∫ ξ, kernel W ξ = D at o
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_le_iff₀' (by positivity)] at le
  generalize t + ξ / L = u at *
  grw [← le]; exact le_of_eq (by field_simp)

theorem norm_integral_le (p : ψ.Primitive) (l : 1 ≤ L) {t} {f : ℝ → ℂ}
    (h : ∀ ξ, ∃ z ≤ C * (1 + |ξ|) ^ 2, ‖f ξ‖ = z * (‖transform W ξ‖ * ‖A.L ψ (1 / 2 + (t + ξ / L : ℝ) * I)‖)) : ‖∫ ξ, f ξ‖ ≤ C * major A W L ψ t := by
  rw [major, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (by simpa using (w.integrable_L A p l t 1).const_mul C) (.of_forall fun ξ => ?_)
  obtain ⟨z, le, e⟩ := h ξ
  grw [e, le, kernel]; exact le_of_eq (by ring)

theorem block_le (p : ψ.Primitive) (l : 1 ≤ L) (ℓ t) : ‖A.block (fun x => W ((x + ℓ) / L)) ψ t‖ ≤ major A W L ψ t ∧
    ‖A.block (fun x => W ((x + ℓ) / L)) ψ t - A.block (fun x => W (x / L)) ψ t‖ ≤ |ℓ / L| * major A W L ψ t := by
  obtain ⟨i, e⟩ := A.block_scale p w.smooth w.compact (one_pos.trans_le l) t
  obtain ⟨j, f⟩ := A.block_scale (W := fun x => W (x - -(ℓ / L))) p (w.smooth.comp (by fun_prop)) (w.compact.comp_homeomorph (.subRight _)) (one_pos.trans_le l) t
  simp only [transform_shift] at j f
  simp only [sub_neg_eq_add, ← add_div] at f
  rw [e, f, ← integral_sub j i]
  refine ⟨(w.norm_integral_le A p l fun ξ => ⟨1, ?_, by simp [Complex.norm_exp]⟩).trans_eq (one_mul _),
    w.norm_integral_le A p l fun ξ => ⟨_, (norm_exp_sub (ξ * -(ℓ / L)) 0).trans ?_, ?_⟩⟩
  · nlinarith [abs_nonneg ξ]
  · rw [sub_zero, mul_comm, abs_mul, abs_neg]; gcongr; nlinarith [abs_nonneg ξ]
  · simp only [← norm_mul]; congr 1; simp; ring

theorem block_mirror (B) (e : 0 < η) : ∀ᶠ L in atTop, ∀ ψ, InFamily S B (exp L) ψ → ∀ t, |t| ≤ B →
    |‖A.block (fun x => W (x / L)) ψ t‖ - ‖A.block (fun x => mirror W (x / L)) ψ t‖| ≤ η * major A W L ψ t := by
  obtain ⟨D, d, lip⟩ : ∃ D ≥ 0, ∀ Q ψ, InFamily S B Q ψ → ∀ t, |t| ≤ B → ∀ u, ‖(A.γ ψ (t + u) - A.γ ψ t : ℂ)‖ ≤ D * (1 + |u|) * |u| := by
    obtain ⟨C, h⟩ := A.lipschitz 1 one_pos
    refine ⟨∏ v : InfinitePlace F, (2 + |B| / v.mult) ^ v.mult + |C| * (1 + 2 * |B|), by positivity, fun Q ψ m t l u => ?_⟩
    have : archSize ψ 0 ≤ ∏ v : InfinitePlace F, (2 + |B| / v.mult) ^ v.mult := by
      simp only [archSize, m.even, Pi.zero_apply, Int.cast_zero, abs_zero, ite_self, add_zero, zero_sub, abs_neg, abs_div, Nat.abs_cast]
      gcongr ∏ v, (2 + ?_ / _) ^ _ with v; exact (m.frequency v).trans (le_abs_self _)
    grw [h ψ m.1, add_sub_cancel_left]
    gcongr ?_ * _
    replace l := l.trans (le_abs_self _)
    have c := le_abs_self C
    have z := abs_nonneg C
    generalize |C| = E at *
    grw [log_le_self (archSize_pos ψ 0).le, c, abs_add_le, l]
    nlinarith [abs_nonneg u, archSize_pos ψ 0, mul_nonneg z (abs_nonneg B)]
  filter_upwards [eventually_ge_atTop 1, tendsto_exp_atTop.eventually (A.κ_near B _ (half_pos e)),
    (tendsto_id.const_div_atTop D).eventually_le_const (half_pos e)] with L l κ (big : D / L ≤ _) ψ m t b
  have pos := one_pos.trans_le l
  obtain ⟨i, f⟩ := A.block_scale m.1 w.smooth w.compact pos t
  obtain ⟨j, g⟩ := A.block_scale m.1 w.mirror.smooth w.mirror.compact pos t
  let z : Circle := A.ε ψ * Circle.exp (-(A.κ ψ * t))
  have (x : ℂ) : ‖x‖ = ‖z * A.γ ψ t * conj x‖ := by simp
  grw [this (A.block (fun x => mirror W (x / L)) ψ t), abs_norm_sub_norm_le, f, g, ← integral_conj, ← integral_const_mul, ← integral_sub i]
  swap; exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp j).const_mul _
  refine w.norm_integral_le A m.1 l fun ξ => ⟨‖(Complex.exp ((-(A.κ ψ * (ξ / L)) : ℝ) * I) - Complex.exp ((-(ξ * 3) : ℝ) * I)) * A.γ ψ (t + ξ / L) +
    Complex.exp ((-(ξ * 3) : ℝ) * I) * (A.γ ψ (t + ξ / L) - A.γ ψ t)‖, ?_, ?_⟩
  · replace κ := log_exp L ▸ κ ψ m
    have k : -(A.κ ψ * (ξ / L)) - -(ξ * 3) = -((A.κ ψ - 3 * L) * (ξ / L)) := by field_simp; ring
    grw [norm_add_le, norm_mul, norm_mul, norm_exp_sub, lip _ ψ m t b, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe, k, abs_neg, abs_mul, κ,
      (div_le_iff₀ pos).1 big, abs_div, abs_of_pos pos]
    field_simp; nlinarith [abs_nonneg ξ, mul_nonneg (sq_nonneg |ξ|) (sub_nonneg.2 l)]
  rw [← Complex.norm_conj (A.L ..), ← norm_mul, ← norm_mul, ← Circle.norm_smul z (_ * _)]
  congr 1
  nth_rw 1 [A.equation _ m.1]
  simp only [transform_mirror, map_mul, Complex.conj_conj, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, mul_add, neg_add, Circle.exp_add,
    Circle.coe_mul, Circle.smul_def, smul_eq_mul, z, Circle.coe_exp]
  push_cast; ring_nf

end IsWindow

def cut (G : ℝ → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := A.coeff 𝔫 * G (log 𝔫.absNorm)

theorem poly_eq_hsum (b : Ideal (𝓞 F) → ℂ) {G : ℝ → ℂ} {y} (h : ∀ x > y, G x = 0) (ψ) (t : ℝ) :
    poly (exp y) (fun 𝔫 => b 𝔫 * G (log 𝔫.absNorm)) ψ t = hsum b ψ fun x => G x / Complex.exp (x * (1 / 2 + t * I)) := by
  refine (sum_congr rfl fun 𝔫 m => ?_).trans (tsum_eq_sum fun 𝔫 m => ?_).symm
  · rw [Complex.cpow_def_of_ne_zero (mod_cast (absNorm_pos (mem_ideals.1 m).1).ne'), ← Complex.natCast_log]; ring
  by_cases n : 𝔫 = ⊥
  exacts [by simp [n], by simp [h _ (not_le.1 (mt (mem_ideals_exp n).2 m))]]

theorem piece_le {G H : ℝ → ℂ} {y} (c : HasCompactSupport G) (c' : HasCompactSupport H) (g : ∀ x > y, G x = 0) (h : ∀ x > y, H x = 0)
    (d : 𝔡 ≠ ⊥) (k : 𝔨 ≠ ⊥) (u ψ t) : ∃ ℓ ≥ 0, ‖part (exp y) (cut A G) 𝔡 𝔨 ψ t - u * part (exp y) (cut A H) 𝔡 𝔨 ψ t‖ ≤ cost A 𝔡 * cost A 𝔨 *
      (‖A.block (fun x => G (x + (ℓ + log 𝔡.absNorm))) ψ t - u * A.block (fun x => H (x + (ℓ + log 𝔡.absNorm))) ψ t‖ / exp (ℓ / 2)) := by
  let K (x) := G (x + log 𝔡.absNorm) - u * H (x + log 𝔡.absNorm)
  have o := log_natCast_nonneg 𝔡.absNorm
  have z (x) (l : x > y - log 𝔡.absNorm) : K x = 0 := by simp [K, g _ (sub_lt_iff_lt_add.1 l), h _ (sub_lt_iff_lt_add.1 l)]
  obtain ⟨ℓ, p, le⟩ := (cost_bounded_coprime_shifted_coeff A d k).2 ψ (fun x => K x / Complex.exp (x * (1 / 2 + t * I)))
    ((c.sub (c'.mul_left (f := fun _ => u))).comp_homeomorph (.addRight (log 𝔡.absNorm))).mul_right
  refine ⟨ℓ, p, ?_⟩
  convert le using 2
  · simp only [← poly_eq_hsum _ z, exp_sub, exp_log (absNorm_pos d), part, poly, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun 𝔫 m => ?_
    simp only [Sieve.coprimeRestrict, cut, K, map_mul, Nat.cast_mul, log_mul (absNorm_pos d).ne' (absNorm_pos (mem_ideals.1 m).1).ne', add_comm (log 𝔡.absNorm)]
    split_ifs <;> ring
  rw [A.block_eq_poly (exp_pos y) fun x l => g _ (by linarith [log_exp y]), A.block_eq_poly (exp_pos y) fun x l => h _ (by linarith [log_exp y]),
    show exp (ℓ / 2) = ‖Complex.exp (ℓ * (1 / 2 + t * I))‖ by simp [Complex.norm_exp, div_eq_mul_inv], ← norm_div]
  refine congrArg _ ((congrArg (· / _) (.trans ?_ (poly_eq_hsum A.coeff (G := fun x => K (x + ℓ)) (y := y) (fun x l => z _ (by linarith)) ψ t))).trans ?_)
  · simp only [poly, mul_sum, ← sum_sub_distrib, K, add_assoc]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [hsum, ← tsum_div_const, Complex.ofReal_add, add_mul, Complex.exp_add, mul_div_assoc, div_div]

def dilatedBlockSum (W : ℝ → ℂ) (L : ℝ) (𝔡 𝔨 : Ideal (𝓞 F)) (ψ : Hecke F) (t : ℝ) : ℂ := part (exp (1.6 * L)) (cut A fun x => W (x / L)) 𝔡 𝔨 ψ t

namespace IsWindow

variable (w : IsWindow W)
include w

theorem scale (l : 1 ≤ L) : (HasCompactSupport fun x => W (x / L)) ∧ ∀ x > 1.6 * L, W (x / L) = 0 :=
  ⟨w.compact.comp_homeomorph (.mulRight₀ L⁻¹ (by positivity)), fun _ h => w.zero _ fun m => h.not_ge ((div_le_iff₀ (by positivity)).1 m.2)⟩

theorem norm_dilatedBlockSum_le (p : ψ.Primitive) (l : 1 ≤ L) (d : 𝔡 ≠ ⊥) (k : 𝔨 ≠ ⊥) (t) : ‖dilatedBlockSum A W L 𝔡 𝔨 ψ t‖ ≤ cost A 𝔡 * cost A 𝔨 * major A W L ψ t := by
  obtain ⟨c, z⟩ := w.scale l
  obtain ⟨ℓ, o, le⟩ := piece_le A c c z z d k 0 ψ t
  have := mul_nonneg (cost_auxWeight_nonneg A 𝔡) (cost_auxWeight_nonneg A 𝔨)
  simp only [zero_mul, sub_zero] at le
  grw [dilatedBlockSum, le, div_le_self (norm_nonneg _) (one_le_exp (by positivity)), (w.block_le A p l _ t).1]

theorem abs_norm_slab_sub_mirror_le (B) (e : 0 < η) : ∀ᶠ L in atTop, ∀ ψ, InFamily S B (exp L) ψ → ∀ t, |t| ≤ B → ∀ 𝔡 ∈ ideals F B, ∀ 𝔨 ≠ ⊥,
    |‖dilatedBlockSum A W L 𝔡 𝔨 ψ t‖ - ‖dilatedBlockSum A (mirror W) L 𝔡 𝔨 ψ t‖| ≤ cost A 𝔡 * cost A 𝔨 * (η * major A W L ψ t) := by
  filter_upwards [eventually_ge_atTop 1, w.block_mirror A B (half_pos e), (tendsto_id.const_div_atTop (4 + 2 * B)).eventually_le_const (half_pos e)]
    with L l h (big : _ / L ≤ _) ψ m t b 𝔡 d 𝔨 k
  have unit (x y : ℂ) : ∃ u, ‖u‖ = 1 ∧ ‖x - u * y‖ = |‖x‖ - ‖y‖| := by
    obtain ⟨a, p, e⟩ := RCLike.exists_norm_mul_eq_self x
    obtain ⟨b, q, f⟩ := RCLike.exists_norm_eq_mul_self y
    refine ⟨a * b, by simp [p, q], ?_⟩
    conv_lhs => rw [mul_assoc, ← f, ← e, ← mul_sub, norm_mul, p, one_mul, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
  obtain ⟨u, one, f⟩ := unit (A.block (fun x => W (x / L)) ψ t) (A.block (fun x => mirror W (x / L)) ψ t)
  obtain ⟨ℓ, o, le⟩ := piece_le A (w.scale l).1 (w.mirror.scale l).1 (w.scale l).2 (w.mirror.scale l).2 (mem_ideals.1 d).1 k u ψ t
  refine le_trans (by simp [dilatedBlockSum, one]) (((abs_norm_sub_norm_le ..).trans le).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (cost_auxWeight_nonneg ..) (cost_auxWeight_nonneg ..))))
  have tri {x x' y y' : ℂ} {r s} (a : ‖x' - x‖ ≤ r) (b : ‖y' - y‖ ≤ r) (c : ‖x - u * y‖ ≤ s) : ‖x' - u * y'‖ ≤ r + r + s := by
    grw [show x' - u * y' = x' - x - u * (y' - y) + (x - u * y) by ring, norm_add_le, norm_sub_le (x' - x), norm_mul, one, one_mul, a, b, c]
  have := major_nonneg A W L ψ t
  have z := (abs_nonneg _).trans b
  have := log_natCast_nonneg 𝔡.absNorm
  grw [tri (w.block_le A m.1 l _ t).2 (major_mirror A ▸ w.mirror.block_le A m.1 l _ t).2 (f ▸ h ψ m t b), abs_of_nonneg (by positivity),
    log_le_self (by simp), (mem_ideals.1 d).2, ← add_one_le_exp, ← add_mul, ← add_mul, mul_div_right_comm]
  gcongr
  rw [div_le_iff₀ (by positivity)] at big
  field_simp; nlinarith [mul_nonneg z o]

end SteinbergRankThree.Analysis.Rankin.IsWindow

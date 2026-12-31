import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IntegralNotation
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap
variable {F : Type} [Field F] [NumberField F]
variable (f : Eigenform F) {S : Finset (Place F)} (χ : Class F →ₜ* Circle) {s : ℂ} {v : Place F}

theorem norm_power (s : ℂ) (c : Class F) : ‖power χ s c‖ = Real.exp (-s.re * pos c) := by simp [power_apply, Complex.norm_exp]

theorem power_mk (s : ℂ) (y : Idele F) : power χ s y = χ y * (inorm y : ℂ) ^ s := by
  rw [power_apply, pos_mk, Complex.cpow_def_of_ne_zero (mod_cast (inorm_pos y).ne'), ← Complex.ofReal_log (inorm_pos y).le]
  simp [mul_comm]

theorem norm_power_mk (s : ℂ) (y : Idele F) : ‖power χ s y‖ = inorm y ^ s.re := by
  simp [power_mk, Complex.norm_cpow_eq_rpow_re_of_pos (inorm_pos y)]

theorem power_prime (s : ℂ) (v : Place F) : power χ s (primeClass v) = χ (primeClass v) * (pnorm v : ℂ) ^ (-s) := by
  rw [power_apply, pos_primeClass, Complex.cpow_def_of_ne_zero (mod_cast (one_lt_pnorm v).ne_bot)]
  simp [mul_comm]

@[fun_prop] theorem continuous_power (s : ℂ) : Continuous (power χ s) := by
  change Continuous fun c => (χ c : ℂ) * Complex.exp (-s * pos c)
  exact (continuous_subtype_val.comp χ.continuous).mul (by fun_prop)

@[fun_prop] theorem differentiable_power (c : Class F) : Differentiable ℂ fun s => power χ s c := by simp only [power_apply]; fun_prop

theorem norm_trace_le (h : ¬v.asIdeal ∣ f.level) : √(pnorm v : ℝ) * ‖f.α v + f.β v‖ ≤ pnorm v + 1 := by
  obtain ⟨ϖ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  have le (g) : ‖f.φ g‖ ≤ ⨆ g, ‖f.φ g‖ := le_ciSup (f := (‖f.φ ·‖)) (f.bounded.imp fun _ => Set.forall_mem_range.2) g
  obtain ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero
  refine le_of_mul_le_mul_right ?_ ((norm_pos_iff.2 n).trans_le (le g))
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  refine ciSup_le fun g => ?_
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have c : Fintype.card (𝓞 F ⧸ v.asIdeal) = pnorm v := Fintype.card_eq_nat_card
  have := (congrArg norm (f.hecke v ϖ h e g)).ge.trans (norm_add_le_of_le (by rw [finsum_eq_sum_of_fintype]; exact norm_sum_le_of_le _ fun _ _ => le _ :
    _ ≤ ∑ _ : 𝓞 F ⧸ v.asIdeal, ⨆ g, ‖f.φ g‖) (le _))
  rwa [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul, ← add_one_mul] at this

theorem sq_roots_le (l : ¬v.asIdeal ∣ f.level) : ‖f.α v‖ ^ 2 ≤ 4 * pnorm v ∧ ‖f.β v‖ ^ 2 ≤ 4 * pnorm v := by
  obtain ⟨ϖ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  have d : ‖f.α v‖ * ‖f.β v‖ = 1 := by rw [← norm_mul, f.det v ϖ l e, Circle.norm_coe]
  have two : (2 : ℝ) ≤ pnorm v := mod_cast one_lt_pnorm v
  have t := pow_le_pow_left₀ (by positivity) (norm_trace_le f l) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at t
  have u := sq_le_sq.2 ((abs_norm_sub_norm_le (f.α v) (-f.β v)).trans (le_abs_self _))
  rw [norm_neg, sub_neg_eq_add] at u
  have : ‖f.α v + f.β v‖ ^ 2 ≤ 4 * pnorm v - 2 := le_of_mul_le_mul_left (by nlinarith) (pnorm_pos v)
  constructor <;> nlinarith [sq_nonneg ‖f.α v‖, sq_nonneg ‖f.β v‖]

theorem exists_logs {σ c : ℝ} (l : 1 < σ) (p : 0 ≤ c) (r : c * 2 ^ (-σ) < 1) : ∃ u : Place F → ℝ, Summable u ∧
    ∀ v (x : ℂ), ‖x‖ ≤ c * (pnorm v : ℝ) ^ (-σ) → ‖Complex.log (1 - x)‖ ≤ u v ∧ 1 - x ∈ Complex.slitPlane := by
  refine ⟨_, ((summable_pnorm F l).mul_left c).mul_right ((1 - c * 2 ^ (-σ))⁻¹ / 2 + 1), fun v x h => ?_⟩
  have k : ‖x‖ ≤ c * 2 ^ (-σ) := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos two_pos (mod_cast one_lt_pnorm v) (by linarith)) p)
  have o : ‖-x‖ < 1 := (norm_neg x).trans_lt (k.trans_lt r)
  refine ⟨(Complex.norm_log_one_add_le o).trans ?_, Complex.mem_slitPlane_of_norm_lt_one o⟩
  have := sub_pos.2 r
  grw [norm_neg, ← Real.rpow_neg (by positivity), ← h, mul_add_one, ← mul_div_assoc]
  gcongr
  exacts [inv_nonneg.2 (by linarith), by nlinarith [norm_nonneg x]]

theorem hasProd_inv {ι : Type} {x : ι → ℂ} {u : ι → ℝ} (m : Summable u) (h : ∀ i, ‖Complex.log (x i)‖ ≤ u i ∧ x i ∈ Complex.slitPlane) :
    HasProd (fun i => (x i)⁻¹) (Complex.exp (-∑' i, Complex.log (x i))) :=
  (m.of_norm_bounded fun i => (h i).1).hasSum.neg.cexp.congr_fun fun i => by
    simp [Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero (h i).2)]

variable (F) in
theorem exists_double : ∃ D, ∀ (S : Finset (Place F)) (χ : Class F →ₜ* Circle) (s : ℂ), 1 ≤ s.re →
    ∃ z, ‖z‖ ≤ D ∧ HasProd (fun v : {v // v ∉ S} => (1 - power χ s (primeClass v.1) ^ 2)⁻¹) (Complex.exp z) := by
  obtain ⟨u, m, h⟩ := exists_logs (F := F) one_lt_two zero_le_one (by norm_num)
  refine ⟨∑' v, u v, fun S χ s l => ?_⟩
  have k (v) := h v (power χ s (primeClass v) ^ 2) (by
    rw [one_mul, norm_pow, norm_power, pos_primeClass, Real.rpow_def_of_pos (pnorm_pos v), ← Real.exp_nat_mul]
    gcongr 1; push_cast; nlinarith [Real.log_natCast_nonneg (pnorm v)])
  refine ⟨_, ?_, hasProd_inv (m.subtype (· ∉ S)) fun v => k v⟩
  rw [norm_neg]
  exact (tsum_of_norm_bounded (m.subtype (· ∉ S)).hasSum fun v => (k v).1).trans
    (m.tsum_subtype_le _ _ fun v => (norm_nonneg _).trans (k v).1)

theorem hasProd_double (S) (h : 1 ≤ s.re) : HasProd (fun v : {v // v ∉ S} => (1 - power χ s (primeClass v.1) ^ 2)⁻¹) (double S χ s) :=
  ((exists_double F).choose_spec S χ s h).choose_spec.2.multipliable.hasProd

variable (F) in
theorem exists_double_le : ∃ D, ∀ S (χ : Class F →ₜ* Circle) (s : ℂ), 1 ≤ s.re → ‖double S χ s‖ ≤ D ∧ 1 ≤ D * ‖double S χ s‖ := by
  obtain ⟨D, h⟩ := exists_double F
  refine ⟨D.exp, fun S χ s l => ?_⟩
  obtain ⟨z, b, p⟩ := h S χ s l
  have := abs_le.1 (z.abs_re_le_norm.trans b)
  rw [double, p.tprod_eq, Complex.norm_exp, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 this.2, Real.one_le_exp (by linarith)⟩

theorem double_ne_zero (S) (h : 1 ≤ s.re) : double S χ s ≠ 0 :=
  ((exists_double F).choose_spec S χ s h).choose_spec.2.tprod_eq.trans_ne (Complex.exp_ne_zero _)

variable (l : ∀ v ∉ S, ¬v.asIdeal ∣ f.level)
include l

theorem exists_log_product (h : 3 < s.re) : ∃ g : ℂ → ℂ, DifferentiableAt ℂ g s ∧
    ∀ᶠ s in 𝓝 s, HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (χ (primeClass v.1)) s) (Complex.exp (g s)) := by
  obtain ⟨σ, p, q⟩ := exists_between h
  obtain ⟨u, m, h⟩ := exists_logs (F := F) (σ := σ - 1) (by linarith) zero_le_four (by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  simp only [show -(σ - 1) = 1 + -σ by ring, Real.rpow_add (pnorm_pos _), Real.rpow_one, ← mul_assoc] at h
  have o : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key (a b : Place F → ℂ) (ha : ∀ v ∉ S, ‖a v‖ ^ 2 ≤ 4 * pnorm v) (hb : ∀ v ∉ S, ‖b v‖ ^ 2 ≤ 4 * pnorm v) : ∃ g : ℂ → ℂ, DifferentiableAt ℂ g s ∧
      ∀ s : ℂ, σ < s.re → HasProd (fun v : {v // v ∉ S} => (1 - a v * conj (b v) * χ (primeClass v.1) * (pnorm v.1 : ℂ) ^ (-s))⁻¹) (Complex.exp (g s)) := by
    have k (v : {v // v ∉ S}) (s : ℂ) (r : σ < s.re) := h v (a v * conj (b v) * χ (primeClass v.1) * (pnorm v.1 : ℂ) ^ (-s)) (by
      simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v.1).le, Complex.neg_re]
      gcongr ?_ * _ ^ (-?_)
      exacts [by nlinarith [ha v v.2, hb v v.2, sq_nonneg (‖a v‖ - ‖b v‖)], (one_lt_pnorm' _).le])
    refine ⟨_, ((Complex.differentiableOn_tsum_of_summable_norm (m.subtype (· ∉ S)) (fun v => .clog ?_ fun s r => (k v s r).2) o
      fun v s r => (k v s r).1).differentiableAt (o.mem_nhds q)).fun_neg, fun s r => hasProd_inv (m.subtype (· ∉ S)) (k · s r)⟩
    exact (((differentiable_neg.const_cpow (.inl (mod_cast (one_lt_pnorm v.1).ne_bot))).const_mul _).const_sub _).differentiableOn
  have a (v n) := (sq_roots_le f (l v n)).1
  have b (v n) := (sq_roots_le f (l v n)).2
  obtain ⟨⟨g₁, d₁, p₁⟩, ⟨g₂, d₂, p₂⟩, ⟨g₃, d₃, p₃⟩, g₄, d₄, p₄⟩ := And.intro (key _ _ b a) (And.intro (key _ _ a a) (And.intro (key _ _ b b) (key _ _ a b)))
  refine ⟨_, (d₁.add d₂).add (d₃.add d₄), eventually_of_mem (o.mem_nhds q) fun s r => ?_⟩
  simpa [Complex.exp_add, rankinFactor, eulerFactor, Finset.prod_range_succ, -Finset.prod_inv_distrib] using
    ((p₁ s r).mul (p₂ s r)).mul ((p₃ s r).mul (p₄ s r))

theorem hasProd_product (h : 3 < s.re) : HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (χ (primeClass v.1)) s) (product f S χ s) :=
  (exists_log_product f χ l h).choose_spec.2.self_of_nhds.multipliable.hasProd

theorem product_ne_zero (h : 3 < s.re) : product f S χ s ≠ 0 :=
  (exists_log_product f χ l h).choose_spec.2.self_of_nhds.tprod_eq.trans_ne (Complex.exp_ne_zero _)

theorem differentiableOn_product : DifferentiableOn ℂ (product f S χ) {s | 3 < s.re} := fun _ h =>
  have ⟨_, d, e⟩ := exists_log_product f χ l h
  (d.cexp.congr_of_eventuallyEq (e.mono fun _ p => p.tprod_eq)).differentiableWithinAt

end Automorphic.Rankin

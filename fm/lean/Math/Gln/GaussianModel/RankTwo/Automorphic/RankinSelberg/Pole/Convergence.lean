import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Defs
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Landau
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.BoundaryResidues

noncomputable section
namespace Automorphic
open NumberField Filter Topology MeasureTheory ComplexConjugate Known RankTwoForms.Statement
open GaussianFoundations.HeckeCharacters₂ (laplace isOpen_re)
open Complex (I exp)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {S : Finset (Place F)} {v : Place F} {s : ℂ} {σ : ℝ}

namespace Pole

theorem summable_of_exp {ι : Type} [Countable ι] {c : ι → ℝ} {N : ι → ℕ} {A : ℂ → ℂ} {a B : ℝ} (p : ∀ i, 0 ≤ c i) (two : ∀ i, 2 ≤ N i)
    (one : 1 ≤ B) (d : DifferentiableOn ℂ A {s | a < s.re}) (h : ∀ s : ℂ, a + B < s.re → ∃ z, HasSum (fun i => c i / (N i : ℂ) ^ s) z ∧ exp z = A s)
    (l : a < s.re) : Summable fun i => c i / (N i : ℂ) ^ s := by
  let : MeasurableSpace ι := ⊤
  have b := one_pos.trans_le one
  have e (w : ℂ) (i) : c i / (N i : ℂ) ^ (a + B * w) = exp (-w * (B * Real.log (N i) : ℝ)) * (c i * Real.exp (-a * Real.log (N i)) : ℝ) := by
    rw [Complex.cpow_def_of_ne_zero (mod_cast (two_pos.trans_le (two i)).ne'), div_eq_mul_inv, ← Complex.exp_neg]
    push_cast; rw [mul_left_comm (exp _), ← Complex.exp_add]; ring_nf
  replace h (w : ℂ) (l : 1 < w.re) := h (a + B * w) (by simp; nlinarith)
  obtain ⟨w, rfl⟩ : ∃ w, s = a + B * w := ⟨(s - a) / B, by rw [mul_div_cancel₀ _ (mod_cast b.ne')]; ring⟩
  simp only [e] at h ⊢
  choose z k t using h
  refine .of_norm (integrable_count_iff.1 (Opposite.converges_of_exp (A := fun w => A (a + B * w)) (fun i => ?_) (fun i => mul_nonneg (p i) (Real.exp_nonneg _))
    (d.comp (by fun_prop) fun w (l : 0 < w.re) => by simpa using mul_pos b l) (fun s l => integrable_count_iff.2 (k s l).summable.norm) (fun s l => ?_) w
    (by simpa [b] using l)))
  · grw [← one, ← two]; push_cast; linarith [Real.log_two_gt_d9]
  rw [← t s l, ← (k s l).tsum_eq, laplace, integral_countable (integrable_count_iff.2 (k s l).summable.norm)]; simp

theorem summable_logTerm {A : ℂ → ℂ} {a B : ℝ} (one : 1 ≤ B) (d : DifferentiableOn ℂ A {s | a < s.re})
    (h : ∀ s : ℂ, a + B < s.re → ∃ z, HasSum (logTerm f 1 S s) z ∧ exp z = A s) (l : a < s.re) : Summable (logTerm f 1 S s) := by
  simp only [fun s => funext (logTerm_eq f 1 S s)] at h ⊢
  exact summable_of_exp (fun _ => logCoeff_nonneg ..) (fun x => Nat.one_lt_pow x.2.ne_zero (one_lt_pnorm _)) one d h l

variable (f) in
theorem trace_le (h : ¬v.asIdeal ∣ f.level) : √(pnorm v : ℝ) * ‖f.α v + f.β v‖ ≤ pnorm v + 1 := by
  obtain ⟨ϖ, e⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))
  have k := f.hecke v (.mk0 ϖ fun z => WithZero.exp_ne_zero (by rw [← e, z, map_zero])) h e
  have le (g) : ‖f.φ g‖ ≤ ⨆ g, ‖f.φ g‖ := le_ciSup (f := (‖f.φ ·‖)) (f.bounded.imp fun _ => Set.forall_mem_range.2) g
  obtain ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero
  refine le_of_mul_le_mul_right ?_ ((norm_pos_iff.2 n).trans_le (le g))
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  refine ciSup_le fun g => ?_
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have c : Fintype.card (𝓞 F ⧸ v.asIdeal) = pnorm v := Fintype.card_eq_nat_card
  have := (congrArg norm (k g)).ge.trans (norm_add_le_of_le (by rw [finsum_eq_sum_of_fintype]; exact norm_sum_le_of_le _ fun _ _ => le _ :
    _ ≤ ∑ _ : 𝓞 F ⧸ v.asIdeal, ⨆ g, ‖f.φ g‖) (le _))
  rwa [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Finset.sum_const, Finset.card_univ, c, nsmul_eq_mul, ← add_one_mul] at this

variable (f) in
theorem rootSize_sq_le_pnorm_pow_seven (h : ¬v.asIdeal ∣ f.level) : rootSize f v ^ 2 ≤ (pnorm v : ℝ) ^ (7 : ℝ) := by
  have a := trace_le f h
  have two := two_le_pnorm v
  grw [← Real.one_le_sqrt.2 (one_le_two.trans two), one_mul] at a
  have b := rootSize_pow_le f h 1 1
  simp only [pow_one, sym_one] at b
  grw [b, a, Real.rpow_ofNat, pow_add _ 5 2, ← pow_le_pow_left₀ two_pos.le two 5]; nlinarith

theorem rootSize_le_rpow {C : ℝ} (h : ¬v.asIdeal ∣ f.level) (z : 0 ≤ σ) (b : ∀ k : ℕ+, logCoeff f 1 v k / ((pnorm v : ℝ) ^ σ) ^ (k : ℕ) ≤ C) :
    rootSize f v ^ 2 ≤ (pnorm v : ℝ) ^ σ := by
  have p := pnorm_pos v
  by_contra! c
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_div (by positivity)).2 c)).comp
    (Nat.cofinite_eq_atTop ▸ PNat.coe_injective.tendsto_cofinite)
  obtain ⟨k, a⟩ := ((t.const_mul (8 * C + 2)).eventually_lt_const (u := 1) (by simp)).exists
  have r := rootSize_pos f v
  have one : 1 ≤ (k : ℕ) * ((pnorm v : ℝ) ^ σ) ^ (k : ℕ) :=
    one_le_mul_of_one_le_of_one_le (mod_cast k.pos) (one_le_pow₀ (Real.one_le_rpow (one_le_absNorm v.ne_bot) z))
  specialize b k
  rw [Function.comp_apply, div_pow, div_div_eq_mul_div, ← mul_div_assoc, div_lt_one (by positivity), pow_one] at a
  rw [logCoeff, div_div, div_le_iff₀ (by positivity)] at b
  linarith [rootSize_pow_le f h 1 k]

theorem hasSum_rankin {χ : Place F → ℂ} (c : ∀ v, ‖χ v‖ ≤ 1) (lt : ∀ v ∉ S, rootSize f v ^ 2 < (pnorm v : ℝ) ^ s.re)
    (h : Summable fun v : {v // v ∉ S} => rootSize f v ^ 2 / (pnorm v.1 : ℝ) ^ s.re) :
    ∃ z, HasSum (fun x => χ x.1.1 ^ (x.2 : ℕ) * logTerm f 1 S s x) z ∧ HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (χ v) s) (exp z) := by
  have k {a b : Place F → ℂ} (p : ∀ v, ‖a v‖ ≤ rootSize f v) (q : ∀ v, ‖b v‖ ≤ rootSize f v) :=
    have le (v) : ‖a v * conj (b v) * χ v * (pnorm v : ℂ) ^ (-s)‖ ≤ rootSize f v ^ 2 / (pnorm v : ℝ) ^ s.re := by
      have := rootSize_pos f v
      grw [Complex.cpow_neg, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).pos, Complex.norm_conj, c, p, q]
      exact le_of_eq (by ring)
    Opposite.hasSum_log (u := fun v : {v // v ∉ S} => a v * conj (b v) * χ v * (pnorm v.1 : ℂ) ^ (-s))
      (fun v => (le v).trans_lt ((div_lt_one (Real.rpow_pos_of_pos (pnorm_pos _) _)).2 (lt v v.2))) (h.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => le v)
  obtain ⟨_, a, a'⟩ := k (norm_α_le f) (norm_α_le f)
  obtain ⟨_, b, b'⟩ := k (norm_β_le f) (norm_α_le f)
  obtain ⟨_, c, c'⟩ := k (norm_α_le f) (norm_β_le f)
  obtain ⟨_, d, d'⟩ := k (norm_β_le f) (norm_β_le f)
  refine ⟨_, ((a.add b).add (c.add d)).congr_fun fun x => ?_, by simpa only [Complex.exp_add, rankinFactor, eulerFactor_one] using (a'.mul b').mul (c'.mul d')⟩
  rw [logTerm_eq, logCoeff, sym_one, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Complex.cpow_neg]
  push_cast; rw [← Complex.mul_conj', map_add, map_pow, map_pow]; ring

theorem denominator_ne (ψ : Hecke F) (l : 1 < s.re) : (s - drift ψ * I) * (s - drift ψ * I - 1) ≠ 0 :=
  mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; linarith)) (Complex.ne_zero_of_re_pos (by simpa))

theorem differentiableOn_div {R : ℂ → ℂ} (d : Differentiable ℂ R) (ψ : Hecke F) :
    DifferentiableOn ℂ (fun s => R s / ((s - drift ψ * I) * (s - drift ψ * I - 1))) {s | 1 < s.re} :=
  d.differentiableOn.div (by fun_prop) fun _ => denominator_ne ψ

@[simp] theorem one_χ (v : Place F) : (1 : Hecke F).χ v.asIdeal = 1 := GaussianFoundations.Statement.Hecke.one_χ v.ne_bot

@[simp] theorem drift_one : drift (1 : Hecke F) = 0 := by simp [drift]

end Pole

namespace Quartic
open Pole
variable (Q : Quartic f S) (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level)
include Q h

theorem hasSum_far (ψ : Hecke F) (l : 8 < s.re) :
    ∃ z, HasSum (fun x => ψ.χ x.1.1.asIdeal ^ (x.2 : ℕ) * logTerm f 1 S s x) z ∧ exp z = Q.R ψ s / ((s - drift ψ * I) * (s - drift ψ * I - 1)) := by
  refine (hasSum_rankin (fun v => ψ.norm_le v.asIdeal) (fun v n => ?_) ?_).imp fun _ k => ⟨k.1, k.2.unique (Q.eq ψ (by linarith))⟩
  · exact (rootSize_sq_le_pnorm_pow_seven f (h v n)).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (mod_cast one_lt_pnorm v) (by linarith))
  refine ((summable_pnorm F (σ := s.re - 7) (by linarith)).subtype _).of_nonneg_of_le (fun _ => by positivity) fun v => ?_
  grw [rootSize_sq_le_pnorm_pow_seven f (h v v.2), Function.comp_apply, Real.rpow_sub (pnorm_pos _), inv_div]

theorem summable (l : 1 < s.re) : Summable (logTerm f 1 S s) :=
  summable_logTerm (B := 7) (by simp) (differentiableOn_div (Q.entire 1) (1 : Hecke F))
    (fun s l => by simpa only [one_χ, one_pow, one_mul] using Q.hasSum_far h 1 (s := s) (by linarith)) l

theorem summable_real (l : 1 < σ) : Summable fun x : {v // v ∉ S} × ℕ+ => logCoeff f 1 x.1 x.2 / ((pnorm x.1.1 : ℝ) ^ σ) ^ (x.2 : ℕ) :=
  Complex.summable_ofReal.1 (logTerm_ofReal f 1 S σ ▸ Q.summable h (s := σ) l :)

theorem summable_rootSize (l : 1 < σ) : Summable fun v => rootSize f v ^ 2 / (pnorm v : ℝ) ^ σ := by
  refine S.summable_compl_iff.1 (((((Q.summable_real h l).prod_symm.prod_factor 1).mul_left 8).add
    (((summable_pnorm F l).subtype (· ∉ S)).mul_left 2)).of_nonneg_of_le (fun _ => by positivity) fun v => ?_)
  grw [← pow_one (_ ^ 2), rootSize_pow_le f (h v v.2) 1 1]; simp; exact le_of_eq (by ring)

theorem rootSize_le (o : v ∉ S) : rootSize f v ^ 2 ≤ pnorm v :=
  ge_of_tendsto (x := 𝓝[>] (1 : ℝ)) (f := ((pnorm v : ℝ) ^ ·))
    (((Real.continuous_const_rpow (pnorm_pos v).ne').tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds) <| eventually_nhdsWithin_of_forall fun _ l =>
      rootSize_le_rpow (h v o) (one_pos.trans l).le fun k => (Q.summable_real h l).le_tsum (⟨v, o⟩, k) fun _ _ => div_nonneg (logCoeff_nonneg ..) (by positivity)

theorem hasProd_exp (ψ : Hecke F) (l : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (ψ.χ v.1.asIdeal) s) (exp (∑' x, ψ.χ x.1.1.asIdeal ^ (x.2 : ℕ) * logTerm f 1 S s x)) :=
  have ⟨_, a, b⟩ := hasSum_rankin (fun v => ψ.norm_le v.asIdeal) (fun v n => (Q.rootSize_le h n).trans_lt
    (Real.self_lt_rpow_of_one_lt (mod_cast one_lt_pnorm v) l)) ((Q.summable_rootSize h l).subtype _)
  a.tsum_eq ▸ b

theorem eq_exp (ψ : Hecke F) (l : 1 < s.re) :
    Q.R ψ s / ((s - drift ψ * I) * (s - drift ψ * I - 1)) = exp (∑' x, ψ.χ x.1.1.asIdeal ^ (x.2 : ℕ) * logTerm f 1 S s x) := by
  refine ((differentiableOn_div (Q.entire ψ) ψ).analyticOnNhd (isOpen_re 1)).eqOn_of_preconnected_of_eventuallyEq
    (g := fun s => exp (∑' x, ψ.χ x.1.1.asIdeal ^ (x.2 : ℕ) * logTerm f 1 S s x)) (fun s (l : 1 < s.re) => ?_)
    (convex_halfSpace_re_gt 1).isPreconnected (z₀ := 9) (by simp) ((eventually_re (σ := 8) (by norm_num)).mono fun s l => ?_) l
  · obtain ⟨σ, a, b⟩ := exists_between l
    simp only [logTerm_eq, ← mul_div_assoc]
    refine (dirichlet_deriv ((Q.summable_real h a).of_nonneg_of_le (fun _ => by positivity) fun x => ?_) (one_pos.trans a) b).1.cexp
    have := logCoeff_nonneg f 1 x.1 x.2
    grw [norm_mul, norm_pow, ψ.norm_le, one_pow, one_mul, Complex.norm_of_nonneg this, Nat.cast_pow, Real.rpow_pow_comm (by positivity)]
  obtain ⟨_, a, b⟩ := Q.hasSum_far h ψ l
  simp only [a.tsum_eq, b]

theorem hasProd (ψ : Hecke F) (l : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (ψ.χ v.1.asIdeal) s) (Q.R ψ s / ((s - drift ψ * I) * (s - drift ψ * I - 1))) :=
  Q.eq_exp h ψ l ▸ Q.hasProd_exp h ψ l

theorem moment : Moment (coeff f S) 2 := by
  classical
  rw [show coeff f S = euler fun v => sym (if v ∈ S then 0 else f.α v) (if v ∈ S then 0 else f.β v) from congrArg euler (funext fun v => by split <;> rfl)]
  refine moment_sym (ρ := fun v => if v ∈ S then 0 else rootSize f v) (fun v => ?_) (fun v => ?_) (fun v => ?_) fun σ l =>
    (Q.summable_rootSize h l).congr_cofinite (S.eventually_cofinite_notMem.mono fun v n => by simp [n])
  all_goals split <;> simp [*, norm_α_le, norm_β_le, Q.rootSize_le h]

end Quartic

end Automorphic

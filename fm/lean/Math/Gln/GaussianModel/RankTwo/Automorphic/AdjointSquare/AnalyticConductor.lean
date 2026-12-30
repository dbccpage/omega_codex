import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.GammaFactorGrowth
import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.DirichletSeries
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth

noncomputable section
namespace Automorphic.Adjoint
open NumberField Finset Filter Topology ComplexConjugate Twists GaussianFoundations.HeckeCharacters₂
open Complex (I)
open scoped Real
variable {F X : Type} [Field F] [NumberField F] (ψ : Hecke F) (χ : X → Hecke F) (t u : ℝ) (v : InfinitePlace F) (S : Finset (Place F))

open Classical in
def sizeAt : ℝ := 2 + |t - ψ.t v / v.mult| + if v.IsReal then 0 else |(ψ.n v : ℝ)|

theorem archSize_eq : archSize ψ t = ∏ v, sizeAt ψ t v ^ v.mult := rfl

theorem le_sizeAt : 2 + |t - ψ.t v / v.mult| ≤ sizeAt ψ t v := le_add_of_nonneg_right (by positivity)

theorem one_le_sizeAt : 1 ≤ sizeAt ψ t v := by grw [← le_sizeAt, ← abs_nonneg]; simp

theorem sizeAt_pos : 0 < sizeAt ψ t v := one_pos.trans_le (one_le_sizeAt ..)

theorem sizeAt_le : sizeAt ψ t v ≤ archSize ψ t := by
  classical
  grw [archSize_eq, ← mul_prod_erase _ _ (mem_univ v), ← le_mul_of_one_le_right (pow_pos (sizeAt_pos ..) _).le]
  · exact le_self_pow₀ (one_le_sizeAt ..) v.mult_ne_zero
  · exact prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => one_le_pow₀ (one_le_sizeAt ..)

theorem drift_le : 2 + |drift ψ| ≤ archSize ψ 0 := by
  grw [← le_sub_iff_add_le', drift, abs_div, Nat.abs_cast, div_le_iff₀ (mod_cast Module.finrank_pos), ← GaussianFoundations.Statement.Hecke.sum_mult,
    mul_sum, abs_sum_le_sum_abs]
  gcongr with v
  grw [← sizeAt_le ψ 0 v, ← le_sizeAt]; simp [abs_div]

theorem one_le_archSize : 1 ≤ archSize ψ t := (one_le_sizeAt ψ t (Classical.arbitrary _)).trans (sizeAt_le ..)

theorem archSize_add : archSize ψ (u + t) ≤ archSize ψ t * (1 + |u|) ^ Module.finrank ℚ F := by
  simp only [archSize_eq, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← mul_pow]
  have le (v) : sizeAt ψ (u + t) v ≤ sizeAt ψ t v * (1 + |u|) := by
    grw [mul_one_add, ← le_mul_of_one_le_left (abs_nonneg u) (one_le_sizeAt ..)]; unfold sizeAt
    grw [add_sub_assoc, abs_add_le]; linarith
  gcongr with v
  exacts [fun _ _ => (pow_pos (sizeAt_pos ..) _).le, (sizeAt_pos ..).le, le v]

theorem one_le_conductor : 1 ≤ ψ.𝔪.absNorm * archSize ψ t := one_le_mul_of_one_le_of_one_le (one_le_absNorm ψ.ne_bot) (one_le_archSize ..)

def size : ℝ := Real.log (ψ.𝔪.absNorm * archSize ψ t)

theorem size_nonneg : 0 ≤ size ψ t := Real.log_nonneg (one_le_conductor ..)

theorem conductor_rpow : (ψ.𝔪.absNorm * archSize ψ t) ^ u = rexp (size ψ t * u) := Real.rpow_def_of_pos (one_pos.trans_le (one_le_conductor ..)) _

theorem steady_size : Steady fun x => size (χ x) :=
  steady_log _ (fun _ _ => one_pos.trans_le (one_le_conductor ..)) fun x t u => by grw [archSize_add, ← mul_assoc]

theorem slow_of_size {g : ℂ → ℂ} {a b C : ℝ} (d : DifferentiableOn ℂ g (Complex.re ⁻¹' .Icc a b)) (e : ℝ → ℝ) (c : Continuous e)
    (le : ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖g s‖ ≤ C * rexp (size ψ s.im * e s.re)) : Slow g a b := by
  obtain ⟨B, h⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image c.continuousOn
  have := one_le_archSize ψ 0
  refine ⟨d, |C| * (ψ.𝔪.absNorm * archSize ψ 0) ^ ⌈B⌉₊, by positivity, Module.finrank ℚ F * ⌈B⌉₊, fun s m => ?_⟩
  have := size_nonneg ψ s.im; have := one_le_archSize ψ s.im
  grw [(le s m).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)),
    (h ⟨_, m, rfl⟩).trans (Nat.le_ceil B), ← conductor_rpow, Real.rpow_natCast, pow_mul, mul_assoc, ← mul_pow, mul_assoc]
  gcongr; simpa using archSize_add ψ 0 s.im

theorem delay_factor : Delay (fun x => (χ x).factor) fun x t => -size (χ x) t := by
  refine ((Delay.exp fun x => Real.log (χ x).level).mul (.prod univ fun v : InfinitePlace F => .prod (range v.mult) fun i : ℕ =>
    .gamma (μ := fun x => (χ x).shift v + i) fun x => by have := (χ x).shift_re v; simp; positivity)).mono
    (a := ∑ v : InfinitePlace F, ∑ _ ∈ range v.mult, Real.log 3) (fun _ _ _ _ => rfl) fun x t => ?_
  generalize χ x = ψ
  have le (v : InfinitePlace F) (i : ℕ) : (sizeAt ψ t v).log ≤ Real.log 3 + Real.log (1 + ‖t * I + (ψ.shift v + i)‖) := by
    rw [← Real.log_mul three_ne_zero (by positivity)]
    refine Real.log_le_log (sizeAt_pos ..) ?_
    have a := Complex.re_le_norm (t * I + (ψ.shift v + i)); have b := Complex.abs_im_le_norm (t * I + (ψ.shift v + i))
    generalize ‖t * I + (ψ.shift v + i)‖ = r at *
    have := i.cast_nonneg (α := ℝ); have := (abs_nonneg _).trans b
    by_cases r : v.IsReal <;>
      simp [sizeAt, GaussianFoundations.Statement.Hecke.shift, GaussianFoundations.Statement.Hecke.order, InfinitePlace.mult, r, neg_div, ← sub_eq_add_neg] at a b ⊢ <;> linarith
  have a : Real.log ψ.𝔪.absNorm ≤ Real.log ψ.level :=
    Real.log_le_log (absNorm_pos ψ.ne_bot) (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by simp [discr_ne_zero])))
  have b := sum_le_sum (s := univ) fun v _ => sum_le_sum (s := range v.mult) fun i _ => le v i
  rw [size, Real.log_mul (absNorm_pos ψ.ne_bot).ne' (by linarith [one_le_archSize ψ t]), archSize_eq,
    Real.log_prod fun _ _ => (pow_pos (sizeAt_pos ..) _).ne']
  simp [sum_add_distrib] at b ⊢; linarith

theorem mild_omitted : Mild (omitted S ψ) := .prod S fun _ => (Mild.const 1).sub (ψ.mild_term _)

theorem omitted_ne_zero {s : ℂ} (p : 0 < s.re) : omitted S ψ s ≠ 0 :=
  prod_ne_zero_iff.2 fun v _ z => (ψ.norm_term_lt p v).ne (by simp [← sub_eq_zero.1 z])

theorem delay_omitted : Delay (fun x s => (omitted S (χ x) s)⁻¹) fun _ _ => 0 := by
  refine .inv (.prod S fun v _ => ?_) fun _ _ => omitted_ne_zero _ S
  simp only [GaussianFoundations.Statement.Hecke.term_eq]
  exact .euler (r := 0) (Real.log_pos (mod_cast one_lt_pnorm v))
    (fun x => (em' _).imp ((χ x).eq_zero _) fun c => by simpa using (χ x).norm_eq _ v.ne_bot c) (by simp)

theorem omitted_ge : ∃ δ > 0, ∀ (ψ : Hecke F) (s : ℂ), 2 ≤ s.re → δ ≤ ‖omitted S ψ s * ψ.series s‖ := by
  obtain ⟨C, -, h⟩ := GaussianFoundations.Statement.Hecke.series_near
  refine ⟨(∏ _ ∈ S, 2⁻¹) * (1 / rexp (C * Module.finrank ℚ F)), by positivity, fun ψ s l => ?_⟩
  rw [norm_mul, omitted, norm_prod]
  gcongr (∏ v ∈ S, ?_) * ?_ with v
  · have := two_le_pnorm v
    grw [← norm_sub_norm_le, ψ.norm_term_le (by linarith), inv_anti₀ two_pos (this.trans (Real.self_le_rpow_of_one_le (by linarith) (by linarith)))]
    norm_num
  · exact (div_le_iff₀' (Real.exp_pos _)).2 (h ψ s (by linarith)).2

variable (F) in
abbrev Prim := {ψ : Hecke F // Known.IsPrimitive ψ}

def damping (j : ℕ) (u : ℂ) : ℂ := (u - 1) / u * ((u - 1 / 2) / u) ^ j

theorem damping_le (j) {u : ℂ} (l : 1 / 2 ≤ u.re) : ‖damping j u‖ ≤ 1 := by
  simp only [damping, norm_mul, norm_pow, norm_div]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (pow_le_one₀ (by positivity) ?_) <;>
    exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (by simp [Complex.normSq_apply]; linarith)) (norm_nonneg _)

theorem differentiableOn_damping (j) : DifferentiableOn ℂ (fun s => damping j (s - t * I)) {s | 0 < s.re} := fun s p => by
  have : s - t * I ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using p)
  unfold damping; fun_prop (disch := assumption)

structure Continuation (a : Ideal (𝓞 F) → ℂ) (j : ℕ) where
  M : Prim F → ℂ → ℂ
  moment : Moment a 1
  holomorphic (ψ : Prim F) : DifferentiableOn ℂ (M ψ) {s | 0 < s.re}
  tame (ψ : Prim F) {σ b : ℝ} : 0 < σ → Tame (M ψ) σ b
  eq (ψ : Prim F) {s : ℂ} : 1 < s.re → M ψ s = damping j (s - drift ψ.1 * I) * twisted a ψ s
  delay : ∀ d > 3, Delay M fun ψ t => d * size ψ.1 t

end Automorphic.Adjoint

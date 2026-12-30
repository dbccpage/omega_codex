import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.EulerFactors.FiniteModification
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.EulerFactors.PrimeSums

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset Filter Topology Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F) {S : Finset (Place F)} {v : Place F} {σ : ℝ}

namespace Euler

def factor (S : Finset (Place F)) (v : Place F) : ℕ → ℂ := if v ∈ S then sym 0 0 else fun k => ∑ j ∈ range (k + 1), sym (f.α v / f.β v) (f.β v / f.α v) j

def cost (S : Finset (Place F)) (v : Place F) : ℝ := if v ∈ S then 1 else 8 * rootSize f v ^ 2

theorem norm_factor (o : v ∉ S) (n : ¬v.asIdeal ∣ f.level) : ‖factor f S v 1‖ = ‖sym (f.α v) (f.β v) 2‖ := by
  have ⟨a, b⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 ((norm_det f n).trans_ne one_ne_zero))
  rw [← div_one ‖sym _ _ 2‖, ← norm_det f n, ← norm_div, sym_two]; congr 1
  simp [factor, o, sum_range_succ]; field_simp; ring

theorem factor_le (o : v ∉ S) (n : ¬v.asIdeal ∣ f.level) : ‖factor f S v 1‖ ≤ 3 * rootSize f v ^ 2 := by
  grw [norm_factor f o n, norm_sym_le (norm_α_le f v) (norm_β_le f v)]; norm_num

theorem bounded (s : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (v) : Bounded v (factor f S v) (cost f S v) := by
  by_cases o : v ∈ S <;> simp only [factor, cost, o, ↓reduceIte]
  · exact bounded_one
  have ⟨a, b⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 ((norm_det f (s v o)).trans_ne one_ne_zero))
  refine bounded_cubic (fun n => ∑ j ∈ range (n - 1), sym (f.α v / f.β v) (f.β v / f.α v) j) (A := factor f S v 1)
    (by nlinarith [factor_le f o (s v o), one_le_rootSize f v]) rfl rfl (by simp) fun n => ?_
  cases n <;> simp [factor, o, sum_range_succ, sym_add_two]
  field_simp; ring

theorem summable_power {R : Place F → ℝ} {j : ℕ} (p : ∀ v, 1 ≤ R v) (lt : ∀ v, R v ^ j < (pnorm v : ℝ) ^ σ)
    (s : Summable fun v => R v ^ j / (pnorm v : ℝ) ^ σ) : Summable fun 𝔫 => power R 𝔫 ^ j / (𝔫.absNorm : ℝ) ^ σ := by
  have z (v) := one_pos.trans_le (p v)
  have q (v) : 0 ≤ R v ^ j / (pnorm v : ℝ) ^ σ := by have := z v; positivity
  refine summable_of_local (d := fun v k => (R v ^ j / (pnorm v : ℝ) ^ σ) ^ k) (by simp [power, euler_top]) (fun v k 𝔫 n => ?_) (by simp)
    (by simpa using summable_prod_geometric q (fun v => (div_lt_one (rpow_pos_of_pos (pnorm_pos v) _)).2 (lt v)) s 0)
  rw [power, power, euler_pow_mul (by simp) n, norm_mul, norm_pow, Complex.norm_of_nonneg (z v).le, map_mul, map_pow, Nat.cast_mul, mul_rpow, Nat.cast_pow,
    ← rpow_pow_comm] <;> first | positivity | ring

theorem cost_summable_div_pnorm_rpow [HasSaving] (s : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (l : 1 < σ) : Summable fun v => cost f S v / (pnorm v : ℝ) ^ σ := by
  have := (moment_iff.1 (HasSaving.second f s) σ l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  refine ((this.mul_left 64).add ((summable_pnorm F l).mul_left 16)).of_norm_bounded_eventually ?_
  filter_upwards [S.eventually_cofinite_notMem] with v o
  have b := rootSize_pow_le f (s v o) 1 1
  simp only [cost, o, ↓reduceIte, Function.comp_apply, coeff_prime f o, pow_one, mul_one, sym_one] at b ⊢
  grw [norm_of_nonneg (by positivity), b]; exact le_of_eq (by ring)

theorem cost_exists_eulerFactor_bound_le_norm_rpow [HasSaving] : ∃ θ < (1 : ℝ), ∀ᶠ S in atTop, ∀ v, cost f S v ≤ (pnorm v : ℝ) ^ θ := by
  obtain ⟨θ, l, le⟩ := HasSaving.generic f
  obtain ⟨η, a, b⟩ := exists_between (max_lt one_pos (by linarith : θ * 2 < 1))
  rw [max_lt_iff] at a
  obtain ⟨X, big⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.2 a.2)).eventually_ge_atTop 8 |>.and ((tendsto_rpow_atTop a.1).eventually_ge_atTop 8))
  refine ⟨η, b, (eventually_ge_atTop (primes F X ∪ primeFactors f.level)).mono fun S sub v => ?_⟩
  unfold cost; split_ifs with o
  · exact one_le_rpow (one_le_absNorm v.ne_bot) a.1.le
  have ⟨x, n⟩ := not_or.1 (mt mem_union.2 (mt (@sub v) o))
  obtain ⟨α, β⟩ := le v (mt (mem_primeFactors f.level_ne_bot).2 n)
  obtain ⟨c, d⟩ := big _ (not_le.1 (mt mem_primes.2 x)).le
  have p := pnorm_pos v
  rw [rpow_sub p, le_div_iff₀ (by positivity), rpow_mul p.le, rpow_two] at c
  obtain e | e := max_choice 1 (max ‖f.α v‖ ‖f.β v‖) <;> rw [rootSize, e]
  exacts [by simpa, by grw [max_le α β, c]]

theorem root_lt {x y z : ℂ} (t : Tendsto (fun k => (∑ j ∈ range (k + 1), sym x y j) * z ^ k) atTop (𝓝 0)) : ‖y * z‖ < 1 := by
  have d {u : ℕ → ℂ} (h : Tendsto u atTop (𝓝 0)) (w) : Tendsto (fun k => u (k + 1) - w * u k) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).2 h).sub (h.const_mul w)
  refine tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ((tendsto_add_atTop_iff_nat 2).1 ((d (d t z) (x * z)).congr fun k => ?_))
  rw [sum_range_succ _ (k + 1 + 1), sum_range_succ _ (k + 1), sym_succ (k + 1)]; ring

theorem rootSize_le (s : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (sl : Slow (euler (factor f S))) (o : v ∉ S) : rootSize f v ^ 4 ≤ pnorm v := by
  have p := pnorm_pos v
  refine ge_of_tendsto (x := 𝓝[>] (1 : ℝ)) (f := ((pnorm v : ℝ) ^ ·))
    (((continuous_const_rpow p.ne').tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun σ (l : 1 < σ) => ?_)
  have t := (sl.summable_at (bounded f s · |>.zero) l v).tendsto_atTop_zero.sqrt
  obtain ⟨r, one, e⟩ : ∃ r ≥ (1 : ℝ), r ^ 2 = (pnorm v : ℝ) ^ σ :=
    ⟨√_, one_le_sqrt.2 (one_le_rpow (one_le_absNorm v.ne_bot) (by positivity)), sq_sqrt (by positivity)⟩
  have z : 0 < r := by positivity
  simp only [← e, factor, o, ↓reduceIte, sqrt_zero] at t ⊢
  have key {α β : ℂ} (d : ‖α * β‖ = 1) (e : sym (f.α v / f.β v) (f.β v / f.α v) = sym (α / β) (β / α)) : ‖β‖ ^ 4 ≤ r ^ 2 := by
    have := root_lt (x := α / β) (y := β / α) (z := r⁻¹) (tendsto_zero_iff_norm_tendsto_zero.2 (t.congr fun k => by
      rw [pow_right_comm, ← div_pow, sqrt_sq (by positivity), e]; simp [abs_of_pos z, ← div_eq_mul_inv]))
    rw [norm_mul] at d
    rw [norm_mul, norm_div, norm_inv, Complex.norm_of_nonneg z.le, eq_inv_of_mul_eq_one_left d, div_inv_eq_mul, mul_inv_lt_iff₀ z, one_mul] at this
    grw [← this.le]; exact le_of_eq (by ring)
  obtain e | e | e : rootSize f v = 1 ∨ rootSize f v = ‖f.α v‖ ∨ rootSize f v = ‖f.β v‖ := by unfold rootSize; clear * -; grind
  all_goals rw [e]
  exacts [by nlinarith, key (mul_comm (f.α v) _ ▸ norm_det f (s v o)) (sym_comm ..), key (norm_det f (s v o)) rfl]

theorem sparse_rootSize (s : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (sl : Slow (euler (factor f S))) : Sparse (rootSize f · ^ 4) := by
  refine ((sl.sparse (bounded f s · |>.zero) (D := 9) (by simp) fun v => ?_).add sparse_one).mono (fun _ => by positivity) (D := 8) (by simp) S fun v o => ?_
  · by_cases o : v ∈ S
    · simp [factor, o]
    grw [factor_le f o (s v o)]; linarith [rootSize_le f s sl o]
  have := rootSize_pow_le f (s v o) 2 1
  simp only [pow_one, Nat.reduceMul, norm_factor f o (s v o)] at this ⊢; linarith

theorem slow_of_mass {a : Ideal (𝓞 F) → ℂ} : (∃ (C : ℝ) (B : ℕ), ∀ x ≥ 1, mass a x ≤ C * x ^ B) → Slow a
  | ⟨C, B, le⟩ => ⟨|C|, abs_nonneg _, B, fun x one => by
    grw [← le_abs_self C, ← le x one, mass, sum_mul]
    gcongr with 𝔫 m
    grw [← (mem_ideals.1 m).2, div_mul_cancel₀ _ (absNorm_pos (mem_ideals.1 m).1).ne']⟩

end Euler
open Euler

theorem moment_adjoint [HasSaving] : ∀ᶠ S in atTop, Moment (adjoint f S) 1 := by
  obtain ⟨θ, lt, le⟩ := cost_exists_eulerFactor_bound_le_norm_rpow f
  filter_upwards [le, eventually_outside (eventually_not_dvd f.level_ne_bot)] with S le s
  refine moment_iff.2 fun σ l => (summable_power (j := 1) (σ := σ) (bounded f s · |>.one) (fun v => ?_)
    (by simpa using cost_summable_div_pnorm_rpow f s l)).of_norm_bounded_eventually ((eventually_cofinite_ne ⊥).mono fun 𝔫 n => ?_)
  · grw [pow_one, le]; exact rpow_lt_rpow_of_exponent_lt (mod_cast one_lt_pnorm v) (lt.trans l)
  · rw [norm_of_nonneg (by positivity)]; gcongr; exact norm_le_power (bounded f s) n

theorem removable [HasSaving] : ∀ᶠ S in atTop, Removable (adjoint f S) := by
  obtain ⟨θ, lt, le⟩ := cost_exists_eulerFactor_bound_le_norm_rpow f
  obtain ⟨σ, l, two⟩ := exists_between (by linarith : 1 < 2 - θ)
  filter_upwards [le, eventually_outside (eventually_not_dvd f.level_ne_bot)] with S le s
  have one (v) := (bounded f s v).one
  refine ⟨power (cost f S), fun 𝔫 n => ?_, ⟨θ + σ, by linarith, summable_power one (fun v => ?_)
    ((cost_summable_div_pnorm_rpow f s l).of_nonneg_of_le (fun _ => by positivity) fun v => ?_)⟩, fun _ n _ m => (cost_eulerFactorBound_coprime_shift (bounded f s) n m).2⟩
  · rw [power_eq one n subset_rfl]; exact prod_pos fun v _ => pow_pos (one_pos.trans_le (one v)) _
  all_goals have p := pnorm_pos v; have := one v; rw [rpow_add p, sq]
  · exact mul_lt_mul' (le v) ((le v).trans_lt (rpow_lt_rpow_of_exponent_lt (mod_cast one_lt_pnorm v) (lt.trans l))) (by positivity) (by positivity)
  · rw [mul_div_mul_comm]; exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (le v) (by positivity))

theorem hasFourth_of (h : ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F),
    ∀ᶠ S in atTop, ∃ (C : ℝ) (B : ℕ), ∀ x ≥ 1, mass (adjoint f S) x ≤ C * x ^ B) : HasFourth where
  moment {F _ _} f := by
    filter_upwards [h F f, eventually_outside (eventually_not_dvd f.level_ne_bot)] with S m s
    have le (v) := rootSize_le f (v := v) s (slow_of_mass m)
    rw [show coeff f S = euler fun v => sym (if v ∈ S then 0 else f.α v) (if v ∈ S then 0 else f.β v) from congrArg euler (funext fun v => by split <;> rfl)]
    refine moment_sym (ρ := fun v => if v ∈ S then 0 else rootSize f v) (fun v => ?_) (fun v => ?_) (fun v => ?_) fun σ l =>
      ((sparse_rootSize f s (slow_of_mass m)).summable (fun _ => by positivity) l).congr_cofinite (S.eventually_cofinite_notMem.mono fun v n => by simp [n])
    all_goals by_cases o : v ∈ S <;> simp [o, le, norm_α_le, norm_β_le]
  primes {F _ _} f := by
    obtain ⟨S, m, s⟩ := ((h F f).and (eventually_outside (eventually_not_dvd f.level_ne_bot))).exists
    refine (sparse_rootSize f s (slow_of_mass m)).mono (fun _ => by positivity) (D := 16) (by simp) ∅ fun v _ => ?_
    grw [norm_add_le_of_le (norm_α_le f v) (norm_β_le f v)]; linarith

end Automorphic.Fourth

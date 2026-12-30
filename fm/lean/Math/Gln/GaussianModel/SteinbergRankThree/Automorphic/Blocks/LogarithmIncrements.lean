import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.MarkovInequality
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.Exponential
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.TestFunction

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Automorphic
open Complex (I)

theorem sq_le_quarter {a b : ℝ} (p : 0 ≤ a) (t : a ≤ 2) (l : a ≤ b) : a ^ 2 ≤ 4 * b ^ (1 / 4 : ℝ) := by
  grw [← l]
  rcases le_total a 1 with o | o
  · nlinarith [Real.self_le_rpow_of_le_one p o (y := 1 / 4) (by norm_num)]
  · nlinarith [Real.one_le_rpow o (z := 1 / 4) (by norm_num)]

theorem norm_wave_sub_sq_le_rpow (ξ ζ : ℝ) {y : ℝ} (p : 0 ≤ y) : ‖expMulI₂ (ξ * -y) - expMulI₂ (ζ * -y)‖ ^ 2 ≤ 4 * |ξ - ζ| ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
  rw [mul_assoc, ← Real.mul_rpow (abs_nonneg _) p]
  exact sq_le_quarter (norm_nonneg _) ((norm_sub_le ..).trans (by norm_num)) ((norm_wave_sub_wave_le₂ ..).trans (by rw [← sub_mul, abs_mul, abs_neg, abs_of_nonneg p]))

theorem sobolev {D D' : ℝ → ℂ} {K : ℝ} (k : 0 ≤ K) (z : D 0 = 0) (d : ∀ ξ, HasDerivAt D (D' ξ) ξ) (c : Continuous D')
    (i : Integrable fun ξ => (‖D ξ‖ ^ 2 + ‖D' ξ‖ ^ 2) / growth ξ ^ 2) (h : ∫ ξ, (‖D ξ‖ ^ 2 + ‖D' ξ‖ ^ 2) / growth ξ ^ 2 ≤ K ^ 2) (ξ) :
    ‖D ξ‖ ≤ K * growth ξ := by
  have : Continuous D := continuous_iff_continuousAt.2 fun ξ => (d ξ).continuousAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ξ) (fun u _ => (d u).fun_mul (d u))
    (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [z, mul_zero, sub_zero] at e
  refine le_of_sq_le_sq ?_ (mul_nonneg k (growth_pos ξ).le)
  grw [sq, ← norm_mul, ← e, intervalIntegral.norm_intervalIntegral_eq, mul_pow, ← h,
    ← setIntegral_le_integral (s := Set.uIoc 0 ξ) i (.of_forall fun _ => by positivity), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.integrableOn.mul_const _) (ae_restrict_of_forall_mem measurableSet_uIoc fun u m => ?_)
  have l : growth u ≤ growth ξ := by unfold growth; gcongr (1 + ?_) ^ _; rw [Set.mem_uIoc] at m; grind
  have := growth_pos u
  grw [← l, div_mul_cancel₀ _ (by positivity), norm_add_le, norm_mul, norm_mul]
  nlinarith [sq_nonneg (‖D u‖ - ‖D' u‖)]

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Z Q B : ℝ} {q r : Place F → ℕ → ℂ}

theorem term_add (ψ : Hecke F) (t u : ℝ) (𝔫) : term ψ (t + u) 𝔫 = term ψ t 𝔫 * expMulI₂ (u * -Real.log 𝔫.absNorm) := by
  rcases eq_or_ne 𝔫 0 with rfl | z
  · simp only [map_zero, zero_mul]
  have n : (𝔫.absNorm : ℂ) ≠ 0 := mod_cast (absNorm_pos z).ne'
  simp only [term, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Complex.cpow_def_of_ne_zero n, div_eq_mul_inv, ← Complex.exp_neg, expMulI₂, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

@[fun_prop] theorem continuous_term (ψ : Hecke F) (𝔫) : Continuous (term ψ · 𝔫) := by
  have e (t) := term_add ψ 0 t 𝔫
  simp only [zero_add] at e
  exact .congr (by fun_prop) fun t => (e t).symm

def primePowerLog (x : Place F × ℕ) : ℝ := x.2 * Real.log (pnorm x.1)

theorem primePower_freq_nonneg (x : Place F × ℕ) : 0 ≤ primePowerLog x := by unfold primePowerLog; positivity

theorem primePowerLog_le_log {x} (m : x ∈ powers F Z) : primePowerLog x ≤ Real.log Z := by
  rw [primePowerLog, ← Real.log_pow]; exact Real.log_le_log (pow_pos (pnorm_pos _) _) (mem_powers.1 m).2

def weight (q : Place F → ℕ → ℂ) (x : Place F × ℕ) : ℝ := ‖q x.1 x.2 / x.2‖ ^ 2 / pnorm x.1 ^ x.2

theorem weight_nonneg (q : Place F → ℕ → ℂ) (x) : 0 ≤ weight q x := by unfold weight; positivity

def energy (Q : ℝ) (q : Place F → ℕ → ℂ) : ℝ := ∑ x ∈ powers F (Q ^ 2), (primePowerLog x / Real.log Q) ^ (1 / 4 : ℝ) * weight q x

def summand (q : Place F → ℕ → ℂ) (ψ : Hecke F) (x : Place F × ℕ) (t : ℝ) : ℂ := q x.1 x.2 / x.2 * term ψ t x.1.asIdeal ^ x.2

@[fun_prop] theorem continuous_summand (q) (ψ : Hecke F) (x) : Continuous (summand q ψ x) := continuous_const.mul ((continuous_term ψ _).pow _)
@[fun_prop] theorem continuous_logSum (Z q) (ψ : Hecke F) : Continuous (logSum Z q ψ) := continuous_finsetSum _ fun x _ => continuous_summand q ψ x

def process (Q : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t ξ : ℝ) : ℂ := logSum (Q ^ 2) q ψ (t + ξ / Real.log Q) - logSum (Q ^ 2) q ψ t

@[fun_prop] theorem continuous_process (Q q) (ψ : Hecke F) (t) : Continuous (process Q q ψ t) := by unfold process; fun_prop

theorem process_eq (Q q) (ψ : Hecke F) (t) :
    process Q q ψ t = fun ξ => ∑ x ∈ powers F (Q ^ 2), (expMulI₂ (ξ * -(primePowerLog x / Real.log Q)) - 1) * summand q ψ x t := by
  ext ξ
  simp only [process, logSum, ← sum_sub_distrib, term_add, mul_pow, additiveCharacter_pow₂, summand, primePowerLog, pnorm]
  exact sum_congr rfl fun x _ => by ring_nf

theorem logSum_neg (Z q) (ψ : Hecke F) (t) : logSum Z (-q) ψ t = -logSum Z q ψ t := by simp [logSum, neg_div]

theorem process_sub (Q q r) (ψ : Hecke F) (t ξ) : process Q (q - r) ψ t ξ = process Q q ψ t ξ - process Q r ψ t ξ := by
  simp only [process, logSum, Pi.sub_apply, sub_div, sub_mul, sum_sub_distrib]; ring

variable [HasSieve F] (S)

theorem sieve_powers (B) : ∃ C ≥ (0 : ℝ), ∀ Q ≥ (1 : ℝ), ∀ q t (m : Place F × ℕ → ℂ),
    ∑ ψ ∈ chars S B Q, ‖∑ x ∈ powers F (Q ^ 2), m x * summand q ψ x t‖ ^ 2 ≤ C * Q ^ 2 * ∑ x ∈ powers F (Q ^ 2), ‖m x‖ ^ 2 * weight q x := by
  classical
  obtain ⟨C, h⟩ := HasSieve.sieve (F := F) B
  refine ⟨|C|, abs_nonneg _, fun Q o q t m => ?_⟩
  let e (x : Place F × ℕ) := x.1.asIdeal ^ x.2
  have i : Set.InjOn e (powers F (Q ^ 2)) := by
    rintro ⟨v, j⟩ a ⟨w, k⟩ b (c : v.asIdeal ^ j = w.asIdeal ^ k)
    obtain rfl : v = w := eq_of_dvd_pow (c ▸ dvd_pow_self _ (mem_powers.1 a).1)
    rw [← mult_pow v j, c, mult_pow]
  let c (𝔫) := ∑ x ∈ powers F (Q ^ 2), if e x = 𝔫 then m x * (q x.1 x.2 / x.2) else 0
  have a (x) (n : x ∈ powers F (Q ^ 2)) : c (e x) = m x * (q x.1 x.2 / x.2) :=
    (sum_eq_single_of_mem x n fun y k d => ite_eq_right (mt (i k n) d)).trans (ite_eq_left rfl)
  have z (𝔫) (n : 𝔫 ∉ e '' powers F (Q ^ 2)) : c 𝔫 = 0 := sum_eq_zero fun x k => ite_eq_right fun d => n ⟨x, k, d⟩
  have s : Set.MapsTo e (powers F (Q ^ 2)) (ideals F (Q ^ 2)) := fun x n =>
    mem_ideals.2 ⟨pow_ne_zero _ x.1.ne_bot, by simpa [e] using (mem_powers.1 n).2⟩
  have k := (h S Q o c t).trans (show _ ≤ |C| * Q ^ 2 * mass (Q ^ 2) c by unfold mass; gcongr; exact le_abs_self C)
  convert k using 2
  · rw [poly_eq]; congr 2
    exact sum_of_injOn e i s (fun 𝔫 _ n => by simp [z 𝔫 n]) fun x n => by simp only [a x n, summand, e, map_pow, mul_assoc]
  · exact sum_of_injOn e i s (fun 𝔫 _ n => by simp [z 𝔫 n]) fun x n => by
      rw [a x n, norm_mul, mul_pow, mul_div_assoc, map_pow, Nat.cast_pow]; rfl

theorem share_process (b : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∀ Q > (1 : ℝ), ∀ q, ∀ K > (0 : ℝ),
    share S B Q (fun ψ t => ¬∀ ξ, ‖process Q q ψ t ξ‖ ≤ K * growth ξ) ≤ C * energy Q q / K ^ 2 := by
  obtain ⟨C, c, h⟩ := sieve_powers S B
  let m (ξ : ℝ) := (1 + |ξ|) ^ (1 / 4 : ℝ) / growth ξ ^ 2
  have i : Integrable m := (integrable_one_add_norm (r := 13 / 12) (by norm_num)).congr <| .of_forall fun ξ => by
    simp only [m, growth]; rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_sub (by positivity)]; norm_num
  refine ⟨16 * B * C * ∫ ξ, m ξ, by positivity, fun Q o q K k => ?_⟩
  let y (x : Place F × ℕ) := primePowerLog x / Real.log Q
  let D (ψ t ξ) := ∑ x ∈ powers F (Q ^ 2), expMulI₂ (ξ * -y x) * ((-y x : ℝ) * I) * summand q ψ x t
  have L := Real.log_pos o
  have cont (ψ) : Continuous fun x : ℝ × ℝ => (‖process Q q ψ x.1 x.2‖ ^ 2 + ‖D ψ x.1 x.2‖ ^ 2) / growth x.2 ^ 2 :=
    .div (by unfold process; fun_prop) (by fun_prop) fun x => (pow_pos (growth_pos _) _).ne'
  refine (share_integral (G := fun ψ t ξ => (‖process Q q ψ t ξ‖ ^ 2 + ‖D ψ t ξ‖ ^ 2) / growth ξ ^ 2) (by positivity) (pow_pos k 2)
    (i.const_mul (16 * B * C * energy Q q)) (fun ψ _ => cont ψ) (fun _ _ _ => by positivity) (fun ξ => ?_)
    fun ψ _ t => sobolev k.le (by simp [process]) (fun ξ => ?_) (by fun_prop)).trans_eq (by rw [integral_const_mul]; ring)
  · refine (sum_integral_le (M := C * Q ^ 2 * (8 * (1 + |ξ|) ^ (1 / 4 : ℝ) * energy Q q) / growth ξ ^ 2) b
      (fun ψ => by unfold process; fun_prop) fun t => ?_).trans_eq (by simp only [m]; ring)
    rw [← sum_div, sum_add_distrib]; gcongr; simp only [process_eq, D]
    grw [h Q o.le, h Q o.le, ← mul_add, ← sum_add_distrib]; gcongr
    rw [energy, mul_sum]; refine sum_le_sum fun x n => ?_
    have p : 0 ≤ y x := div_nonneg (primePower_freq_nonneg x) L.le
    have u := norm_wave_sub_sq_le_rpow ξ 0 p
    have v := sq_le_quarter p ((div_le_iff₀ L).2 (by simpa using primePowerLog_le_log n)) le_rfl
    have w := weight_nonneg q x
    rw [zero_mul, expMulI_zero₂, sub_zero] at u
    simp only [norm_mul, norm_expMulI₂, Complex.norm_I, mul_one, one_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg p]
    calc _ ≤ 4 * (1 + |ξ|) ^ (1 / 4 : ℝ) * y x ^ (1 / 4 : ℝ) * weight q x + 4 * y x ^ (1 / 4 : ℝ) * (1 + |ξ|) ^ (1 / 4 : ℝ) * weight q x := by
          gcongr ?_ * _ + ?_ * _
          · exact u.trans (by gcongr; simp)
          · exact v.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) (by simp)))
      _ = _ := by simp only [y]; ring
  · rw [process_eq]
    exact .fun_sum fun x _ => ((((hasDerivAt_mul_const _).ofReal_comp.mul_const I).cexp).sub_const 1).mul_const _

theorem share_logSum (b : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∀ Q ≥ (1 : ℝ), ∀ q, ∀ K > (0 : ℝ),
    share S B Q (fun ψ t => ¬‖logSum (Q ^ 2) q ψ t‖ ≤ K) ≤ C * (∑ x ∈ powers F (Q ^ 2), weight q x) / K ^ 2 := by
  obtain ⟨C, c, h⟩ := sieve_powers S B
  refine ⟨2 * B * C, by positivity, fun Q o q K k => share_large (g := fun ψ t => ‖logSum (Q ^ 2) q ψ t‖ ^ 2) (by positivity) (pow_pos k 2)
    (by fun_prop) (by simp) ?_ fun ψ t n => by gcongr; exact (not_le.1 n).le⟩
  exact (sum_integral_le (M := C * Q ^ 2 * ∑ x ∈ powers F (Q ^ 2), weight q x) b (by fun_prop)
    fun t => by simpa [logSum, summand] using h Q o q t 1).trans_eq (by ring)

end SteinbergRankThree.Analysis.Blocks

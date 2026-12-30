import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.TwistBounds
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.DivisorSwitching
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main

noncomputable section
namespace Automorphic
open GaussianFoundations HeckeCharacters₂ Filter Finset Zeros LFun Local Twists Conductor Abelian Module
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Real
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G) {χ : G → ℂ}

namespace Abelian

theorem exists_series (c : Place F → Circle) (ψ : Hecke F) : ∃ a : ℝ → ℂ, (∀ ξ, ‖a ξ‖ ≤ finrank ℚ F) ∧
    (∀ n : ℕ, vonMangoldt n * a (Real.log n) = powerSum (fun x => (c x.1 : ℂ) ^ (x.2 : ℕ) * values ψ x) n) ∧
      Sums (fun 𝔫 => onIdeals c 𝔫 * ψ.χ 𝔫) fun s => (LSeries (logCoeff a) s).exp := by
  obtain ⟨b, e⟩ : ∃ b, powerSum (fun x => (c x.1 : ℂ) ^ (x.2 : ℕ) * values ψ x) = b := ⟨_, rfl⟩
  have le (n) : ‖b n‖ ≤ vonMangoldt n * finrank ℚ F := e ▸ (norm_sum_le_of_le _ fun x _ =>
    (norm_mul_le_of_le (Complex.norm_of_nonneg (Real.log_natCast_nonneg _)).le (by simpa [values] using pow_le_one₀ (norm_nonneg _) (ψ.norm_le _))).trans (mul_one _).le).trans (sum_log_le n)
  have k (n : ℕ) : vonMangoldt n * (b ⌊rexp (Real.log n)⌋₊ / vonMangoldt ⌊rexp (Real.log n)⌋₊) = b n := by
    by_cases z : vonMangoldt n = 0; simpa [z, eq_comm] using le n
    rw [Real.exp_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at z))), Nat.floor_natCast, mul_div_cancel₀ _ (mod_cast z)]
  refine ⟨fun ξ => b ⌊rexp ξ⌋₊ / vonMangoldt ⌊rexp ξ⌋₊, fun ξ => ?_, e ▸ k, fun s l =>
    (hasSum_newton (b := fun v k => (c v : ℂ) ^ k) (ψ := ψ) (by simp) (by exact e ▸ k) l).congr_fun fun 𝔫 => ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg vonMangoldt_nonneg]; exact div_le_of_le_mul₀ vonMangoldt_nonneg (by simp) ((le _).trans (mul_comm ..).le)
  simp only [euler, fun v => newton_eq (b := fun k => (c v : ℂ) ^ k) (α := c v) (β := 0) fun j p => by simp [p.ne'], sym_zero_right]
  exact congrArg (· * _ / _) (Circle.coeHom.map_finprod_of_injective Circle.coe_injective _)

theorem exists_modulus (h : IsChar 1 χ) : ∃ 𝔰 ≠ ⊥, ∀ {θ ψ}, W.Matches θ ψ → ψ.Primitive → ∀ n, (∀ x ∈ powers F n, ¬x.1.asIdeal ∣ 𝔰) →
    vonMangoldt n * W.terms (χ * θ) (Real.log n) = powerSum (fun x => χ (W.Fr x.1) ^ (x.2 : ℕ) * values ψ x) n := by
  obtain ⟨m, sum, hecke, large⟩ := exists_measures W
  have prob x : MeasureTheory.IsProbabilityMeasure (m x) := by
    obtain ⟨φ, top, k, e⟩ := (unramified W).one_mem
    exact MeasureTheory.isProbabilityMeasure_iff_real.2 (by simpa [← e] using hecke _ _ k (φ.primitive_of_top top) x)
  have fin := eventually_cofinite.1 ((large _ _ h).and (large _ _ (h.mul h.star)))
  refine ⟨∏ v ∈ fin.toFinset, v.asIdeal, prod_ne_zero_iff.2 fun v _ => v.ne_bot, fun {θ ψ} k p n good => ?_⟩
  obtain ⟨χ, rfl⟩ := exists_bounded h
  obtain ⟨θ, rfl⟩ := exists_bounded k.1
  refine (integral_slice W _).symm.trans ((sum n (χ * θ)).trans (sum_congr rfl fun x i => congrArg _ ?_))
  obtain ⟨a, b⟩ := not_not.1 fun n => good x i (dvd_prod_of_mem _ (fin.mem_toFinset.2 n))
  exact (integral_mul_eq χ (a x.2) (b x.2) θ).trans (by simp [h.map_pow, hecke _ _ k p])

theorem cancels (h : IsChar 1 χ) {c : Place F → Circle} (e : ∀ v, χ (W.Fr v) = c v) (entire : ∀ {θ ψ}, W.Matches θ ψ → W.poles (χ * θ) = 0) : Cancels c := by
  intro σ l
  obtain ⟨ε, p, o⟩ := exists_between (lt_min one_pos (div_pos (sub_pos.2 l) three_pos))
  obtain ⟨o, small⟩ := le_min_iff.1 o.le
  obtain ⟨𝔰, z, agree⟩ := exists_modulus W h
  obtain ⟨A, C, _, left⟩ := finite_left (finrank ℚ F) p o
  obtain ⟨D, scale⟩ := exists_scale_le W h p
  obtain ⟨E, factors⟩ := exists_factors_le (2 * finrank ℚ F) p
  obtain ⟨K, _, sum⟩ := exists_sum_le F A
  obtain ⟨J, _, conv⟩ := convexity (finrank ℚ F)
  obtain ⟨N, big⟩ := exists_nat_ge ((1 / 2 + ε) * D)
  refine ⟨N, K * C * rexp (E + ε * Real.log 𝔰.absNorm), fun ψ R x two w => ?_⟩
  obtain ⟨φ, prim, le, t, n, same⟩ := ψ.exists_primitive
  obtain ⟨θ, m⟩ := W.hecke φ
  obtain ⟨Λ, done⟩ : ∃ Λ, Completed (W.terms (χ * θ)) (W.scale (χ * θ)) 0 Λ := entire m ▸ W.completed (h.mul m.1)
  have bound (ξ) : ‖W.terms (χ * θ) ξ‖ ≤ finrank ℚ F := by simpa using W.norm_terms_le (h.mul m.1).norm_le ξ
  obtain ⟨a, b, coeff, series⟩ := exists_series c ψ
  have nz := mt Ideal.absNorm_eq_zero_iff.1 (mul_ne_zero z ψ.ne_bot)
  replace factors := factors (δ := logCoeff a - logCoeff (W.terms (χ * θ))) nz (fun n => by
      grw [Pi.sub_apply, logCoeff, logCoeff, ← mul_sub, norm_mul, norm_sub_le, b, bound, Complex.norm_of_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)),
        div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)]; simp [two_mul]) fun n k => by
      obtain ⟨x, i, d⟩ : ∃ x ∈ powers F n, x.1.asIdeal ∣ 𝔰 * ψ.𝔪 := by
        contrapose! k
        simp only [Pi.sub_apply, logCoeff, Complex.ofReal_div, div_mul_eq_mul_div, coeff, agree m prim n fun x i => mt (·.mul_right _) (k x i), sub_eq_zero]
        exact congrArg (· / _) (sum_congr rfl fun x i => by simp only [values, e, same _ (coprime_iff.2 (mt (·.mul_left _) (k x i)))])
      have q := isPrimePow_absNorm x.1
      exact ⟨_, Nat.mem_primeFactors.2 ⟨Nat.minFac_prime q.ne_one, (Nat.minFac_dvd _).trans (map_dvd _ d), nz⟩, _,
        (pow_mul _ _ x.2).trans ((congrArg (· ^ _) q.minFac_pow_factorization_eq).trans (mem_powers.1 i))⟩
  set δ := logCoeff a - logCoeff (W.terms (χ * θ))
  have extra (s) (l) := (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (factors s l).2)
  refine le_of_eq_of_le (by simp only [weight, mul_right_comm]) ((sum (b := fun 𝔫 => onIdeals c 𝔫 * ψ.χ 𝔫) (L := fun s => finite _ _ Λ s * (LSeries δ s).exp)
    (fun s l => ?_) (by simp) (.mul ⟨fun s i => (differentiable_finite done bound (by linarith [i.1])).differentiableWithinAt, _, by positivity, _, fun s i => conv done bound s i.1⟩
      ⟨fun s i => ?_, _, (Real.exp_pos _).le, 0, fun s i => (extra s (by linarith [i.1])).trans (by rw [pow_zero, mul_one])⟩)
    (fun s r => (norm_mul_le_of_le (left done bound s r) (extra s (by linarith))).trans (mul_right_comm ..).le) x).trans ?_)
  · simpa only [finite_eq done l, δ, LSeries_sub (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt b l))
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_lt bound l)), ← Complex.exp_add, add_sub_cancel] using series s l
  · exact (LSeries_hasDerivAt ((factors (1 / 8 : ℝ) le_rfl).1.abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_coe (i.1.trans_lt' (by norm_num))))).cexp.differentiableAt.differentiableWithinAt
  have r : 0 ≤ R.log := Real.log_nonneg (by linarith)
  grw [scale m prim (by simpa only [Within, t, n] using w) two, Real.log_le_log (Abelian.norm_pos φ.ne_bot)
    (Nat.cast_le.2 (Nat.le_of_dvd ψ.absNorm_pos (Ideal.absNorm_dvd_absNorm_of_le le))), ← Real.rpow_natCast R, Real.rpow_def_of_pos (by positivity),
    map_mul, Nat.cast_mul, Real.log_mul (Abelian.norm_pos z).ne' (Abelian.norm_pos ψ.ne_bot).ne']
  simp only [mul_assoc, ← Real.exp_add]
  gcongr _ * (_ * rexp ?_)
  linarith [mul_le_mul_of_nonneg_right big r, mul_le_mul_of_nonneg_right (show (1 / 2 + ε) ^ 2 + ε ≤ σ by nlinarith only [p, o, small]) (Real.log_natCast_nonneg ψ.𝔪.absNorm)]

end Abelian

theorem Weil.exists_matches (h : IsChar 1 χ) : ∃ ψ, W.Matches χ ψ := by
  by_contra! n
  refine not_cancels (fun v => ⟨χ (W.Fr v), mem_sphere_zero_iff_norm.2 (h.norm_eq _)⟩) (cancels W h (fun _ => rfl) fun {θ ψ} m =>
    Multiset.eq_zero_of_forall_notMem fun τ t => n (ψ⁻¹ * .power τ ⊤ top_ne_bot) ?_)
  obtain ⟨ρ, -, -, e⟩ := W.pole (d := 0) (h.mul m.1) t
  convert matches_mul (matches_star m) (matches_power W τ)
  ext g; simp [← sub_eq_zero.1 (e g).symm, mul_left_comm, Complex.conj_mul', m.1.norm_eq]

end Automorphic

import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.WienerIkehara

noncomputable section
namespace Automorphic
open NumberField Finset Filter Topology Known
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F) {σ : ℝ}

variable (F) in
theorem summable_higher (l : 1 / 2 < σ) : Summable fun v : Place F => if (pnorm v).Prime then 0 else ((pnorm v : ℝ) ^ σ)⁻¹ := by
  have s := (Real.summable_nat_rpow_inv.2 (by push_cast; linarith : 1 < (2 : ℕ) * σ)).mul_left (Module.finrank ℚ F : ℝ)
  refine summable_of_sum_le (fun _ => by dsimp; positivity) fun T => le_trans ?_ (s.sum_le_tsum (T.image (pnorm · |>.minFac)) fun _ _ => by positivity)
  calc _ ≤ ∑ v ∈ T, (((pnorm v).minFac : ℝ) ^ ((2 : ℕ) * σ))⁻¹ := sum_le_sum fun v _ => ?_
    _ ≤ _ := ?_
  · have := (pnorm v).minFac_pos
    split_ifs with n
    · positivity
    rw [Real.rpow_natCast_mul (by positivity)]; gcongr; exact mod_cast Nat.minFac_sq_le_self (one_lt_pnorm v).pos n
  rw [sum_comp (fun p : ℕ => ((p : ℝ) ^ ((2 : ℕ) * σ))⁻¹)]
  simp only [nsmul_eq_mul]; gcongr with p i
  obtain ⟨v, -, rfl⟩ := mem_image.1 i
  exact GaussianFoundations.HeckeCharacters₂.card_over_le (Nat.minFac_prime (one_lt_pnorm v).ne').one_lt fun _ k => (mem_filter.1 k).2

variable [HasFourth]

theorem summable_fourth {j} (o : j ≤ 4) (l : 1 < σ) : Summable fun v => rootSize f v ^ j / (pnorm v : ℝ) ^ σ := by
  obtain ⟨S, m⟩ := (HasFourth.moment f).exists
  refine ((((moment_iff.1 m σ l).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left 128).add
    ((summable_pnorm F l).mul_left 8)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_not_dvd f.level_ne_bot, S.eventually_cofinite_notMem] with v n i
  have p := rootSize_pos f v
  rw [Real.norm_of_nonneg (by positivity), Function.comp_apply, coeff_prime f i, ← mul_div_assoc, ← div_eq_mul_inv, ← add_div]
  have b : rootSize f v ^ 2 ≤ 8 * ‖f.α v + f.β v‖ ^ 2 + 2 := by simpa using rootSize_pow_le f n 1 1
  gcongr; grw [pow_le_pow_right₀ (one_le_rootSize f v) o, pow_mul _ 2 2, b]; nlinarith [sq_nonneg (8 * ‖f.α v + f.β v‖ ^ 2 - 2)]

theorem negligible : ∃ w : Place F → ℝ, Summable w ∧ ∀ᶠ v in cofinite,
    ∀ k ≠ 0, ¬(k = 1 ∧ (pnorm v).Prime) → (rootSize f v ^ 2 / (pnorm v : ℝ) ^ (9 / 10 : ℝ)) ^ k ≤ w v / 2 ^ k := by
  have s := summable_fourth f (j := 3) (σ := 21 / 20) (by simp) (by norm_num)
  refine ⟨_, (s.add (summable_higher F (σ := 3 / 5) (by norm_num))).mul_left 4, ?_⟩
  filter_upwards [s.tendsto_cofinite_zero.eventually_le_const one_pos,
    ((tendsto_rpow_atTop (y := 1 / 20) (by simp)).comp tendsto_pnorm).eventually_ge_atTop 2] with v a two k n c
  have e (τ : ℝ) (n : ℕ) (e : τ = 1 / 20 * n := by norm_num) : (pnorm v : ℝ) ^ τ = ((pnorm v : ℝ) ^ (1 / 20 : ℝ)) ^ n := by
    rw [e, Real.rpow_mul_natCast (by positivity)]
  have p := rootSize_pos f v
  rw [e (21 / 20) 21] at a ⊢
  rw [e (9 / 10) 18, e (3 / 5) 12]
  dsimp only [Function.comp_apply] at two
  generalize (pnorm v : ℝ) ^ (1 / 20 : ℝ) = z, rootSize f v = y at a two p
  have o : 1 ≤ z := one_le_two.trans two
  have u : y ≤ z ^ 7 := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (by rwa [← pow_mul, ← div_le_one (by positivity)])
  match k with
  | 1 =>
    have : y ^ 2 / z ^ 18 ≤ y ^ 3 / z ^ 21 + (z ^ 12)⁻¹ := by
      obtain k | k := le_total y (z ^ 3)
      · exact le_add_of_nonneg_of_le (by positivity) (by grw [k]; field_simp; rfl)
      · exact le_add_of_le_of_nonneg (by field_simp; exact k) (by positivity)
    rw [ite_eq_right (by simpa using c)]; linarith [show 0 ≤ y ^ 2 / z ^ 18 by positivity]
  | k + 2 =>
    have half : y ^ 2 / z ^ 18 ≤ 2⁻¹ := by grw [u]; field_simp; exact two.trans (le_self_pow₀ o (by simp))
    have sq : (y ^ 2 / z ^ 18) ^ 2 ≤ y ^ 3 / z ^ 21 + if (pnorm v).Prime then 0 else (z ^ 12)⁻¹ :=
      le_add_of_le_of_nonneg (by field_simp; exact u.trans (pow_le_pow_right₀ o (by simp))) (by positivity)
    grw [pow_add, sq, half, inv_pow]; exact le_of_eq (by ring)

theorem exists_rest : ∀ᶠ S in atTop, ∃ R : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ R s) ∧ ∀ s, Summable (logTerm f 1 S s) →
    ∑' x, logTerm f 1 S s x = R s + ∑' v : {v // v ∉ S}, onPrimes (fun v => (‖f.α v + f.β v‖ ^ 2 : ℝ)) v / pnorm v.1 ^ s := by
  obtain ⟨w, W, b⟩ := negligible f
  filter_upwards [eventually_outside b] with S b
  let A := {x : {v // v ∉ S} × ℕ+ | x.2 = 1 ∧ (pnorm x.1.1).Prime}
  have s : Summable fun x => ‖Aᶜ.indicator (fun x => (logCoeff f 1 x.1 x.2 : ℂ)) x‖ / ((pnorm x.1.1 ^ (x.2 : ℕ) : ℕ) : ℝ) ^ (9 / 10 : ℝ) := by
    refine (((W.abs.subtype (· ∉ S)).mul_of_nonneg (summable_geometric_two.comp_injective PNat.coe_injective) (fun _ => abs_nonneg _)
      fun _ => by simp).mul_left (4 : ℝ)).of_nonneg_of_le (fun _ => by positivity) fun ⟨v, k⟩ => ?_
    dsimp only [Function.comp_apply]
    by_cases i : (v, k) ∈ A
    · rw [Set.indicator_of_notMem (not_not.2 i), norm_zero, zero_div]; positivity
    have p := rootSize_pos f v
    grw [Set.indicator_of_mem i, Complex.norm_of_nonneg (logCoeff_nonneg ..), logCoeff, div_le_self (sq_nonneg _) (mod_cast k.pos),
      norm_sym_le (r := rootSize f v ^ (k : ℕ)) (by grw [norm_pow, norm_α_le]) (by grw [norm_pow, norm_β_le]), ← le_abs_self, one_div_pow, mul_one_div,
      ← b v v.2 k k.ne_zero (by simpa [A] using i), Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
    exact le_of_eq (by ring)
  refine ⟨_, fun z l => (dirichlet_deriv s (by simp) (by linarith)).1, fun s t => ?_⟩
  rw [← A.indicator_compl_add_self (logTerm f 1 S s), Pi.add_def, (t.indicator _).tsum_add (t.indicator _)]
  congr 1
  · exact tsum_congr fun x => by by_cases i : x ∈ A <;> simp [i, logTerm_eq]
  rw [← (Prod.mk_left_injective (1 : ℕ+)).tsum_eq fun x n => ⟨x.1, Prod.ext rfl (Set.mem_of_indicator_ne_zero n).1.symm⟩]
  exact tsum_congr fun v => by by_cases i : (pnorm v.1).Prime <;> simp [A, i, logTerm_eq, onPrimes]

variable [RankinSelberg]

theorem mean_eigenvalue : Mean (fun v => (‖f.α v + f.β v‖ ^ 2 : ℝ)) 1 := fun t => by
  obtain ⟨S, ⟨G, -, a, e⟩, R, r, k⟩ := ((RankinSelberg.out f).and (exists_rest f)).exists
  set g : Place F → ℂ := fun v => (‖f.α v + f.β v‖ ^ 2 : ℝ)
  have sum (σ : ℝ) (l : 1 < σ) : Summable fun v => ‖onPrimes g v‖ / (pnorm v : ℝ) ^ σ :=
    ((summable_fourth f (j := 2) (by simp) l).mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun v => by
      have p := rootSize_pos f v
      have : ‖onPrimes g v‖ ≤ ‖f.α v + f.β v‖ ^ 2 := by unfold onPrimes; split <;> simp [g]
      grw [this, norm_add_le, norm_α_le, norm_β_le]; exact le_of_eq (by ring)
  have E : Euler g fun s => Complex.exp (∑' x, logTerm f 1 S s x) := by
    refine ⟨sum, fun s => Complex.exp (R s - ∑' v : S, onPrimes g v / pnorm v.1 ^ s), fun s l =>
      ⟨((r s l).sub (dirichlet_deriv .of_finite one_half_pos (by linarith)).1).cexp, by simp⟩, fun s l => ?_⟩
    rw [← Complex.exp_add, k s (e s l).1, primeSeries, S.tsum_subtype fun v => onPrimes g v / pnorm v ^ s,
      ← (Summable.of_norm ((sum _ l).congr fun v => (norm_div_cpow (one_pos.trans l).ne' ..).symm)).sum_add_tsum_subtype_compl S]
    ring_nf
  obtain ⟨u, n⟩ := a (1 + t * .I) (by simp)
  have o : analyticOrderAt (· - 1) (1 + t * Complex.I) = if t = 0 then 1 else 0 := by split <;> simp [*]
  convert E.residue (A := (· - 1)) (by fun_prop) (by rw [o]; split <;> simp) u fun s l => (e s l).2
  rw [analyticOrderNatAt, analyticOrderNatAt, o, u.analyticOrderAt_eq_zero.2 n]; split <;> simp

theorem meanSquare_eigenvalue : MeanSquare (f.α + f.β) 1 := fun ℓ l =>
  mul_comm 1 ℓ ▸ Mean.tendsto (r := 1) (mean_eigenvalue f) (fun _ => sq_nonneg _) l

end Automorphic

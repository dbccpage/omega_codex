import Gln.GaussianModel.RankTwo.Planes.Directions
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations GaussianFoundations.Motives Maass Planes NumberField
open NumberField.HeightOneSpectrum (adicAbv)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {z : (Degrees.divisors L).P} {x : Fld} {u : FldInt}

theorem power_one_nonneg : 0 ≤ power W p 1 := power_nonneg zero_le_one

instance : Fact (W.infty ⊓ power W p 1 = 0) := fact_infty power_one_nonneg (power_le zero_le_one)

variable (W p) in
abbrev IntegralAtPrime := W.Integral (power W p 1)

theorem adicAbv_above (p : RayPrime) (x : Fld) : adicAbv ClassFld p.above (algebraMap _ _ x) = ‖p.toPadic x‖ := by
  have le {y : 𝓞 ClassFld} (m : y ∈ p.above.asIdeal) : adicAbv ClassFld p.above y ≤ (p.1 : ℝ)⁻¹ := by
    refine (abs_le_of_mem (𝔭 := p.above) (x := y) (j := 1) (by simpa)).trans_eq ?_
    erw [p.absNorm_above]; simp [Real.exp_neg, Real.exp_log (prime_pos p)]
  have lt := inv_lt_one_of_one_lt₀ (one_lt_prime p)
  obtain ⟨c, -, h⟩ := p.eq_abv_rpow_of_mem (w := (adicAbv ClassFld p.above).comp (algebraMap Fld ClassFld).injective)
    (fun a b => (congrArg (adicAbv ClassFld p.above) (map_add (algebraMap Fld ClassFld) a b)).trans_le (NumberField.HeightOneSpectrum.adicAbv_add_le_max ..))
    fun _ m => (le m).trans_lt lt
  have e : adicAbv ClassFld p.above p.1 = (p.1 : ℝ)⁻¹ := le_antisymm (le (y := p.1) (p.absNorm_above ▸ p.above.asIdeal.absNorm_mem)) (by
    simpa [p.2.factorization_self, Real.exp_neg, Real.exp_log (prime_pos p)] using
      abs_natCast_ge p.2 p.absNorm_above (p.norm_eq ▸ datum.unramified p.out) p.2.ne_zero)
  replace h (x : Fld) : adicAbv ClassFld p.above (algebraMap _ _ x) = ‖p.toPadic x‖ ^ c := h x
  obtain rfl : 1 = c := (Real.rpow_right_inj (inv_pos.2 (prime_pos p)) lt.ne).1 (by simpa [e] using h p.1)
  rw [h, Real.rpow_one]

section
variable (n : (power W p 1).1 z ≠ 0)
include n

theorem size_emb (x : Fld) : (W.size (datum.emb x)).1 z = Real.log ‖p.toPadic x‖ / Real.log p * (power W p 1).1 z := by
  rw [W.size_eq, AllFields.divisor_apply (v := some p.above) (right_ne_zero_of_mul n), ← adicAbv_above]
  change _ = _ * (1 * Real.log p * ((W.wide datum.datumEmbedding).div (some p.above)).1 z)
  rw [one_mul, ← mul_assoc, div_mul_cancel₀ _ (log_prime_pos p).ne']; rfl

theorem size_emb_nonpos (h : ‖p.toPadic x‖ ≤ 1) : (W.size (datum.emb x)).1 z ≤ 0 := (size_emb n x).trans_le <|
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) h) (log_prime_pos p).le) (power_one_nonneg (W := W) z)

theorem size_gen : (W.size (intEmb p.gen)).1 z = -(power W p 1).1 z := (size_emb n p.gen).trans (by simp [neg_div_self (log_prime_pos p).ne'])

theorem size_gen_inv : (W.size (intEmb p.gen)⁻¹).1 z = (power W p 1).1 z := by
  simpa [div_self (log_prime_pos p).ne'] using! size_emb n (p.gen : Fld)⁻¹

theorem size_prime : (W.size (p : ℕ)).1 z = -(power W p 1).1 z := by simpa [neg_div_self (log_prime_pos p).ne'] using size_emb n (p : ℕ)

theorem size_prime_inv : (W.size ((p : ℕ) : Qbar)⁻¹).1 z = (power W p 1).1 z := by
  simpa [div_self (log_prime_pos p).ne'] using size_emb n ((p : ℕ) : Fld)⁻¹

end

theorem powers_emb (h : ‖p.toPadic x‖ ≤ 1) : Powers (IntegralAtPrime W p) (datum.emb x) := .of_size fun _ n => size_emb_nonpos n h

@[simp] theorem powers_intEmb (u : FldInt) : Powers (IntegralAtPrime W p) (intEmb u) := powers_emb (p.norm_int_le u)

theorem powers_intEmb_inv (h : u ∉ p.asIdeal) : Powers (IntegralAtPrime W p) (intEmb u)⁻¹ := by
  simpa using! powers_emb (W := W) (p := p) (x := (u : Fld)⁻¹) (by simp [p.notMem_iff_norm.1 h])

theorem powers_inv {u : ℤ} (h : ¬((p : ℕ) : ℤ) ∣ u) : Powers (IntegralAtPrime W p) (u : Qbar)⁻¹ := by
  simpa using powers_intEmb_inv (W := W) (p := p) (u := u) (by simpa [h] using p.intCast_mem_pow (k := 1) (j := u))

theorem powers_gen_div : Powers (IntegralAtPrime W p) (intEmb p.gen / (p : ℕ)) := by
  simpa using! powers_emb (W := W) (p := p) (x := p.gen / (p : ℕ)) (by simp [p.2.ne_zero])

theorem powers_div_gen : Powers (IntegralAtPrime W p) ((p : ℕ) / intEmb p.gen) := by
  simpa using! powers_emb (W := W) (p := p) (x := (p : ℕ) / p.gen) (by simp [p.2.ne_zero])

theorem powers_mu_inv : Powers (IntegralAtPrime W p) (intEmb auxMu)⁻¹ := powers_intEmb_inv p.mu_notMem

theorem intEmb_ne_zero (h : u ∉ p.asIdeal) : intEmb u ≠ 0 := fun e => h (by simp_all [intEmb])

end RankTwoForms.Points.Rows

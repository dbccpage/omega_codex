import Gln.GaussianModel.RankTwo.Planes.Directions

namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Filter NumberField IsDedekindDomain
open NumberField.HeightOneSpectrum (adicAbv)
open GaussianFoundations.Motives (Qbar)
open scoped Nat
variable {τ : Scale} {L : Lin} [World L] {K : Type} [Field K] [NumberField K]

theorem exists_ideal {a : 𝓞 K} (z : a ≠ 0) {k : ℕ} (p : 0 < k) : ∃ (m : ℕ) (𝔭 : HeightOneSpectrum (𝓞 K)), k ∣ m ∧ m * a - 1 ∈ 𝔭.asIdeal := by
  obtain ⟨m, h⟩ := (eventually_all.2 fun σ : K →+* ℂ => (tendsto_natCast_atTop_atTop.atTop_mul_const
    (show 0 < ‖σ (k * a)‖ by simp [z, p])).eventually_gt_atTop 2).exists
  have l (σ : K →+* ℂ) : 1 < ‖σ (↑(m * k) * a - 1 : 𝓞 K)‖ := by
    have := norm_sub_norm_le (m * σ (k * a)) 1; have := h σ
    simp [mul_assoc] at *; linarith
  obtain ⟨I, M, e⟩ := exists_max_ideal_of_mem_nonunits (a := ↑(m * k) * a - 1) fun u => by
    obtain ⟨b, e⟩ := u.exists_right_inv
    obtain ⟨σ, o⟩ := exists_conjugate_one_le_norm (right_ne_zero_of_mul_eq_one e)
    have := congr(‖σ (algebraMap _ K $e)‖)
    rw [map_mul, map_mul, norm_mul, map_one, map_one, norm_one] at this
    exact (one_lt_mul_of_lt_of_le (l σ) o).ne' this
  exact ⟨m * k, ⟨I, M.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField M (RingOfIntegers.not_isField K)⟩, by simp, e⟩

theorem abs_of_mem {𝔭 : HeightOneSpectrum (𝓞 K)} {x : 𝓞 K} (h : x ∈ 𝔭.asIdeal) : adicAbv K 𝔭 x ≤ (𝔭.asIdeal.absNorm : ℝ)⁻¹ := by
  have := (𝔭.intValuation_le_pow_iff_mem x 1).2 (by simpa)
  rw [HeightOneSpectrum.adicAbv_def, 𝔭.valuation_of_algebraMap]
  exact (NNReal.coe_le_coe.2 ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭)).monotone this)).trans
    (by rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]; exact le_of_eq (congrArg NNReal.toReal (zpow_neg_one _)))

theorem exists_rational (W : AllFields τ L) (B : G) {s w : Leg} {h : ℝ} (e : K →+* Qbar) {α : K} (z : α ≠ 0) (l : (w : ℝ) ≤ s) (p : 0 < h) (M : ℝ) :
    ∃ V B', Modulus W V ∧ M ≤ ddeg V ∧ Congruent W V h ⟨B, s, w, e α⟩ ⟨B', s, w, 0⟩ := by
  have q := w.pos
  obtain ⟨n, n₀, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ α)).exists_integral_multiple
  obtain ⟨N, H⟩ := eventually_atTop.1 ((((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos p q)).atTop_mul_const
    (W.wide e).unit_pos).eventually_ge_atTop M)
  obtain ⟨a, ea⟩ : ∃ a : 𝓞 K, a = n * α := ⟨⟨_, i⟩, zsmul_eq_mul ..⟩
  obtain ⟨m, 𝔭, d, k⟩ := exists_ideal (a := a) (by rintro rfl; simp [z, n₀] at ea) (k := N ! * ⌊(s : ℝ) / w⌋₊ ! * n.natAbs) (by positivity)
  have off {x} (d : x ∣ m * a) : x ∉ 𝔭.asIdeal := fun h => 𝔭.isPrime.one_notMem (by simpa using sub_mem (Ideal.mem_of_dvd _ d h) k)
  have one {x : 𝓞 K} (d : x ∣ m * a) : adicAbv K 𝔭 x = 1 := (𝔭.adicAbv_coe_eq_one_iff _ x).2 (off d)
  have nat {x : ℕ} (k : x ∣ N ! * ⌊(s : ℝ) / w⌋₊ ! * n.natAbs) : (x : 𝓞 K) ∣ m * a := (Nat.cast_dvd_cast (k.trans d)).mul_right _
  have fac {j : ℕ} (l : j ≤ ⌊(s : ℝ) / w⌋₊) : Spot.abs (some 𝔭) (j ! : K) = 1 := by
    simpa [Spot.abs] using one (nat (((Nat.factorial_dvd_factorial l).mul_left _).mul_right _))
  have n₁ : adicAbv K 𝔭 n = 1 := by
    simpa using one ((Int.cast_dvd_cast _ _ (Int.dvd_natAbs_self (a := n))).trans (by rw [Int.cast_natCast]; exact nat (dvd_mul_left ..)))
  have m₁ : adicAbv K 𝔭 m = 1 := by simpa using one (dvd_mul_right ..)
  have α₁ : adicAbv K 𝔭 α = 1 := by simpa [ea, n₁] using one (dvd_mul_left ..)
  have m₀ : m ≠ 0 := by rintro rfl; simp at m₁
  have o : (1 : ℝ) < 𝔭.asIdeal.absNorm := mod_cast HeightOneSpectrum.one_lt_absNorm 𝔭
  obtain ⟨π, mem, -⟩ := exists_div_le (W := W) e 𝔭
  obtain ⟨x, ζ, b⟩ : IsCoprime (π : ℤ) (m * n) := (Nat.prime_iff_prime_int.1 π.2).coprime_iff_not_dvd.2 fun d =>
    (𝔭.adicAbv_coe_eq_one_iff (K := K) (HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭) (m * n)).1
      (show adicAbv K 𝔭 (m * n : 𝓞 K) = 1 by simp [m₁, n₁]) (Ideal.mem_of_dvd _ (by simpa using Int.cast_dvd_cast (α := 𝓞 K) _ _ d) mem)
  have c := Exact.of_close (W := W) (B := B) (α := α) (α' := ζ) e {𝔭} (fun _ => Real.log 𝔭.asIdeal.absNorm) l p.le <| by
    simp only [Finset.mem_singleton, forall_eq]
    refine ⟨by positivity, fun j l => by simpa [fac (Nat.le_floor l)] using abs_choose_le (𝔭 := 𝔭) (α := α) α₁.le j, ?_⟩
    rw [fac le_rfl, Real.exp_neg, Real.exp_log (by linarith), show α - ζ = (m * a - 1 + x * π.1 : 𝓞 K) / (m * n) by
      have := congrArg (Int.cast : ℤ → K) b
      simp [ea] at this ⊢; field_simp; linear_combination -this]
    simpa only [Spot.abs, map_div₀, map_mul, m₁, n₁, one_mul, div_one] using abs_of_mem (add_mem k (Ideal.mul_mem_left _ (x : 𝓞 K) mem))
  refine ⟨_, _, modulus_ideals e (fun _ _ => by positivity) (by simpa [p, q] using Real.log_pos o), ?_,
    (c.congruent.trans (R := ⟨B * upper (ζ : Adele), s, w, 0⟩) (h' := 0) (.near (by simpa using (Near.upper_int (B := B) (α := 0) l ζ).symm))).mono (add_zero h).le⟩
  simpa [(W.wide e).divisorDegree_div] using H 𝔭.asIdeal.absNorm (le_of_not_ge fun l =>
    off (nat (((Nat.dvd_factorial (HeightOneSpectrum.one_lt_absNorm 𝔭).le l).mul_right _).mul_right _)) 𝔭.asIdeal.absNorm_mem)

end RankTwoForms.Planes.Codes

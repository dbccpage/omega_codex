import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.PeakedTheta.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Peak.Series
open Real Filter Topology Polynomial Theta Matrix

theorem cauchy {a : ℕ → ℂ} {f : ℂ → ℂ} {b M : ℝ} (h : ∀ᶠ t in 𝓝 0, HasSum (fun n => a n * t ^ n) (f t))
    (an : ∀ t, ‖t‖ ≤ exp (-b) → DifferentiableAt ℂ f t) (bd : ∀ t, ‖t‖ ≤ exp (-b) → ‖f t‖ ≤ M) (m : ℕ) :
    ‖a m‖ ≤ M * exp (m * b) := by
  have p : HasFPowerSeriesAt f (.ofScalars ℂ a) 0 := hasFPowerSeriesAt_iff.2 <| h.mono fun t h => by
    simpa [mul_comm] using h
  have e := congrArg (·.coeff m) (p.eq_formalMultilinearSeries p.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at e
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := 0) m (exp_pos (-b))
    (DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 0 (exp (-b)))
      (fun t ht => (an t (by simpa using ht)).differentiableWithinAt) le_rfl) (fun t ht => bd t (by simp_all))
  rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine this.trans_eq ?_
  rw [← exp_nat_mul, mul_neg, exp_neg, div_inv_eq_mul]
  ring

theorem bounded {f : ℂ → ℂ} {ρ : ℝ} (an : ∀ t, ‖t‖ ≤ ρ → DifferentiableAt ℂ f t) : ∃ M, ∀ t, ‖t‖ ≤ ρ → ‖f t‖ ≤ M := by
  simpa using (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (f := f)
    fun t ht => (an t (by simpa using ht)).continuousAt.continuousWithinAt

theorem hasSum_mul (P : ℂ[X]) {f : PowerSeries ℂ} {t s : ℂ} (h : HasSum (fun n => f.coeff n * t ^ n) s) :
    HasSum (fun n => ((P : PowerSeries ℂ) * f).coeff n * t ^ n) (P.eval t * s) := by
  induction P using Polynomial.induction_on with
  | C a => simpa [mul_assoc] using h.mul_left a
  | add p q a b => simpa [add_mul] using a.add b
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ k = Q at ih
    rw [← hasSum_nat_add_iff' 1, Polynomial.coe_mul, Polynomial.coe_X, mul_right_comm]
    convert! ih.mul_right t using 1
    · simp only [PowerSeries.coeff_succ_mul_X, pow_succ, ← mul_assoc]
    · simp; ring

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (B : GL ι ℤ_[ℓ]) {n : ℕ}

def tors (n : ℕ) (a : ι → ℤ) : Tors ℓ ι n := padicMatrixToZModPow n B.val *ᵥ fun i => a i

theorem tors_eq (a : ι → ℤ) : tors B n a = fun k => PadicInt.toZModPow n ((B.val *ᵥ fun i => a i) k) := by
  ext k; simp [tors, padicMatrixToZModPow, mulVec, dotProduct]

theorem modN_inv_mulVec_mulVec (a : ι → ZMod (ℓ ^ n)) : padicMatrixToZModPow n (B⁻¹).val *ᵥ padicMatrixToZModPow n B.val *ᵥ a = a := by
  rw [mulVec_mulVec, padicMatrixToZModPow, padicMatrixToZModPow, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

theorem tors_surjective : Function.Surjective (tors B n) := fun a =>
  ⟨fun i => ((padicMatrixToZModPow n (B⁻¹).val *ᵥ a) i).valMinAbs, by
    simp only [tors, ZMod.coe_valMinAbs]
    exact modN_inv_mulVec_mulVec B⁻¹ a⟩

theorem torsDist_le (a k u : ι → ℤ) :
    torsDist B (tors B n a) (tors B n k) ≤ ‖fun i => (a i - k i + (ℓ ^ n : ℕ) * u i : ℝ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (norm_le_pi_norm _ i)
  rw [tors, tors, ← mulVec_sub, modN_inv_mulVec_mulVec]
  have := ZMod.natAbs_min_of_le_div_two (ℓ ^ n) ((a i - k i : ZMod (ℓ ^ n)).valMinAbs) (a i - k i + (ℓ ^ n : ℕ) * u i)
    (by rw [ZMod.coe_valMinAbs, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self]; simp)
    (ZMod.natAbs_valMinAbs_le _)
  simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).2 this

theorem exists_centre {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (period : (ι → ℝ) ≃ₗ[ℝ] E) {A : Matrix ι ι ℤ}
    (hA : IsUnit A) {c : ℝ} (h : ∀ a, ‖a‖ ≤ c * ‖period (intMat ℝ A *ᵥ a)‖) (n : ℕ) (z : E) :
    ∃ k, ∀ a u : ι → ℤ, torsDist B (tors B n a) k ≤
      c * ‖(period fun i => (A *ᵥ a) i) - z + period fun i => (ℓ ^ n : ℕ) * u i‖ + 1 := by
  obtain ⟨z, rfl⟩ := period.surjective z
  obtain ⟨y, rfl⟩ := (mulVec_surjective_iff_isUnit (A := intMat ℝ A)).2 (hA.map (Int.castRingHom ℝ).mapMatrix) z
  refine ⟨tors B n fun i => ⌊y i⌋, fun a u => ?_⟩
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hA u
  refine (torsDist_le B a _ u).trans ?_
  have e : (fun i => (a i - ⌊y i⌋ + (ℓ ^ n : ℕ) * u i : ℝ)) =
      ((fun i => (a i : ℝ)) - y + ((ℓ ^ n : ℕ) : ℝ) • fun i => (u i : ℝ)) + fun i => Int.fract (y i) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Int.fract, smul_eq_mul]; ring
  rw [e]
  refine norm_add_le_of_le ((h _).trans_eq ?_) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
  · rw [← map_sub, ← map_add, mulVec_add, mulVec_sub, mulVec_smul]
    congr 3
    ext i
    simp [mulVec, dotProduct]
  · rw [norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

end ShtukaTheory.Abelian.Peak.Series

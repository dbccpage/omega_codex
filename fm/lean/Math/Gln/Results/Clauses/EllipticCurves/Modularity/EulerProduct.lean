import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Reciprocity.FontaineMazur.EllipticCurves.LocalFactors

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F))

theorem factor_of_good (h : TotallyRealModularity.Good W v) : factor W v = 1 - C (TotallyRealModularity.a W v) * X + C (TotallyRealModularity.q v : ℤ) * X ^ 2 := by
  have h' : (TotallyRealModularity.minEq W v).HasGoodReduction (v.adicCompletionIntegers F) := h
  rw [FontaineMazurTheory.Elliptic.factor, WeierstrassCurve.localPolynomial, if_pos h', TotallyRealModularity.HasseBoundPowerSeries.cq]
  rfl

theorem factor_of_bad (h : ¬TotallyRealModularity.Good W v) : factor W v = 1 - C (TotallyRealModularity.badReductionCoefficient W v) * X := by
  have h' : ¬(TotallyRealModularity.minEq W v).HasGoodReduction (v.adicCompletionIntegers F) := h
  rw [FontaineMazurTheory.Elliptic.factor, WeierstrassCurve.localPolynomial, if_neg h', TotallyRealModularity.badReductionCoefficient]
  split_ifs <;> simp

theorem traceAt_of_good (h : TotallyRealModularity.Good W v) : traceAt W v = TotallyRealModularity.a W v := by
  rw [traceAt, factor_of_good W v h, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_one, coeff_X_pow, coeff_one]
  simp

theorem isGood_of_good (h : TotallyRealModularity.Good W v) : IsGood W v := by
  rw [IsGood, traceAt_of_good W v h]
  exact factor_of_good W v h

theorem abs_aBad_le : |TotallyRealModularity.badReductionCoefficient W v| ≤ 1 := by
  rw [TotallyRealModularity.badReductionCoefficient]
  split_ifs <;> simp

theorem exists_roots [W.IsElliptic] : ∃ α β : ℂ, ∃ x y : ℤ, factor W v = 1 - C x * X + C y * X ^ 2 ∧ α + β = x ∧ α * β = y ∧
    ‖α‖ ≤ √(TotallyRealModularity.q v) ∧ ‖β‖ ≤ √(TotallyRealModularity.q v) := by
  by_cases h : TotallyRealModularity.Good W v
  · have h1 : TotallyRealModularity.a W v ^ 2 ≤ 4 * (TotallyRealModularity.q v : ℤ) := traceAt_of_good W v h ▸ traceAt_sq_le W v
    have h2 : (TotallyRealModularity.a W v : ℝ) ^ 2 ≤ 4 * (TotallyRealModularity.q v : ℝ) := by exact_mod_cast h1
    have h3 : |(TotallyRealModularity.a W v : ℝ)| ≤ 2 * √(TotallyRealModularity.q v : ℝ) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    obtain ⟨α, β, e1, e2, n1, n2⟩ := TotallyRealModularity.HasseBoundPowerSeries.roots _ _ (Nat.cast_nonneg _) h3
    exact ⟨α, β, _, _, factor_of_good W v h, by exact_mod_cast e1, by exact_mod_cast e2, n1.le, n2.le⟩
  · refine ⟨TotallyRealModularity.badReductionCoefficient W v, 0, TotallyRealModularity.badReductionCoefficient W v, 0, by simpa using factor_of_bad W v h, by simp, by simp, ?_, by simp⟩
    have h1 : (1 : ℝ) ≤ √(TotallyRealModularity.q v : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by have := TotallyRealModularity.HasseBoundPowerSeries.q2 v; omega : 1 ≤ TotallyRealModularity.q v))
    have h2 : |(TotallyRealModularity.badReductionCoefficient W v : ℝ)| ≤ 1 := by exact_mod_cast abs_aBad_le W v
    rw [Complex.norm_intCast]
    exact h2.trans h1

theorem st_series : St_series := by
  intro F _ _ W _
  refine ⟨fun v => ⟨fun h => ⟨isGood_of_good W v h, factor_of_good W v h⟩, factor_of_bad W v⟩, fun s hs => ?_⟩
  choose α β x y hf h1 h2 ha hb using fun v => exists_roots W v
  have key : ∀ v, (TotallyRealModularity.HasseBoundPowerSeries.ps W v).map (Int.castRingHom ℂ) = TotallyRealModularity.HasseBoundPowerSeries.geo (α v) * TotallyRealModularity.HasseBoundPowerSeries.geo (β v) := fun v => by
    rw [← TotallyRealModularity.HasseBoundPowerSeries.map_inv (x v) (y v) (h1 v) (h2 v), ← hf v]
    rfl
  have e : (fun v => (aeval ((TotallyRealModularity.q v : ℂ) ^ (-s)) (factor W v))⁻¹) =
      fun v => ((1 - α v * (TotallyRealModularity.q v : ℂ) ^ (-s)) * (1 - β v * (TotallyRealModularity.q v : ℂ) ^ (-s)))⁻¹ := by
    funext v
    congr 1
    rw [hf v]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, eq_intCast, map_intCast]
    rw [← h1 v, ← h2 v]
    ring
  rw [e]
  exact TotallyRealModularity.HasseBoundPowerSeries.euler W key ha hb hs

end MainClauses.ArithmeticGeometry.Elliptic

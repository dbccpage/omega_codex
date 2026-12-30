import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AnalyticSteps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AbelSummation
import Gln.Results.Clauses.EllipticCurves.SatoTate.ThreeLaws

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Complex
open FontaineMazurTheory.SatoTate
open GeneralLinearForms.MainStatements₂ (PrimeSum)

namespace MainClauses.ArithmeticGeometry.Joint
open Law.Three

namespace PartialSummation
variable {K : Type} [Field K] [NumberField K]

def placesNormLe (K : Type) [Field K] [NumberField K] (x : ℝ) : Finset (RamanujanSelberg.Pl K) := (finite_le x).toFinset
def placeAbsNorm (v : RamanujanSelberg.Pl K) : ℕ := Ideal.absNorm v.asIdeal

theorem mem_upTo (x : ℝ) (v : RamanujanSelberg.Pl K) : v ∈ placesNormLe K x ↔ (placeAbsNorm v : ℝ) ≤ x := (finite_le x).mem_toFinset

theorem two_le (v : RamanujanSelberg.Pl K) : 2 ≤ placeAbsNorm v :=
  Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot, mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top⟩

variable {a : RamanujanSelberg.Pl K → ℂ} {m : ℂ}

theorem weighted_iff : HasWeightedMean a m ↔ Tendsto (fun x : ℝ => (∑ v ∈ placesNormLe K x, a v * Real.log (placeAbsNorm v)) / x) atTop (𝓝 m) :=
  tendsto_congr fun x => congrArg (· / (x : ℂ)) (sum_le x _)

theorem logarithmic_iff : HasLogarithmicMean a m ↔ Tendsto (fun x : ℝ => (∑ v ∈ placesNormLe K x, a v * Real.log (placeAbsNorm v) / (placeAbsNorm v : ℝ)) / Real.log x) atTop (𝓝 m) :=
  tendsto_congr fun x => congrArg (· / (Real.log x : ℂ)) (sum_le x _)

theorem primeSum_big {M : ℝ → ℂ} (h : PrimeSum a M) : (fun x : ℝ => ∑ v ∈ placesNormLe K x, a v * Real.log (placeAbsNorm v) - M x) =O[atTop] fun x => √x * Real.log x ^ 2 :=
  h.congr_left fun x => congrArg (· - M x) (sum_le x _)

theorem natural_iff : HasNaturalMean a m ↔ Tendsto (fun x : ℝ => (∑ v ∈ placesNormLe K x, a v) / (placesNormLe K x).card) atTop (𝓝 m) := by
  have e {x : ℝ} (hx : 0 ≤ x) : placesNormLe K x = smallPrimes K ⌊x⌋₊ := Finset.ext fun v =>
    (mem_upTo x v).trans ((Nat.le_floor_iff hx).symm.trans (finite_primesUpTo K ⌊x⌋₊).mem_toFinset.symm)
  rw [hasNaturalMean_iff_smallPrimes]
  refine ⟨fun h => (h.comp tendsto_nat_floor_atTop).congr' ?_, fun h => (h.comp tendsto_natCast_atTop_atTop).congr fun X => ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [e hx]
    rfl
  · rw [Function.comp, e X.cast_nonneg, Nat.floor_natCast]

theorem weighted (h : PrimeSum a fun x => m * x) : HasWeightedMean a m := by
  have := (error_small (primeSum_big h)).add_const m
  rw [zero_add] at this
  refine weighted_iff.2 (this.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [sub_div, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hx.ne'), sub_add_cancel]

theorem logarithmic {T : Multiset ℝ} (h : PrimeSum a (primeNumberMainTerm T)) : HasLogarithmicMean a (T.count 0) :=
  logarithmic_iff.2 (log_mean mem_upTo two_le _ T (primeSum_big h))

theorem isMean {P Γ : Type} (g : P → Γ) {s : ℝ → Finset P} {w : P → ℝ} (pos : ∀ v, 0 ≤ w v) {d : ℝ → ℂ} (one : Tendsto (fun x => (∑ v ∈ s x, (w v : ℂ)) / d x) atTop (𝓝 1)) :
    SatoTateMaximalCompact.WeylCriterionMean.IsMean fun f m => Tendsto (fun x => (∑ v ∈ s x, f (g v) * w v) / d x) atTop (𝓝 m) where
  const c := by simpa only [mul_one, ← Finset.mul_sum, mul_div_assoc] using one.const_mul c
  add p q := by simpa only [add_mul, Finset.sum_add_distrib, add_div] using p.add q
  const_mul c p := by simpa only [mul_assoc, ← Finset.mul_sum, mul_div_assoc] using p.const_mul c
  near h := near pos one fun ε hε => let ⟨b, t, p, q, r⟩ := h ε hε; ⟨fun v => b (g v), t, p, q, fun _ => r _⟩

end PartialSummation
open PartialSummation

theorem s_means : St_means := fun K _ _ pnt => by
  have one := weighted_iff.1 (weighted (m := 1) (by simpa only [one_mul] using pnt))
  have e : primeNumberMainTerm {0} = fun x : ℝ => (x : ℂ) := funext fun x => (show main {0} x = x by simp [main, expImaginaryMul_zero_left])
  have one' := logarithmic_iff.1 (logarithmic (T := {0}) (e ▸ pnt))
  simp only [one_mul, Multiset.count_singleton_self, Nat.cast_one, ← ofReal_div] at one one'
  have theta : Tendsto (fun x : ℝ => (∑ v ∈ placesNormLe K x, Real.log (placeAbsNorm v)) / x) atTop (𝓝 1) :=
    ((continuous_re.tendsto 1).comp one).congr fun x => by rw [Function.comp, ← ofReal_sum, ← ofReal_div, ofReal_re]
  refine ⟨fun a m ⟨C, bd⟩ => weighted_iff.trans ((natural mem_upTo two_le theta bd m).trans natural_iff.symm), fun a T => logarithmic, fun a m => weighted,
    fun a T m p w => main_zero (m := m) ?_, fun Γ g => ⟨?_, ?_⟩⟩
  · show Tendsto (fun x : ℝ => primeNumberMainTerm T x / x) atTop (𝓝 m)
    simpa only [sub_zero, sub_div, sub_sub_cancel] using (weighted_iff.1 w).sub (error_small (primeSum_big p))
  · simpa only [weighted_iff] using isMean g (fun v => Real.log_natCast_nonneg _) one
  · simpa only [logarithmic_iff, mul_div_assoc, ← ofReal_div] using isMean g (fun v => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) one'

end MainClauses.ArithmeticGeometry.Joint

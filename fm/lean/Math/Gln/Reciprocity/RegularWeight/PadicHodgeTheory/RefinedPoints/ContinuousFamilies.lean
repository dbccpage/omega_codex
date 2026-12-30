import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.AdicExponential
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
section

open scoped Matrix
open PadicHodge Filter Topology

namespace PeriodModule
namespace ContinuousFamilyRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem extendScalars_mul₂ {E : PadicCoeffField p} {H : Subgroup (Γ p)} {m : ℕ} {ρ : Γ p → GL (Fin m) (OE E)}
    (hr : Rp H (fun h => (ρ h).val)) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) : toL ρ (a * b) = toL ρ a * toL ρ b := by
  apply Units.ext
  have e := hr.mul a ha b hb
  change (ρ (a * b)).val.map (OE E).val.toRingHom = (ρ a).val.map (OE E).val.toRingHom * (ρ b).val.map (OE E).val.toRingHom
  rw [show (ρ (a * b)).val = (ρ a).val * (ρ b).val from e, Matrix.map_mul]

theorem continuousOn_extendScalars_entry {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {m : ℕ} {ρ : Γ p → GL (Fin m) (OE E)}
    (hr : Rp H (fun h => (ρ h).val)) (a b : Fin m) : ContinuousOn (fun g => (toL ρ g).val a b) H := by
  intro h hh
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (PadicHodge.norm_p_lt (p := p))
  obtain ⟨U, hU, hcU⟩ := hr.cts k
  have ho : IsOpen {x : Γ p | h⁻¹ * x ∈ U} := hU.preimage (continuous_const.mul continuous_id)
  have hmem : {x : Γ p | h⁻¹ * x ∈ U} ∈ 𝓝 h := ho.mem_nhds (by simp [U.one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with x hx hxH
  have hu : h⁻¹ * x ∈ H := H.mul_mem (H.inv_mem hh) hxH
  have e : (ρ x).val = (ρ h).val * (ρ (h⁻¹ * x)).val := by
    have := hr.mul h hh _ hu
    simp only [mul_inv_cancel_left] at this
    exact this
  have hd : (p : OE E) ^ k ∣ (ρ x).val a b - (ρ h).val a b := by
    rw [e, show (ρ h).val * (ρ (h⁻¹ * x)).val = (ρ h).val + (ρ h).val * ((ρ (h⁻¹ * x)).val - 1) by
      rw [mul_sub, mul_one]; abel, Matrix.add_apply, add_sub_cancel_left, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => dvd_mul_of_dvd_right ?_ _
    exact hcU _ hx hu c b
  have hn := (p_pow_dvd_integers_iff_norm_le E k _).1 hd
  show dist (((ρ x).val a b : OE E) : Qp p) (((ρ h).val a b : OE E) : Qp p) < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  simpa using hn

theorem isRep_extendScalars {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {m : ℕ} {ρ : Γ p → GL (Fin m) (OE E)}
    (hr : Rp H (fun h => (ρ h).val)) : IsRepL H (toL ρ) :=
  ⟨hr.op, fun _ ha _ hb => extendScalars_mul₂ hr ha hb,
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => continuousOn_extendScalars_entry hr a b⟩

theorem cnt (m i : ℕ) (hi : i ≤ m) (n : ℤ) : (∑ l : Fin m, if l.val < i then n else 0) = n * i := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < i then n else 0) m, ← Finset.sum_filter,
    show (Finset.range m).filter (· < i) = Finset.range i by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  simp [mul_comm]

theorem partialSum_first_block_shift {m m' : ℕ} (v : Fin (m + m') → ℤ) (u : Fin m → ℤ) (n : ℤ)
    (hv : ∀ l, v (Fin.castAdd m' l) = u l + n) (i : ℕ) (hi : i ≤ m) : partialWeightSum v i = partialWeightSum u i + n * i := by
  unfold partialWeightSum
  rw [Fin.sum_univ_add]
  have h2 : (∑ l : Fin m', if (Fin.natAdd m l : Fin (m + m')).val < i then v (Fin.natAdd m l) else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => if_neg (by simp only [Fin.val_natAdd]; omega)
  rw [h2, add_zero, ← cnt m i hi n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.val_castAdd, hv]
  split_ifs <;> simp

theorem wt_mem {m m' : ℕ} (v : Fin (m + m') → ℤ) (u wt : Fin m → ℤ) (n : ℤ)
    (hv : ∀ l, v (Fin.castAdd m' l) = u l + n)
    (hS : (Finset.univ.val.map fun l => v (Fin.castAdd m' l)) = Finset.univ.val.map fun l => wt l + n) (l : Fin m) :
    ∃ l', wt l = u l' := by
  have hm : wt l + n ∈ Finset.univ.val.map fun l => v (Fin.castAdd m' l) := by
    rw [hS]; exact Multiset.mem_map.2 ⟨l, Finset.mem_univ_val _, rfl⟩
  obtain ⟨l', -, e⟩ := Multiset.mem_map.1 hm
  exact ⟨l', by rw [hv] at e; omega⟩

theorem compatible_restrict_embedding {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') {δ : Γ p}
    {σ : Sg E'} (hc : Cmp δ σ) : Cmp δ (BaseCoefficientField.rs h σ) := fun a => hc (IntermediateField.inclusion h a)

end
end ContinuousFamilyRepresentation
end PeriodModule
end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesCongruence PeriodModule.ExpSeriesSurjective PadicHodge

namespace PeriodModule.PadicExponentialPoints
variable {p : ℕ} [Fact p.Prime]

theorem ptCl_expFamily {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : PointwiseSeriesValue.PtCl (p := p) (exf (p_mem_maximalIdeal₂ A)) := by
  have hc := A.complete
  have hp := p_mem_maximalIdeal₂ A
  rintro E' x a ⟨u, rfl⟩
  refine ⟨fun l => x ((p : A.R) ^ l * eterm hp u l), ?_, fun l => ?_⟩
  · have key : ∀ n, x (exf hp ((p : A.R) ^ 2 * u)) - ∑ l ∈ Finset.range n, x ((p : A.R) ^ l * eterm hp u l) =
        (p : PadicHodge.OE E') ^ n * x (adicSeriesSum (p : A.R) fun m => eterm hp u (n + m)) := fun n => by
      rw [exf_prime_sq_mul_eq_esr hc, auxTermOne, ssum_eq_partialSum_add_tail hc hp _ n, adicPartialSum, map_add, map_sum, map_mul, map_pow, map_natCast]
      ring
    refine squeeze_zero_norm (a := fun n => ‖(p : PadicHodge.Qp p)‖ ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) pnorm_lt)
    rw [key]
    have hy := (x (adicSeriesSum (p : A.R) fun m => eterm hp u (n + m))).2.2
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hy
  · have h : x ((p : A.R) ^ l * eterm hp u l) * (l ! : PadicHodge.OE E') = x ((p : A.R) ^ 2 * u) ^ l := by
      rw [← map_natCast x, ← map_mul, ← map_pow]
      congr 1
      have := primePowDivFactorial_mul_factorial hp l
      rw [eterm, mul_pow, ← pow_mul, show 2 * l = l + l by ring, pow_add, ← this]
      ring
    have h2 := congrArg (fun y : PadicHodge.OE E' => (y : PadicHodge.Qp p)) h
    simpa using h2

section
variable (E : PadicCoeffField p) [fd : FiniteDimensional ℚ_[p] E]

theorem integralExp_zero : PadicLogarithmUnits.integersExp (adic_exponential p) E 0 = 1 := ((adic_exponential p) E (LocalLiftingRing.integersCompleteLocal E fd)).choose_spec.2.1

theorem integralExp_intCast_mul {l : LocalLiftingRing.OE E} (hl : (p : LocalLiftingRing.OE E) ^ 2 ∣ l) (n : ℤ) :
    ((PadicLogarithmUnits.integersExp (adic_exponential p) E ((n : LocalLiftingRing.OE E) * l) : LocalLiftingRing.OE E) : Qp p) =
      ((PadicLogarithmUnits.integersExp (adic_exponential p) E l : LocalLiftingRing.OE E) : Qp p) ^ n := by
  have hadd : ∀ a b : LocalLiftingRing.OE E, (p : LocalLiftingRing.OE E) ^ 2 ∣ a → (p : LocalLiftingRing.OE E) ^ 2 ∣ b →
      PadicLogarithmUnits.integersExp (adic_exponential p) E (a + b) = PadicLogarithmUnits.integersExp (adic_exponential p) E a * PadicLogarithmUnits.integersExp (adic_exponential p) E b :=
    fun a b ha hb => PadicLogarithmUnits.integersExp_add (adic_exponential p) E ha hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have := ExponentialContinuity.ex_nsmul p (PadicLogarithmUnits.integersExp (adic_exponential p) E) hadd (integralExp_zero E) hl m
    push_cast
    rw [this]
    simp
  · have hm : (p : LocalLiftingRing.OE E) ^ 2 ∣ (m : LocalLiftingRing.OE E) * l := dvd_mul_of_dvd_right hl _
    have e1 := hadd _ _ ((dvd_neg).2 hm) hm
    rw [neg_add_cancel, integralExp_zero, ExponentialContinuity.ex_nsmul p (PadicLogarithmUnits.integersExp (adic_exponential p) E) hadd (integralExp_zero E) hl m] at e1
    have e2 := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) e1
    simp only [OneMemClass.coe_one, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at e2
    push_cast
    rw [zpow_neg, zpow_natCast, neg_mul]
    exact eq_inv_of_mul_eq_one_left e2.symm
end

end PeriodModule.PadicExponentialPoints

namespace PeriodModule.PadicExponentialPoints
variable {p : ℕ} [Fact p.Prime]

theorem pt_val {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E')
    (hx : IsIdentityOnIntegers x) {a : ℕ} {σ : A.R} {n : ℤ} (hσ : ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n)
    {θ q : LocalLiftingRing.OE E} (hθ : (p : LocalLiftingRing.OE E) ^ 2 ∣ θ - 1)
    (hq : PadicLogarithmUnits.principalUnitLog (adic_exponential p) E θ = (p : LocalLiftingRing.OE E) ^ (a + 2) * q) :
    ((x (auxTermOne (p_mem_maximalIdeal₂ A) (σ * algebraMap (LocalLiftingRing.OE E) A.R q)) : PadicHodge.OE E') : Qp p) = (θ : Qp p) ^ n := by
  rw [← exf_prime_sq_mul_eq_esr A.complete (p_mem_maximalIdeal₂ A)]
  have ha : (p : A.R) ^ 2 ∣ (p : A.R) ^ 2 * (σ * algebraMap (LocalLiftingRing.OE E) A.R q) := dvd_mul_right _ _
  have hl := PadicLogarithmUnits.p_sq_dvd_principalUnitLog (adic_exponential p) E θ
  have hnl : (p : LocalLiftingRing.OE E) ^ 2 ∣ (n : LocalLiftingRing.OE E) * PadicLogarithmUnits.principalUnitLog (adic_exponential p) E θ := dvd_mul_of_dvd_right hl _
  have key := PointwiseSeriesValue.pt_eq (ptCl_expFamily A) (PadicLogarithmUnits.integersExp_pointwiseSeriesValue (adic_exponential p) E) x (PadicLogarithmUnits.integerRingComparison E) ha hnl (by
    rw [PadicLogarithmUnits.coe_toPH_eq, map_mul, map_mul, map_pow, map_natCast]
    push_cast
    rw [hσ, hx q, hq]
    push_cast
    ring)
  rw [key, PadicLogarithmUnits.coe_toPH_eq, integralExp_intCast_mul E hl n, PadicLogarithmUnits.expO_principalUnitLog (adic_exponential p) E hθ]

end PeriodModule.PadicExponentialPoints
end
section

open IsLocalRing PeriodModule.AdicLimitSeries PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesCongruence PeriodModule.ExpSeriesSurjective PadicHodge

namespace PeriodModule.FamilyUnitPower
variable {p : ℕ} [Fact p.Prime]

section
variable (E : PadicCoeffField p) [fd : FiniteDimensional ℚ_[p] E] (a : ℕ)

noncomputable def scaledPadicLog (θ : LocalLiftingRing.OE E) : LocalLiftingRing.OE E :=
  open Classical in if h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ PadicLogarithmUnits.principalUnitLog (adic_exponential p) E θ then h.choose else 0

omit fd in
theorem p_two {θ : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) : (p : LocalLiftingRing.OE E) ^ 2 ∣ θ - 1 :=
  (pow_dvd_pow _ (by omega)).trans h

theorem log_eq_prime_pow_mul_qlog {θ : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) :
    PadicLogarithmUnits.principalUnitLog (adic_exponential p) E θ = (p : LocalLiftingRing.OE E) ^ (a + 2) * scaledPadicLog E a θ := by
  have h2 := PadicLogarithmUnits.p_pow_dvd_principalUnitLog (adic_exponential p) E (p_two E a h) h
  unfold scaledPadicLog
  rw [dif_pos h2]
  exact h2.choose_spec

omit fd in
theorem pow_ne (n : ℕ) : (p : LocalLiftingRing.OE E) ^ n ≠ 0 := pow_ne_zero _ (fun h0 => (Fact.out : p.Prime).ne_zero (by
  have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) h0
  simpa using this))

omit fd in
theorem dvd_mul' {θ θ' : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) (h' : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ' - 1) :
    (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ * θ' - 1 := by
  have e : θ * θ' - 1 = (θ - 1) * θ' + (θ' - 1) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left h _) h'

theorem qlog_mul_eq_add {θ θ' : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) (h' : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ' - 1) :
    scaledPadicLog E a (θ * θ') = scaledPadicLog E a θ + scaledPadicLog E a θ' := by
  apply mul_left_cancel₀ (pow_ne E (a + 2))
  rw [← log_eq_prime_pow_mul_qlog E a (dvd_mul' E a h h'), mul_add, ← log_eq_prime_pow_mul_qlog E a h, ← log_eq_prime_pow_mul_qlog E a h',
    PadicLogarithmUnits.principalUnitLog_mul₂ (adic_exponential p) E (p_two E a h) (p_two E a h')]

theorem qlog_one_eq_zero : scaledPadicLog E a 1 = 0 := by
  have h1 : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ (1 : LocalLiftingRing.OE E) - 1 := by simp
  have e := qlog_mul_eq_add E a h1 h1
  rw [mul_one] at e
  have : scaledPadicLog E a 1 + 0 = scaledPadicLog E a 1 + scaledPadicLog E a 1 := by rw [add_zero]; exact e
  exact (add_left_cancel this).symm
end

section
variable (E : PadicCoeffField p) [fd : FiniteDimensional ℚ_[p] E] (a : ℕ) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (σ : A.R)

noncomputable def weightPower (θ : LocalLiftingRing.OE E) : A.R := auxTermOne (p_mem_maximalIdeal₂ A) (σ * algebraMap (LocalLiftingRing.OE E) A.R (scaledPadicLog E a θ))

theorem weightPower_mul {θ θ' : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) (h' : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ' - 1) :
    weightPower E a A σ (θ * θ') = weightPower E a A σ θ * weightPower E a A σ θ' := by
  unfold weightPower
  rw [qlog_mul_eq_add E a h h', map_add, mul_add, esr_add_eq_mul A.complete (p_mem_maximalIdeal₂ A)]

theorem wpow_one_eq_one : weightPower E a A σ 1 = 1 := by
  unfold weightPower
  rw [qlog_one_eq_zero, map_zero, mul_zero, esr_zero_eq_one A.complete (p_mem_maximalIdeal₂ A)]

theorem prime_sq_mul_dvd_wpow_sub_one (θ : LocalLiftingRing.OE E) : (p : A.R) ^ 2 * σ ∣ weightPower E a A σ θ - 1 := by
  have hc := A.complete
  have hp := p_mem_maximalIdeal₂ A
  unfold weightPower
  set u := σ * algebraMap (LocalLiftingRing.OE E) A.R (scaledPadicLog E a θ) with hu
  have hS : adicSeriesSum (p : A.R) (fun m => eterm hp u (2 + m)) =
      u * adicSeriesSum (p : A.R) (fun m => wc hp (2 + m) * u ^ (1 + m)) := by
    rw [← ssum_const_mul hc hp]
    congr 1
    funext m
    simp only [eterm]
    ring
  rw [expSeries_eq_one_add_sq_mul hc hp u, hS, hu]
  exact ⟨algebraMap (LocalLiftingRing.OE E) A.R (scaledPadicLog E a θ) *
    (1 + adicSeriesSum (p : A.R) (fun m => wc hp (2 + m) * (σ * algebraMap (LocalLiftingRing.OE E) A.R (scaledPadicLog E a θ)) ^ (1 + m))), by ring⟩

theorem wpow_sub_one_mem_maximalIdeal_pow (K : ℕ) {θ : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) (hK : (p : LocalLiftingRing.OE E) ^ (K + a) ∣ θ - 1) :
    weightPower E a A σ θ - 1 ∈ maximalIdeal A.R ^ K := by
  refine esr_sub_one_mem_maximalIdeal_pow A.complete (p_mem_maximalIdeal₂ A) _ K ?_
  obtain ⟨r, hr⟩ := PadicLogarithmUnits.p_pow_dvd_principalUnitLog (adic_exponential p) E (p_two E a h) hK
  rw [log_eq_prime_pow_mul_qlog E a h] at hr
  have hr2 : (p : LocalLiftingRing.OE E) ^ 2 * scaledPadicLog E a θ = (p : LocalLiftingRing.OE E) ^ K * r := by
    apply mul_left_cancel₀ (pow_ne E a)
    rw [← mul_assoc, ← pow_add, show a + 2 = a + 2 from rfl, hr, ← mul_assoc, ← pow_add, add_comm a K]
  have hm := congrArg (algebraMap (LocalLiftingRing.OE E) A.R) hr2
  simp only [map_mul, map_pow, map_natCast] at hm
  have e : (p : A.R) ^ 2 * (σ * algebraMap (LocalLiftingRing.OE E) A.R (scaledPadicLog E a θ)) =
      (p : A.R) ^ K * (σ * algebraMap (LocalLiftingRing.OE E) A.R r) := by linear_combination σ * hm
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (p_mem_maximalIdeal₂ A) K)

theorem apply_wpow_eq_zpow {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E') (hx : IsIdentityOnIntegers x) {n : ℤ}
    (hσ : ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n) {θ : LocalLiftingRing.OE E} (h : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ θ - 1) :
    ((x (weightPower E a A σ θ) : PadicHodge.OE E') : Qp p) = (θ : Qp p) ^ n :=
  PadicExponentialPoints.pt_val A x hx hσ (p_two E a h) (log_eq_prime_pow_mul_qlog E a h)
end

end PeriodModule.FamilyUnitPower
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule.InterpolatedCharacter
variable {p : ℕ} [Fact p.Prime]

noncomputable def resPreimage (j : Qb →+* Qp p) (g : G) : Γ p :=
  open Classical in if h : ∃ γ, res j γ = g then h.choose else 1

theorem res_resPreimage (j : Qb →+* Qp p) {g : G} (h : ∃ γ, res j γ = g) : res j (resPreimage j g) = g := by
  unfold resPreimage
  rw [dif_pos h]
  exact h.choose_spec

theorem exists_pre {j : Qb →+* Qp p} {P : Ideal Zb} (hI : PadicHodge.Ind j P) {k : Fld} {g : G} (hg : g ∈ loc k P) :
    ∃ γ, res j γ = g := by
  have h1 : g ∈ (res j).range := by
    rw [(PadicHodge.trans p).range P j hI]
    exact (Subgroup.mem_inf.1 hg).1
  exact h1

theorem resPreimage_mem {j : Qb →+* Qp p} {P : Ideal Zb} (hI : PadicHodge.Ind j P) {k : Fld} {g : G} (hg : g ∈ loc k P) :
    resPreimage j g ∈ localGaloisComap j k P := by
  show res j (resPreimage j g) ∈ loc k P
  rw [res_resPreimage j (exists_pre hI hg)]
  exact hg

theorem resPreimage_res (j : Qb →+* Qp p) (γ : Γ p) : resPreimage j (res j γ) = γ :=
  ((PadicHodge.trans p).inj j).1 (res_resPreimage j ⟨γ, rfl⟩)

theorem resPreimage_mul {j : Qb →+* Qp p} {P : Ideal Zb} (hI : PadicHodge.Ind j P) {k : Fld} {g g' : G} (hg : g ∈ loc k P)
    (hg' : g' ∈ loc k P) : resPreimage j (g * g') = resPreimage j g * resPreimage j g' := by
  apply ((PadicHodge.trans p).inj j).1
  rw [map_mul, res_resPreimage j (exists_pre hI hg), res_resPreimage j (exists_pre hI hg'),
    res_resPreimage j (exists_pre hI (mul_mem hg hg'))]

theorem resPreimage_one (j : Qb →+* Qp p) : resPreimage j 1 = 1 := by
  have := resPreimage_res j 1
  rwa [map_one] at this

section
variable {R : Type} [CommRing R] {m : ℕ}

theorem diag_comm {n₀ : ℕ} (blk : Fin m → Fin n₀) (d : Fin n₀ → R) (N : Matrix (Fin m) (Fin m) R)
    (h : ∀ s t, N s t ≠ 0 → blk s = blk t) :
    Matrix.diagonal (fun s => d (blk s)) * N = N * Matrix.diagonal (fun s => d (blk s)) := by
  ext s t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : N s t = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [h s t h0, mul_comm]

theorem diag_sub_one (d : Fin m → R) (N : Matrix (Fin m) (Fin m) R) (s t : Fin m) :
    (Matrix.diagonal d * N - 1) s t = (d s - 1) * N s t + (N - 1) s t := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_mul]
  ring

theorem diag_mem (I : Ideal R) (d : Fin m → R) (N : Matrix (Fin m) (Fin m) R) (s t : Fin m)
    (h1 : d s - 1 ∈ I) (h2 : (N - 1) s t ∈ I) : (Matrix.diagonal d * N - 1) s t ∈ I := by
  rw [diag_sub_one]
  exact I.add_mem (I.mul_mem_right _ h1) h2

theorem map_sub_one {S : Type} [CommRing S] (f : S →+* R) (N : Matrix (Fin m) (Fin m) S) (s t : Fin m) :
    (N.map f - 1) s t = f ((N - 1) s t) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [Matrix.one_apply_ne hst]
end

section
variable {E : PadicCoeffField p} {H : Subgroup (Γ p)} {η : Γ p → (PadicHodge.OE E)ˣ}

theorem chr_mul (h : ChR H η) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    ((η (a * b) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) = (η a : PadicHodge.OE E) * (η b : PadicHodge.OE E) := by
  have e := congrFun (congrFun (h.mul a ha b hb) 0) 0
  simpa [Matrix.diagonal_mul_diagonal] using e

theorem chr_one (h : ChR H η) : ((η 1 : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) = 1 := by
  have e := congrFun (congrFun h.one 0) 0
  simpa using e

theorem exists_open_pow_dvd_char_sub_one_of_chR (h : ChR H η) (K : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, g ∈ H → (p : PadicHodge.OE E) ^ K ∣ ((η g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1 := by
  obtain ⟨U, hU, hc⟩ := h.cts K
  refine ⟨U, hU, fun g hg hgH => ?_⟩
  have e := hc g hg hgH 0 0
  simpa using e
end

end PeriodModule.InterpolatedCharacter
end
section

open scoped Matrix
open IsLocalRing PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement PeriodModule.InterpolatedCharacter

namespace PeriodModule
namespace IntegralValuedCharacter
variable {p : ℕ} [Fact p.Prime]

noncomputable def thetaO (E : PadicCoeffField p) (Θ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) : LocalLiftingRing.OE E :=
  (TorsionFreeQuotientRing.eqv E).symm ((Θ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)

noncomputable def iota (E : PadicCoeffField p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : PadicHodge.OE E →+* A.R :=
  (algebraMap (LocalLiftingRing.OE E) A.R).comp (TorsionFreeQuotientRing.eqv E).symm.toRingHom

noncomputable def familyRepresentation (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (j : Qb →+* Qp p) {m n₀ : ℕ} (a : ℕ)
    (σ : A.R) (ρ₀ : Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E)) (blk : Fin m → Fin n₀) (Θ : Fin n₀ → Γ p → (PadicHodge.OE E)ˣ)
    (g : G) : Matrix (Fin m) (Fin m) A.R :=
  Matrix.diagonal (fun s => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ (blk s)) (resPreimage j g))) * (ρ₀ (resPreimage j g)).map (iota E A)

section
variable {E : PadicCoeffField p} {Θ : Γ p → (PadicHodge.OE E)ˣ}

theorem th_dvd {n : ℕ} {γ : Γ p} (h : (p : PadicHodge.OE E) ^ n ∣ ((Θ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) :
    (p : LocalLiftingRing.OE E) ^ n ∣ thetaO E Θ γ - 1 := by
  have := map_dvd ((TorsionFreeQuotientRing.eqv E).symm : PadicHodge.OE E →+* LocalLiftingRing.OE E) h
  simpa [thetaO] using this

theorem th_mul {H : Subgroup (Γ p)} (hΘ : ChR H Θ) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    thetaO E Θ (a * b) = thetaO E Θ a * thetaO E Θ b := by
  unfold thetaO
  rw [chr_mul hΘ ha hb, map_mul]

theorem th_one {H : Subgroup (Γ p)} (hΘ : ChR H Θ) : thetaO E Θ 1 = 1 := by
  unfold thetaO
  rw [chr_one hΘ, map_one]
end

end IntegralValuedCharacter
end PeriodModule
end
section

open scoped Matrix
open IsLocalRing PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement PeriodModule.InterpolatedCharacter PeriodModule.IntegralValuedCharacter

namespace PeriodModule

theorem curveFam (p : ℕ) [Fact p.Prime] : CurveFam p := by
  intro E fd A k P j m n₀ a c ϖ ρ₀ blk Θ σ hI hk hϖ hρ₀ hΘ hblk hρv hΘp hσ
  have hθ : ∀ b, ∀ γ ∈ localGaloisComap j k P, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ thetaO E (Θ b) γ - 1 :=
    fun b γ hγ => th_dvd (hΘp b γ hγ)
  refine ⟨familyRepresentation E A j a σ ρ₀ blk Θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg g' hg'
    have hγ := resPreimage_mem hI hg
    have hγ' := resPreimage_mem hI hg'
    simp only [familyRepresentation]
    rw [resPreimage_mul hI hg hg', hρ₀.mul _ hγ _ hγ', Matrix.map_mul]
    have hdiag : Matrix.diagonal (fun s => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ (blk s)) (resPreimage j g * resPreimage j g'))) =
        Matrix.diagonal (fun s => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ (blk s)) (resPreimage j g))) *
          Matrix.diagonal (fun s => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ (blk s)) (resPreimage j g'))) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      rw [th_mul (hΘ _) hγ hγ', FamilyUnitPower.weightPower_mul E a A σ (hθ _ _ hγ) (hθ _ _ hγ')]
    have hc := diag_comm blk (fun b => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ b) (resPreimage j g'))) ((ρ₀ (resPreimage j g)).map (iota E A))
      (fun s t h => hblk _ hγ s t (fun h0 => h (by simp [h0])))
    rw [hdiag]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ ((ρ₀ (resPreimage j g)).map (iota E A)), hc, Matrix.mul_assoc]
  · simp only [familyRepresentation]
    have e : (fun s => FamilyUnitPower.weightPower E a A σ (thetaO E (Θ (blk s)) (resPreimage j 1))) = fun _ => 1 := funext fun s => by
      rw [resPreimage_one, th_one (hΘ _), FamilyUnitPower.wpow_one_eq_one]
    rw [e, resPreimage_one, hρ₀.one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.diagonal_one, one_mul]
  · intro K
    obtain ⟨U₀, hU₀, hc₀⟩ := hρ₀.cts K
    choose Ub hUb hcb using fun b => exists_open_pow_dvd_char_sub_one_of_chR (hΘ b) (K + a)
    have hU : IsOpen ((U₀ ⊓ ⨅ b, Ub b : Subgroup (Γ p)) : Set (Γ p)) := by
      rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact hU₀.inter (isOpen_iInter_of_finite hUb)
    obtain ⟨k', -, hk', hle⟩ := ((PadicHodge.trans p).op P j k hI hk).2.2 _ hU
    refine ⟨k', hk', fun h hh hN s t => ?_⟩
    have hγ := resPreimage_mem hI hh
    have hγ' : resPreimage j h ∈ localGaloisComap j k' P := by
      rw [((PadicHodge.trans p).op P j k' hI hk').2.1]
      show res j (resPreimage j h) ∈ Gal k'
      rw [res_resPreimage j (exists_pre hI hh)]
      exact hN
    have hU' := Subgroup.mem_inf.1 (hle hγ')
    have h1 := Subgroup.mem_iInf.1 hU'.2
    apply diag_mem
    · exact FamilyUnitPower.wpow_sub_one_mem_maximalIdeal_pow E a A σ K (hθ _ _ hγ) (th_dvd (hcb _ _ (h1 _) hγ))
    · rw [map_sub_one]
      obtain ⟨r, hr⟩ := hc₀ _ hU'.1 hγ s t
      rw [hr, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ExpSeriesCongruence.p_mem_maximalIdeal₂ A) K)
  · have hϖp : ϖ ∣ (p : LocalLiftingRing.OE E) := hϖ.2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    have hϖ0 : (ϖ : Qp p) ≠ 0 := by
      intro h0
      have h1 := LocalLiftingRing.norm_of_dvd hϖp
      rw [h0, norm_zero] at h1
      have h2 : ((p : LocalLiftingRing.OE E) : Qp p) = 0 := norm_le_zero_iff.1 h1
      exact LocalLiftingRing.l_ne (by simpa using h2)
    intro h hh s t
    have hγ := resPreimage_mem hI hh
    apply diag_mem
    · refine Ideal.mem_span_singleton.2 ((?_ : _ ∣ (p : A.R) ^ 2 * σ).trans (FamilyUnitPower.prime_sq_mul_dvd_wpow_sub_one E a A σ _))
      have hs := Ideal.mem_span_singleton.1 hσ
      have hp : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ (p : A.R) := by
        have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) hϖp
        rwa [map_natCast] at this
      rw [pow_succ]
      exact (mul_dvd_mul hs hp).trans ⟨p, by ring⟩
    · rw [map_sub_one]
      have hd : ϖ ^ (c + 1) ∣ (TorsionFreeQuotientRing.eqv E).symm ((ρ₀ (resPreimage j h) - 1) s t) := by
        refine LocalLiftingRing.dvd_of_norm (by push_cast; exact pow_ne_zero _ hϖ0) ?_
        rw [TorsionFreeQuotientRing.eqv_symm_val]
        push_cast
        rw [norm_pow]
        exact hρv _ hγ s t
      refine Ideal.mem_span_singleton.2 ?_
      have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) hd
      rwa [map_pow] at this
  · intro E' x n hE hE' hx hxσ γ hγ s t
    simp only [familyRepresentation]
    rw [resPreimage_res, Matrix.diagonal_mul, map_mul]
    push_cast
    rw [FamilyUnitPower.apply_wpow_eq_zpow E a A σ x hx hxσ (hθ _ _ hγ)]
    have e : x (Matrix.map (ρ₀ γ) (iota E A) s t) =
        x (algebraMap (LocalLiftingRing.OE E) A.R ((TorsionFreeQuotientRing.eqv E).symm (ρ₀ γ s t))) := rfl
    rw [e, hx]
    rfl

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace WeightMultisetLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem multiset_eq_of_add_const {m : ℕ} (u v : Fin m → ℤ) (n : ℤ)
    (h : (Finset.univ.val.map fun l => u l + n) = Finset.univ.val.map fun l => v l + n) :
    Finset.univ.val.map u = Finset.univ.val.map v := by
  have := congrArg (Multiset.map (fun z => z - n)) h
  simpa only [Multiset.map_map, Function.comp_def, add_sub_cancel_right] using this

theorem limit_weights_multiset_eq (h2 : SenLim p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m M : ℕ)
    (T : Finset (Γ p)) (π : Γ p → Qp p) (ρ ρ' : Γ p → GL (Fin m) (OE E)) (n j : ℤ)
    (w s : Γ p → Fin (m + m) → ℤ) (A : ℕ → Qp p) (δ : Γ p) (w₁ wt W wt' : Fin m → ℤ)
    (hR : Rp H (fun h => (ρ h).val)) (hR' : Rp H (fun h => (ρ' h).val))
    (hD : PhiModuleTheory.T.DBs (toL ρ) δ wt) (hD' : PhiModuleTheory.T.DBs (toL ρ') δ wt') (hW : PhiModuleTheory.T.DBs (toL ρ) δ W)
    (hw : ∀ l, w δ (Fin.castAdd m l) = w₁ l + n)
    (hgap : ∀ l l', w δ (Fin.castAdd m l) < w δ (Fin.natAdd m l') ∧ wt l < wt' l' - j)
    (hL : Classicality.LimPts H f T π m M (twistedBlockSum n j (fun h => (ρ h).val) fun h => (ρ' h).val) w s A) :
    Finset.univ.val.map w₁ = Finset.univ.val.map W := by
  obtain ⟨e1, g1⟩ := h2 E H f m m m M T π ρ ρ' n j w s A δ wt wt' hR hR' hD hD' hL
  obtain ⟨e2, -⟩ := h2 E H f m m m M T π ρ ρ' n j w s A δ W wt' hR hR' hW hD' hL
  have e3 := add_right_cancel (e1.symm.trans e2)
  have e4 := g1 hgap
  simp only [hw] at e4
  exact multiset_eq_of_add_const _ _ n (e4.trans e3)

theorem eq_of_strictMono_of_multiset_eq {m : ℕ} {u v : Fin m → ℤ} (hu : StrictMono u) (hv : StrictMono v)
    (h : Finset.univ.val.map u = Finset.univ.val.map v) : u = v :=
  WeightPartialSums.eq_of_partialSum_le hv h fun i _ _ => WeightPartialSums.partialSum_le_of_strictMono hu h.symm i

theorem mul_le_partialSum {m : ℕ} (v : Fin m → ℤ) (c : ℤ) (hv : ∀ l, c ≤ v l) (i : ℕ) (hi : i ≤ m) :
    (i : ℤ) * c ≤ partialWeightSum v i := by
  have e := ContinuousFamilyRepresentation.cnt m i hi c
  unfold partialWeightSum
  rw [mul_comm, ← e]
  exact Finset.sum_le_sum fun l _ => by split_ifs <;> simp [hv l]

theorem mem_Icc_of_multiset_eq {m : ℕ} {u W : Fin m → ℤ} {lo hi : ℤ}
    (h : Finset.univ.val.map u = Finset.univ.val.map W) (hW : ∀ l, lo ≤ W l ∧ W l ≤ hi) (l : Fin m) :
    lo ≤ u l ∧ u l ≤ hi := by
  have hm : u l ∈ Finset.univ.val.map W := by
    rw [← h]; exact Multiset.mem_map.2 ⟨l, Finset.mem_univ_val _, rfl⟩
  obtain ⟨l', -, e⟩ := Multiset.mem_map.1 hm
  rw [← e]; exact hW l'

theorem eq_conj_of_intertwiners {m : ℕ} (β β₁ : GL (Fin m) (Qp p)) (R A B : Matrix (Fin m) (Fin m) (Qp p))
    (h0 : R * β.val = β.val * A) (h1 : R * β₁.val = β₁.val * B) :
    A = (β⁻¹ * β₁).val * B * ((β⁻¹ * β₁)⁻¹).val := by
  have hA : A = (β⁻¹).val * R * β.val := by
    rw [Matrix.mul_assoc, h0, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hB : B = (β₁⁻¹).val * R * β₁.val := by
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [hA, hB]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]

end
end WeightMultisetLimit
end PeriodModule
end
section

open PadicHodge BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodCoefficientEquality
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem mul_eq_p_pow_of_inverse {H : Subgroup (Γ p)} {ψ : Γ p → (OE E)ˣ} {f : ℕ} {β : Qp p} (S : RankOnePeriodData.Setup H ψ f β) (c : OE E)
    (hc : β * ((c : OE E) : Qp p) = 1) : c * S.e = (p : OE E) ^ (S.k + f * S.d) := by
  apply Subtype.ext
  have h1 : ((c * S.e : OE E) : Qp p) = (c : Qp p) * (S.e : Qp p) := rfl
  rw [h1, S.he]
  push_cast
  linear_combination ((p : Qp p) ^ (S.k + f * S.d)) * hc

end
end PeriodCoefficientEquality

theorem perChrF (p : ℕ) [Fact p.Prime] : PerChrF p := by
  intro E _ H f g c ψ β w hB hH hRx hc hFm hw hβc z hz
  obtain ⟨S⟩ := RankOnePeriodData.setup (EichlerShimuraIwahori.fixPhi p) (PhiModuleTheory.T.deRhamBasis_laws p) hH hRx.1 hB hc hFm hw
  have e := RankOnePeriodData.phi_f (EichlerShimuraIwahori.fixPhi p) S hH hRx.1 g z hz
  have e2 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * (aB (p := p) (OE E) c * (fB (p := p) (OE E))^[f] z)
      = (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * z) := by
    have h3 : aB (p := p) (OE E) c * aB (p := p) (OE E) S.e = (p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) := by
      rw [← map_mul, PeriodCoefficientEquality.mul_eq_p_pow_of_inverse S c hβc, RankOnePeriodData.aB_p]
    calc _ = aB (p := p) (OE E) c * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (S.k + f * S.d) * (fB _)^[f] z) := by ring
      _ = aB (p := p) (OE E) c * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * aB _ S.e * z) := by rw [e]
      _ = (aB (p := p) (OE E) c * aB (p := p) (OE E) S.e) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * z) := by ring
      _ = _ := by rw [h3]
  exact (isUnit_p_bmaxPlusWithCoefficients.pow _).mul_right_injective e2

end PeriodModule
end

import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.Families.WeightChange.PowerSeriesZeros
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.AdicExponential
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Derivations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DegreeCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.PeriodLimit
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.ContinuousFamilies
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LocalLimitInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.FirstOrderDeformations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.IntegralPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.SenPolynomialLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Conjugation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.CoefficientExtension
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace PeriodModule
namespace FormalDiscDensity
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem disc_ex (fd : FiniteDimensional ℚ_[p] E) : ∃ (B : CompleteNoetherianLocalAlgebra E) (u : B.R), FramedDeformation.IsDisc B u := by
  obtain ⟨⟨A, f, u, hA⟩, -⟩ := PolarisedDeformation.C.cop p E Empty (fun v => v.elim) 1 fd
  refine ⟨A, u 0, ?_⟩
  unfold FramedDeformation.IsDisc
  convert hA using 1
  funext i
  rw [Subsingleton.elim i 0]

theorem dens (fd : FiniteDimensional ℚ_[p] E) (B : CompleteNoetherianLocalAlgebra E) (u : B.R) (h : FramedDeformation.IsDisc B u)
    (b : ℕ → FramedDeformation.OPt B) (hb : Function.Injective fun n => b n u) (x : B.R) (hx : x ≠ 0) :
    ∃ n, b n x ≠ 0 := by
  obtain ⟨s, ⟨-, hs⟩, -⟩ := h.up (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd Unit) (fun v => v.elim) (fun _ => MvPowerSeries.X ())
    fun _ => PolarisedDeformation.ca2.X_mem fd ()
  obtain ⟨t, ht⟩ := PolarisedDeformation.ca2.ps_ex (σ := Unit) B (fun _ => u) fun _ => h.mem 0
  have e : AlgHom.comp t s = AlgHom.id _ _ := (h.up B (fun v => v.elim) (fun _ => u) h.mem).unique
    ⟨fun v => v.elim, fun i => (congrArg t (hs i)).trans (ht ())⟩ ⟨fun v => v.elim, fun _ => rfl⟩
  have hts : ∀ z, t (s z) = z := fun z => AlgHom.congr_fun e z
  have hsx : (s x : PowerSeries (OE E)) ≠ 0 := fun h0 => hx (by rw [← hts x, h0]; exact map_zero t)
  have hfin := PowerSeriesFiniteZeros.zeros_fin fd hsx
  by_contra hc
  simp only [not_exists, not_not] at hc
  apply Set.infinite_range_of_injective hb
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨((b n).comp t : PowerSeries (OE E) →ₐ[OE E] OE E), ?_, ?_⟩
  · change b n (t (MvPowerSeries.X ())) = b n u
    rw [ht ()]
  · change b n (t (s x)) = 0
    rw [hts x]
    exact hc n

end FormalDiscDensity

theorem discDens (p : ℕ) [Fact p.Prime] : DiscDens p := by
  intro E fd
  refine ⟨FormalDiscDensity.disc_ex fd, fun B u h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := FramedDeformation.UltralimitQuotients.disc_holds p E B u fd h
  exact ⟨h1, h2, h.mem 0, h3, fun b hb x hx => FormalDiscDensity.dens fd B u h b hb x hx⟩

end PeriodModule
end
end
section

open IsLocalRing PeriodModule.AdicLimitSeries
open PadicHodge

namespace PeriodModule
namespace PrincipalUnitPadicPower
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem pi_step {R : Type} [CommRing R] {π z : R} (hπ : π ∣ (p : R)) {m : ℕ} (hm : 1 ≤ m) (hz : π ^ m ∣ z - 1) :
    π ^ (m + 1) ∣ z ^ p - 1 := by
  have h1 : π ∣ z - 1 := (dvd_pow_self π (by omega)).trans hz
  have hg : π ∣ ∑ i ∈ Finset.range p, z ^ i := by
    have e : ∑ i ∈ Finset.range p, z ^ i = ∑ i ∈ Finset.range p, (z ^ i - 1) + p := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine dvd_add (Finset.dvd_sum fun i _ => h1.trans ?_) hπ
    simpa using sub_dvd_pow_sub_pow z 1 i
  rw [← geom_sum_mul, pow_succ, mul_comm (π ^ m)]
  exact mul_dvd_mul hg hz

omit [Fact p.Prime] in
theorem pi_pow {R : Type} [CommRing R] {π z : R} (hπ : π ∣ (p : R)) (hz : π ∣ z - 1) (k : ℕ) :
    π ^ (k + 1) ∣ z ^ p ^ k - 1 := by
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [show p ^ (k + 1) = p ^ k * p from pow_succ p k, pow_mul]; exact pi_step hπ (by omega) ih

omit [Fact p.Prime] in
theorem pi_cong {R : Type} [CommRing R] {π z : R} (hπ : π ∣ (p : R)) (hz : π ∣ z - 1) {k a b : ℕ}
    (h : a ≡ b [MOD p ^ k]) : π ^ (k + 1) ∣ z ^ a - z ^ b := by
  wlog hab : b ≤ a generalizing a b
  · have := this h.symm (by omega)
    rw [← dvd_neg, neg_sub]; exact this
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hab).1 h.symm
  have e : a = b + p ^ k * q := by omega
  have e2 : z ^ (b + p ^ k * q) - z ^ b = z ^ b * ((z ^ p ^ k) ^ q - 1) := by rw [pow_add, pow_mul]; ring
  rw [e, e2]
  refine dvd_mul_of_dvd_right ((pi_pow hπ hz k).trans ?_) _
  simpa using sub_dvd_pow_sub_pow (z ^ p ^ k) 1 q

theorem appr_cong (t : ℤ_[p]) {k a : ℕ} (ha : PadicInt.toZModPow k (a : ℤ_[p]) = PadicInt.toZModPow k t)
    {n : ℕ} (hn : k ≤ n) : t.appr n ≡ a [MOD p ^ k] :=
  PadicExponentPower.zmod_cong (by rw [PadicExponentPower.appr_zmod t hn, ha])

variable {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

theorem dvd_mem {π y : A.R} (hπm : π ∈ maximalIdeal A.R) {n : ℕ} (h : π ^ n ∣ y) : y ∈ maximalIdeal A.R ^ n := by
  obtain ⟨c, rfl⟩ := h
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπm n)

theorem eq_of_dvd {π : A.R} (hπm : π ∈ maximalIdeal A.R) {y y' : A.R} (h : ∀ k, π ^ k ∣ y - y') : y = y' :=
  sub_eq_zero.1 (ExpSeriesSurjective.haus_zero A.complete _ fun k => dvd_mem A hπm (h k))

variable {A}

theorem lim_ex {π z : A.R} (hπ : π ∣ (p : A.R)) (hπm : π ∈ maximalIdeal A.R) (hz : π ∣ z - 1) (t : ℤ_[p]) :
    ∃ L, IsLimM (fun n => z ^ t.appr n) L :=
  lim_exists A.complete fun n => by
    refine Ideal.pow_le_pow_right (Nat.le_succ n) (dvd_mem A hπm (pi_cong hπ hz ?_))
    exact appr_cong t (PadicExponentPower.appr_zmod t le_rfl) (Nat.le_succ n)

def zp (z : A.R) (t : ℤ_[p]) : A.R := Classical.epsilon (IsLimM fun n => z ^ t.appr n)

theorem pow_succ_dvd_zp_sub_pow {π z : A.R} (hπ : π ∣ (p : A.R)) (hπm : π ∈ maximalIdeal A.R) (hz : π ∣ z - 1) (t : ℤ_[p])
    {k a : ℕ} (ha : PadicInt.toZModPow k (a : ℤ_[p]) = PadicInt.toZModPow k t) :
    π ^ (k + 1) ∣ zp z t - z ^ a := by
  have hL : IsLimM (fun n => z ^ t.appr n) (zp z t) := Classical.epsilon_spec (lim_ex hπ hπm hz t)
  rw [← Ideal.mem_span_singleton]
  refine TorsionFreeQuotientComplete.krull A _ _ fun K => ?_
  obtain ⟨M, hM⟩ := hL K
  have e : zp z t - z ^ a = (z ^ t.appr (max M k) - z ^ a) + (zp z t - z ^ t.appr (max M k)) := by ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (hM _ (le_max_left _ _)))
  rw [Ideal.mem_span_singleton]
  exact pi_cong hπ hz (appr_cong t ha (le_max_right _ _))

section
variable {π z : A.R} (hπ : π ∣ (p : A.R)) (hπm : π ∈ maximalIdeal A.R) (hz : π ∣ z - 1)
include hπ hπm hz

theorem padicPow_natCast₄ (n : ℕ) : zp z (n : ℤ_[p]) = z ^ n :=
  eq_of_dvd A hπm fun k => (pow_dvd_pow π (Nat.le_succ k)).trans (pow_succ_dvd_zp_sub_pow hπ hπm hz _ rfl)

theorem padicPow_zero₂ : zp z 0 = 1 := by
  have := padicPow_natCast₄ hπ hπm hz 0
  simpa using this

theorem padicPow_one₃ : zp z 1 = z := by
  have := padicPow_natCast₄ hπ hπm hz 1
  simpa using this

theorem padicPow_add₃ (t t' : ℤ_[p]) : zp z (t + t') = zp z t * zp z t' := by
  refine eq_of_dvd A hπm fun k => (pow_dvd_pow π (Nat.le_succ k)).trans ?_
  have h1 := pow_succ_dvd_zp_sub_pow hπ hπm hz t (PadicExponentPower.appr_zmod t (le_refl k))
  have h2 := pow_succ_dvd_zp_sub_pow hπ hπm hz t' (PadicExponentPower.appr_zmod t' (le_refl k))
  have h3 := pow_succ_dvd_zp_sub_pow hπ hπm hz (t + t') (a := t.appr k + t'.appr k) (by
    rw [Nat.cast_add, map_add, map_add, PadicExponentPower.appr_zmod t (le_refl k), PadicExponentPower.appr_zmod t' (le_refl k)])
  have e : zp z (t + t') - zp z t * zp z t' = (zp z (t + t') - z ^ (t.appr k + t'.appr k)) -
      (zp z t - z ^ t.appr k) * zp z t' - z ^ t.appr k * (zp z t' - z ^ t'.appr k) := by ring
  rw [e]
  exact dvd_sub (dvd_sub h3 (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_right h2 _)

theorem pow_succ_dvd_padicPow_sub_one (t : ℤ_[p]) {k : ℕ} (ht : (p : ℤ_[p]) ^ k ∣ t) : π ^ (k + 1) ∣ zp z t - 1 := by
  have := pow_succ_dvd_zp_sub_pow hπ hπm hz t (k := k) (a := 0) (by
    rw [Nat.cast_zero, map_zero, eq_comm, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ht)
  simpa using this

theorem dvd_zp_sub_one (t : ℤ_[p]) : π ∣ zp z t - 1 := by
  have := pow_succ_dvd_padicPow_sub_one hπ hπm hz t (k := 0) (by simp)
  simpa using this

def padicPowUnit (t : ℤ_[p]) : A.Rˣ where
  val := zp z t
  inv := zp z (-t)
  val_inv := by rw [← padicPow_add₃ hπ hπm hz, add_neg_cancel, padicPow_zero₂ hπ hπm hz]
  inv_val := by rw [← padicPow_add₃ hπ hπm hz, neg_add_cancel, padicPow_zero₂ hπ hπm hz]

theorem coe_padicPowUnit (t : ℤ_[p]) : ((padicPowUnit hπ hπm hz t : A.Rˣ) : A.R) = zp z t := rfl

end
end
end PrincipalUnitPadicPower
end PeriodModule
end
section

open IsLocalRing Nat PeriodModule.AdicLimitSeries PeriodModule.IntLocalizedAtPrime PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesDerivation PeriodModule.ExpSeriesCongruence PeriodModule.ExpSeriesSurjective
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace ExponentialUnitDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem der_one {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : DerAt d D) :
    D 1 = 0 := by
  have h11 := hD 1 1
  simp only [mul_one, _root_.map_one, OneMemClass.coe_one, one_mul] at h11
  linear_combination -h11

theorem der_alg {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : DerAt d D)
    (o : LocalLiftingRing.OE E) : D (algebraMap (LocalLiftingRing.OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, D.map_smul, der_one hD, smul_zero]

theorem der_bd {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (hD : DerAt d D) :
    ∃ C : ℝ, ∀ a, ‖((d a : LocalLiftingRing.OE E) : Qp p)‖ ≤ C ∧ ‖D a‖ ≤ C := by
  obtain ⟨r, v, hv, hc⟩ := DerivationFiniteGenerators.gens A d
  have hs : 0 ≤ ∑ t, ‖D (v t)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ t, ‖D (v t)‖, fun a => ⟨?_, ?_⟩⟩
  · have := LocalLiftingRing.nle (d a); linarith
  · obtain ⟨c, hca⟩ := hc a
    have e : D a = ∑ t, ((d (c t) : LocalLiftingRing.OE E) : Qp p) * D (v t) := by
      conv_lhs => rw [hca]
      rw [map_add, map_sum, der_alg hD, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hD, hv t]
      simp
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∑ t, ‖((d (c t) : LocalLiftingRing.OE E) : Qp p) * D (v t)‖ ≤ ∑ t, ‖D (v t)‖ :=
      Finset.sum_le_sum fun t _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.nle _)
    linarith

variable (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

theorem expFamily_value_at_point : PointwiseSeriesValue.PtCl (p := p) (exf (p_mem_maximalIdeal₂ A)) := by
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

theorem p_sq_mul_dvd_expSeries_sub_one (u : A.R) : (p : A.R) ^ 2 * u ∣ auxTermOne (p_mem_maximalIdeal₂ A) u - 1 := by
  have hc := A.complete
  have hp := p_mem_maximalIdeal₂ A
  rw [expSeries_eq_one_add_sq_mul hc hp]
  have e : (fun m => eterm hp u (2 + m)) = fun m => u * (wc hp (2 + m) * u ^ (1 + m)) :=
    funext fun m => by simp only [eterm]; ring
  rw [e, ExpSeriesSurjective.ssum_const_mul hc hp]
  exact ⟨1 + adicSeriesSum (p : A.R) fun m => wc hp (2 + m) * u ^ (1 + m), by ring⟩

def eU (u : A.R) : A.Rˣ where
  val := auxTermOne (p_mem_maximalIdeal₂ A) u
  inv := auxTermOne (p_mem_maximalIdeal₂ A) (-u)
  val_inv := esr_mul_esr_neg A.complete (p_mem_maximalIdeal₂ A) u
  inv_val := by rw [mul_comm]; exact esr_mul_esr_neg A.complete (p_mem_maximalIdeal₂ A) u

theorem coe_expUnit₃ (u : A.R) : ((eU A u : A.Rˣ) : A.R) = auxTermOne (p_mem_maximalIdeal₂ A) u := rfl

theorem expUnit_add₂ (u v : A.R) : eU A (u + v) = eU A u * eU A v :=
  Units.ext (esr_add_eq_mul A.complete (p_mem_maximalIdeal₂ A) u v)

theorem coe_eU_eq_exf (u : A.R) : ((eU A u : A.Rˣ) : A.R) = exf (p_mem_maximalIdeal₂ A) ((p : A.R) ^ 2 * u) :=
  (exf_prime_sq_mul_eq_esr A.complete (p_mem_maximalIdeal₂ A) u).symm

end
end ExponentialUnitDerivation
end PeriodModule
end
section

open IsLocalRing Nat PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesDerivation PeriodModule.ExpSeriesCongruence
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

namespace PeriodModule
namespace IntegralExponentialPower
noncomputable section
variable {p : ℕ} [Fact p.Prime] (h : CompleteLocalExpLog p) (E : PadicCoeffField p) [fd : FiniteDimensional ℚ_[p] E]
include h

theorem integersExp_zero : PadicLogarithmUnits.integersExp h E 0 = 1 := (h E (LocalLiftingRing.integersCompleteLocal E fd)).choose_spec.2.1

theorem integersExp_intCast_mul {l : LocalLiftingRing.OE E} (hl : (p : LocalLiftingRing.OE E) ^ 2 ∣ l) (n : ℤ) :
    ((PadicLogarithmUnits.integersExp h E ((n : LocalLiftingRing.OE E) * l) : LocalLiftingRing.OE E) : Qp p) = ((PadicLogarithmUnits.integersExp h E l : LocalLiftingRing.OE E) : Qp p) ^ n := by
  have hadd := fun a b ha hb => PadicLogarithmUnits.integersExp_add (p := p) h E (a := a) (b := b) ha hb
  have hn : ∀ k : ℕ, PadicLogarithmUnits.integersExp h E ((k : LocalLiftingRing.OE E) * l) = PadicLogarithmUnits.integersExp h E l ^ k := fun k =>
    ExponentialContinuity.ex_nsmul p (PadicLogarithmUnits.integersExp h E) hadd (integersExp_zero h E) hl k
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [Int.cast_natCast, hn k, zpow_natCast]; simp
  · have hk : (p : LocalLiftingRing.OE E) ^ 2 ∣ (k : LocalLiftingRing.OE E) * l := dvd_mul_of_dvd_right hl _
    have e1 : PadicLogarithmUnits.integersExp h E (((-(k : ℤ) : ℤ) : LocalLiftingRing.OE E) * l) * PadicLogarithmUnits.integersExp h E ((k : LocalLiftingRing.OE E) * l) = 1 := by
      rw [← hadd _ _ (by rw [Int.cast_neg, Int.cast_natCast, neg_mul]; exact (dvd_neg).2 hk) hk]
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_add_cancel, integersExp_zero]
    have e2 := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) e1
    simp only [Subring.coe_mul, OneMemClass.coe_one, hn k, SubmonoidClass.coe_pow] at e2
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left e2

def qd (a : ℕ) (o : LocalLiftingRing.OE E) : LocalLiftingRing.OE E :=
  if hq : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ PadicLogarithmUnits.principalUnitLog h E o then hq.choose else 0

theorem log_eq_prime_pow_mul_qd {a : ℕ} {o : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o - 1) :
    PadicLogarithmUnits.principalUnitLog h E o = (p : LocalLiftingRing.OE E) ^ (a + 2) * qd h E a o := by
  have h2 : (p : LocalLiftingRing.OE E) ^ 2 ∣ o - 1 := (pow_dvd_pow _ (by omega)).trans ho
  have hq := PadicLogarithmUnits.p_pow_dvd_principalUnitLog h E h2 ho
  rw [qd, dif_pos hq]; exact hq.choose_spec

omit h fd in
theorem p_ne (K : ℕ) : (p : LocalLiftingRing.OE E) ^ K ≠ 0 :=
  pow_ne_zero _ (fun h0 => (Fact.out : p.Prime).ne_zero (by
    have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) h0
    simpa using this))

theorem logDivPPow_mul {a : ℕ} {o o' : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o - 1)
    (ho' : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o' - 1) : qd h E a (o * o') = qd h E a o + qd h E a o' := by
  have h2 : ∀ {u : LocalLiftingRing.OE E}, (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ u - 1 → (p : LocalLiftingRing.OE E) ^ 2 ∣ u - 1 :=
    fun hu => (pow_dvd_pow _ (by omega)).trans hu
  have hoo : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o * o' - 1 := by
    have e : o * o' - 1 = (o - 1) * o' + (o' - 1) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left ho _) ho'
  have e := PadicLogarithmUnits.principalUnitLog_mul₂ h E (h2 ho) (h2 ho')
  rw [log_eq_prime_pow_mul_qd h E ho, log_eq_prime_pow_mul_qd h E ho', log_eq_prime_pow_mul_qd h E hoo, ← mul_add] at e
  exact mul_left_cancel₀ (p_ne (E := E) _) e

variable {E} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

def pw (a : ℕ) (σ : A.R) (o : LocalLiftingRing.OE E) : A.Rˣ := ExponentialUnitDerivation.eU A (σ * algebraMap (LocalLiftingRing.OE E) A.R (qd h E a o))

theorem mul_fractionalPow₂ {a : ℕ} (σ : A.R) {o o' : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o - 1)
    (ho' : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o' - 1) : pw h A a σ (o * o') = pw h A a σ o * pw h A a σ o' := by
  rw [pw, pw, pw, logDivPPow_mul h E ho ho', map_add, mul_add, ExponentialUnitDerivation.expUnit_add₂]

theorem p_sq_mul_dvd_fractionalPow_sub_one (a : ℕ) (σ : A.R) (o : LocalLiftingRing.OE E) : (p : A.R) ^ 2 * σ ∣ ((pw h A a σ o : A.Rˣ) : A.R) - 1 :=
  (dvd_mul_of_dvd_left (mul_dvd_mul_left _ (dvd_mul_right σ _)) 1).trans (by
    rw [mul_one]; exact ExponentialUnitDerivation.p_sq_mul_dvd_expSeries_sub_one A _)

theorem smul_eq (a : ℕ) (σ : A.R) (o : LocalLiftingRing.OE E) :
    (p : A.R) ^ 2 * (σ * algebraMap (LocalLiftingRing.OE E) A.R (qd h E a o)) = ((p : LocalLiftingRing.OE E) ^ 2 * qd h E a o) • σ := by
  rw [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring

theorem derivation_pw_eq (a : ℕ) (σ : A.R) (o : LocalLiftingRing.OE E) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p)
    (hD : DerAt d D) : D ((pw h A a σ o : A.Rˣ) : A.R) =
      ((d ((pw h A a σ o : A.Rˣ) : A.R) : LocalLiftingRing.OE E) : Qp p) * (((p : LocalLiftingRing.OE E) ^ 2 * qd h E a o : LocalLiftingRing.OE E) • D σ) := by
  obtain ⟨C, hC⟩ := ExponentialUnitDerivation.der_bd d D hD
  have := derivation_esr ((LocalLiftingRing.OE E).subtype.comp d.toRingHom) D.toAddMonoidHom A.complete (p_mem_maximalIdeal₂ A) hD pnorm_lt C hC
    (σ * algebraMap (LocalLiftingRing.OE E) A.R (qd h E a o))
  rw [pw, ExponentialUnitDerivation.coe_expUnit₃]
  refine this.trans ?_
  congr 1
  change D _ = _
  rw [smul_eq, D.map_smul]

theorem derivation_pw_eq_zero (a : ℕ) (σ : A.R) (o : LocalLiftingRing.OE E) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p)
    (hD : DerAt d D) (hσ : D σ = 0) : D ((pw h A a σ o : A.Rˣ) : A.R) = 0 := by
  rw [derivation_pw_eq h A a σ o d D hD, hσ, smul_zero, mul_zero]

theorem point_fractionalPow_eq_zpow {a : ℕ} (σ : A.R) {o : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o - 1) {E' : PadicCoeffField p}
    (x : A.R →+* PadicHodge.OE E') (hx : IsIdentityOnIntegers x) (n : ℤ) (hσ : ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n) :
    ((x ((pw h A a σ o : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (o : Qp p) ^ n := by
  have h2 : (p : LocalLiftingRing.OE E) ^ 2 ∣ o - 1 := (pow_dvd_pow _ (by omega)).trans ho
  have hl := PadicLogarithmUnits.p_sq_dvd_principalUnitLog h E o
  have e := PointwiseSeriesValue.pt_eq (ExponentialUnitDerivation.expFamily_value_at_point A) (PadicLogarithmUnits.integersExp_pointwiseSeriesValue h E) x (PadicLogarithmUnits.integerRingComparison E)
    (a := (p : A.R) ^ 2 * (σ * algebraMap (LocalLiftingRing.OE E) A.R (qd h E a o))) (a' := (n : LocalLiftingRing.OE E) * PadicLogarithmUnits.principalUnitLog h E o)
    (dvd_mul_right _ _) (dvd_mul_of_dvd_right hl _) (by
      rw [PadicLogarithmUnits.coe_toPH_eq, map_mul, map_mul, map_pow, map_natCast, log_eq_prime_pow_mul_qd h E ho]
      push_cast
      rw [hσ, hx]
      ring)
  rw [pw, ExponentialUnitDerivation.coe_eU_eq_exf, e, PadicLogarithmUnits.coe_toPH_eq, integersExp_intCast_mul h E hl, PadicLogarithmUnits.expO_principalUnitLog h E h2]

end
end IntegralExponentialPower

theorem powC (p : ℕ) [Fact p.Prime] : FractionalUnitPower p := by
  intro E _ A a w σ hw
  have h := adic_exponential p
  refine ⟨IntegralExponentialPower.pw h A a σ w, IntegralExponentialPower.p_sq_mul_dvd_fractionalPow_sub_one h A a σ w, fun d D hD hσ => IntegralExponentialPower.derivation_pw_eq_zero h A a σ w d D hD hσ,
    fun E' x n _ _ hx hσ => IntegralExponentialPower.point_fractionalPow_eq_zpow h A σ hw x hx n hσ⟩

end PeriodModule
end
section

open IsLocalRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace ProductDerivationCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sub_mul_mem {R : Type} [CommRing R] {I : Ideal R} {u v : R} (hu : u - 1 ∈ I) (hv : v - 1 ∈ I) :
    u * v - 1 ∈ I := by
  have e : u * v - 1 = (u - 1) * v + (v - 1) := by ring
  rw [e]; exact I.add_mem (I.mul_mem_right _ hu) hv

theorem prod_sub_mem {R : Type} [CommRing R] {I : Ideal R} {ι : Type} (s : Finset ι) (g : ι → R)
    (h : ∀ i ∈ s, g i - 1 ∈ I) : ∏ i ∈ s, g i - 1 ∈ I :=
  Finset.prod_induction g (fun y => y - 1 ∈ I) (fun _ _ => sub_mul_mem) (by simp) h

theorem dvd_symm {E : PadicCoeffField p} {o : PadicHodge.OE E} {K : ℕ} (ho : (p : PadicHodge.OE E) ^ K ∣ o - 1) :
    (p : LocalLiftingRing.OE E) ^ K ∣ (TorsionFreeQuotientRing.eqv E).symm o - 1 := by
  have := map_dvd (TorsionFreeQuotientRing.eqv E).symm ho
  simpa only [map_sub, map_pow, map_natCast, map_one] using this

theorem coe_character_mul {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (PadicHodge.OE E)ˣ} (hr : ChR H ψ) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) : ((ψ (a * b) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) = (ψ a : PadicHodge.OE E) * (ψ b : PadicHodge.OE E) :=
  Subtype.ext (UnitValueMap.unitValue_char_mul hr ha hb)

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (h : CompleteLocalExpLog p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

def e0 (η₀ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) : A.Rˣ :=
  Units.map ((algebraMap (LocalLiftingRing.OE E) A.R).comp (TorsionFreeQuotientRing.eqv E).symm.toRingHom).toMonoidHom (η₀ γ)

omit [FiniteDimensional ℚ_[p] E] in
theorem e0_val (η₀ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) :
    ((e0 A η₀ γ : A.Rˣ) : A.R) = algebraMap (LocalLiftingRing.OE E) A.R ((TorsionFreeQuotientRing.eqv E).symm (η₀ γ : PadicHodge.OE E)) := rfl

def th (a : ℕ) (σ : A.R) (Θ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) : A.Rˣ :=
  IntegralExponentialPower.pw h A a σ ((TorsionFreeQuotientRing.eqv E).symm (Θ γ : PadicHodge.OE E))

variable {H : Subgroup (Γ p)}

theorem e0_mul {η₀ : Γ p → (PadicHodge.OE E)ˣ} (hr : ChR H η₀) {γ γ' : Γ p} (hγ : γ ∈ H) (hγ' : γ' ∈ H) :
    e0 A η₀ (γ * γ') = e0 A η₀ γ * e0 A η₀ γ' :=
  Units.ext (by rw [Units.val_mul, e0_val, e0_val, e0_val, coe_character_mul hr hγ hγ', map_mul, map_mul])

theorem th_mul {a : ℕ} (σ : A.R) {Θ : Γ p → (PadicHodge.OE E)ˣ} (hr : ChR H Θ)
    (hΘ : ∀ g ∈ H, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) {γ γ' : Γ p} (hγ : γ ∈ H)
    (hγ' : γ' ∈ H) : th h A a σ Θ (γ * γ') = th h A a σ Θ γ * th h A a σ Θ γ' := by
  rw [th, th, th, coe_character_mul hr hγ hγ', map_mul]
  exact IntegralExponentialPower.mul_fractionalPow₂ h A σ (dvd_symm (hΘ γ hγ)) (dvd_symm (hΘ γ' hγ'))

theorem e0_dvd {η₀ : Γ p → (PadicHodge.OE E)ˣ} {ϖ : LocalLiftingRing.OE E} {c : ℕ} (hϖ : (ϖ : Qp p) ≠ 0) {γ : Γ p}
    (hη : ‖(((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ c) :
    algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c ∣ ((e0 A η₀ γ : A.Rˣ) : A.R) - 1 := by
  have h1 : ϖ ^ c ∣ (TorsionFreeQuotientRing.eqv E).symm (η₀ γ : PadicHodge.OE E) - 1 :=
    LocalLiftingRing.dvd_of_norm (by simpa using pow_ne_zero c hϖ) (by simpa using hη)
  have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) h1
  rwa [map_pow, map_sub, map_one, ← e0_val] at this

theorem th_dvd (a : ℕ) {σ : A.R} (Θ : Γ p → (PadicHodge.OE E)ˣ) {y : A.R} (hσ : y ∣ σ) (γ : Γ p) :
    y ∣ ((th h A a σ Θ γ : A.Rˣ) : A.R) - 1 :=
  (hσ.trans (dvd_mul_left σ _)).trans (IntegralExponentialPower.p_sq_mul_dvd_fractionalPow_sub_one h A a σ _)

theorem prime_pow_dvd_e0_sub_one {η₀ : Γ p → (PadicHodge.OE E)ˣ} {γ : Γ p} {K : ℕ}
    (hη : (p : PadicHodge.OE E) ^ K ∣ ((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) :
    (p : A.R) ^ K ∣ ((e0 A η₀ γ : A.Rˣ) : A.R) - 1 := by
  have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) (dvd_symm hη)
  rwa [map_pow, map_sub, map_one, map_natCast, ← e0_val] at this

theorem prime_pow_dvd_th_sub_one {a : ℕ} (σ : A.R) {Θ : Γ p → (PadicHodge.OE E)ˣ} {γ : Γ p} {K : ℕ}
    (hΘ : (p : PadicHodge.OE E) ^ (a + 2 + K) ∣ ((Θ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) :
    (p : A.R) ^ K ∣ ((th h A a σ Θ γ : A.Rˣ) : A.R) - 1 := by
  set o := (TorsionFreeQuotientRing.eqv E).symm (Θ γ : PadicHodge.OE E)
  have ho := dvd_symm hΘ
  have ho2 : (p : LocalLiftingRing.OE E) ^ (a + 2) ∣ o - 1 := (pow_dvd_pow _ (by omega)).trans ho
  have h2 : (p : LocalLiftingRing.OE E) ^ 2 ∣ o - 1 := (pow_dvd_pow _ (by omega)).trans ho
  have h1 := PadicLogarithmUnits.p_pow_dvd_principalUnitLog h E h2 ho
  rw [IntegralExponentialPower.log_eq_prime_pow_mul_qd h E ho2, pow_add] at h1
  have h3 : (p : LocalLiftingRing.OE E) ^ K ∣ IntegralExponentialPower.qd h E a o := (mul_dvd_mul_iff_left (IntegralExponentialPower.p_ne E _)).1 h1
  have h4 := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) h3
  rw [map_pow, map_natCast] at h4
  exact (h4.trans ((dvd_mul_left _ σ).trans (dvd_mul_left _ _))).trans (ExponentialUnitDerivation.p_sq_mul_dvd_expSeries_sub_one A _)

theorem e0_pt (η₀ : Γ p → (PadicHodge.OE E)ˣ) {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E') (hx : IsIdentityOnIntegers x) (γ : Γ p) :
    ((x ((e0 A η₀ γ : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) := by
  rw [e0_val, hx, TorsionFreeQuotientRing.eqv_symm_val]

theorem th_pt {a : ℕ} (σ : A.R) (Θ : Γ p → (PadicHodge.OE E)ˣ) {γ : Γ p}
    (hΘ : (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E')
    (hx : IsIdentityOnIntegers x) (n : ℤ) (hσ : ((x σ : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n) :
    ((x ((th h A a σ Θ γ : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (((Θ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n := by
  rw [th, IntegralExponentialPower.point_fractionalPow_eq_zpow h A σ (dvd_symm hΘ) x hx n hσ, TorsionFreeQuotientRing.eqv_symm_val]

theorem e0_der (η₀ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p)
    (hD : DerAt d D) : D ((e0 A η₀ γ : A.Rˣ) : A.R) = 0 := by
  rw [e0_val]; exact ExponentialUnitDerivation.der_alg hD _

theorem th_der (a : ℕ) (σ : A.R) (Θ : Γ p → (PadicHodge.OE E)ˣ) (γ : Γ p) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E)
    (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (hD : DerAt d D) (hσ : D σ = 0) : D ((th h A a σ Θ γ : A.Rˣ) : A.R) = 0 :=
  IntegralExponentialPower.derivation_pw_eq_zero h A a σ _ d D hD hσ

end
end ProductDerivationCongruence
end PeriodModule
end
section

open IsLocalRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

namespace PeriodModule
namespace LocalCharacterFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_dvd_zp_sub_one {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {π z : A.R} (hπ : π ∣ (p : A.R)) (hπm : π ∈ maximalIdeal A.R)
    (hz : π ∣ z - 1) {c : ℕ} (hzc : π ^ c ∣ z - 1) (t : ℤ_[p]) : π ^ c ∣ PrincipalUnitPadicPower.zp z t - 1 := by
  have h1 := PrincipalUnitPadicPower.pow_succ_dvd_zp_sub_pow hπ hπm hz t (PadicExponentPower.appr_zmod t (le_refl c))
  have h2 : z - 1 ∣ z ^ t.appr c - 1 := by simpa using sub_dvd_pow_sub_pow z 1 (t.appr c)
  have e : PrincipalUnitPadicPower.zp z t - 1 = (PrincipalUnitPadicPower.zp z t - z ^ t.appr c) + (z ^ t.appr c - 1) := by ring
  rw [e]
  exact dvd_add ((pow_dvd_pow π (Nat.le_succ c)).trans h1) (hzc.trans h2)

def resPreimage₂ (j : Qb →+* Qp p) (g : G) : Γ p := if hg : ∃ γ, res j γ = g then hg.choose else 1

section
variable {j : Qb →+* Qp p} {k : Fld} {P : Ideal Zb} (hI : PadicHodge.Ind j P)
include hI

theorem localLift_spec {g : G} (hg : g ∈ loc k P) : res j (resPreimage₂ j g) = g ∧ resPreimage₂ j g ∈ localGaloisComap j k P := by
  have hD : g ∈ Dec P := (Subgroup.mem_inf.1 hg).1
  rw [← (PadicHodge.trans p).range P j hI] at hD
  have hex : ∃ γ, res j γ = g := hD
  have e : res j (resPreimage₂ j g) = g := by rw [resPreimage₂, dif_pos hex]; exact hex.choose_spec
  refine ⟨e, ?_⟩
  show res j (resPreimage₂ j g) ∈ loc k P
  rw [e]; exact hg

omit hI in
theorem localGaloisInverse_res (γ : Γ p) : resPreimage₂ j (res j γ) = γ := by
  have hex : ∃ γ', res j γ' = res j γ := ⟨γ, rfl⟩
  rw [resPreimage₂, dif_pos hex]
  exact ((PadicHodge.trans p).inj j).1 hex.choose_spec

theorem localGaloisInverse_mul {g g' : G} (hg : g ∈ loc k P) (hg' : g' ∈ loc k P) : resPreimage₂ j (g * g') = resPreimage₂ j g * resPreimage₂ j g' := by
  refine ((PadicHodge.trans p).inj j).1 ?_
  rw [map_mul, (localLift_spec hI hg).1, (localLift_spec hI hg').1, (localLift_spec hI ((loc k P).mul_mem hg hg')).1]

end

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (h : CompleteLocalExpLog p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

def chi (a : ℕ) {r : ℕ} (η₀ : Γ p → (PadicHodge.OE E)ˣ) (Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ) (σ : Fin r → A.R) (U : Γ p → A.Rˣ)
    (γ : Γ p) : A.Rˣ := ProductDerivationCongruence.e0 A η₀ γ * (∏ l, ProductDerivationCongruence.th h A a (σ l) (Θ l) γ) * U γ

variable {H : Subgroup (Γ p)} {a r : ℕ} {η₀ : Γ p → (PadicHodge.OE E)ˣ} {Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ} {σ : Fin r → A.R}
  {U : Γ p → A.Rˣ}

theorem chi_val (γ : Γ p) : ((chi h A a η₀ Θ σ U γ : A.Rˣ) : A.R) = ((ProductDerivationCongruence.e0 A η₀ γ : A.Rˣ) : A.R) *
    (∏ l, ((ProductDerivationCongruence.th h A a (σ l) (Θ l) γ : A.Rˣ) : A.R)) * ((U γ : A.Rˣ) : A.R) := by
  rw [chi, Units.val_mul, Units.val_mul, Units.coe_prod]

theorem chi_mul (hη₀ : ChR H η₀) (hΘ : ∀ l, ChR H (Θ l))
    (hΘa : ∀ l, ∀ g ∈ H, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ l g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1)
    (hU : ∀ γ ∈ H, ∀ γ' ∈ H, U (γ * γ') = U γ * U γ') {γ γ' : Γ p} (hγ : γ ∈ H) (hγ' : γ' ∈ H) :
    chi h A a η₀ Θ σ U (γ * γ') = chi h A a η₀ Θ σ U γ * chi h A a η₀ Θ σ U γ' := by
  simp only [chi, ProductDerivationCongruence.e0_mul A hη₀ hγ hγ', hU γ hγ γ' hγ',
    ProductDerivationCongruence.th_mul h A _ (hΘ _) (hΘa _) hγ hγ', Finset.prod_mul_distrib]
  ac_rfl

end
end LocalCharacterFamily
end PeriodModule
end
section

open IsLocalRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace CharacterFamilyDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem derivation_mul_eq_zero {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p}
    (hD : DerAt d D) {u v : A.R} (hu : D u = 0) (hv : D v = 0) : D (u * v) = 0 := by
  rw [hD, hu, hv]; simp

theorem derivation_prod_eq_zero₂ {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p}
    (hD : DerAt d D) {ι : Type} (s : Finset ι) (g : ι → A.R) (h : ∀ i ∈ s, D (g i) = 0) : D (∏ i ∈ s, g i) = 0 :=
  Finset.prod_induction g (fun y => D y = 0) (fun _ _ => derivation_mul_eq_zero hD) (ExponentialUnitDerivation.der_one hD) h

theorem diag_sub {R : Type} [CommRing R] (y : R) :
    (Matrix.diagonal (fun _ : Fin 1 => y) - 1) 0 0 = y - 1 := by
  simp [Matrix.sub_apply]

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (h : CompleteLocalExpLog p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
variable {H : Subgroup (Γ p)} {a r : ℕ} {η₀ : Γ p → (PadicHodge.OE E)ˣ} {Θ : Fin r → Γ p → (PadicHodge.OE E)ˣ} {σ : Fin r → A.R}
  {U : Γ p → A.Rˣ}

theorem chi_mem {ϖ : LocalLiftingRing.OE E} {c : ℕ} (hϖ : (ϖ : Qp p) ≠ 0)
    (hη₀c : ∀ γ ∈ H, ‖(((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ ^ c)
    (hσ : ∀ l, σ l ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (hUc : ∀ γ ∈ H, ((U γ : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) {γ : Γ p} (hγ : γ ∈ H) :
    ((LocalCharacterFamily.chi h A a η₀ Θ σ U γ : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c} := by
  rw [LocalCharacterFamily.chi_val]
  refine ProductDerivationCongruence.sub_mul_mem (ProductDerivationCongruence.sub_mul_mem ?_ (ProductDerivationCongruence.prod_sub_mem _ _ fun l _ => ?_)) (hUc γ hγ)
  · exact Ideal.mem_span_singleton.2 (ProductDerivationCongruence.e0_dvd A hϖ (hη₀c γ hγ))
  · exact Ideal.mem_span_singleton.2 (ProductDerivationCongruence.th_dvd h A a (Θ l) (Ideal.mem_span_singleton.1 (hσ l)) γ)

theorem exists_open_chi_sub_one_mem_maximalIdeal_pow (hη₀ : ChR H η₀) (hΘ : ∀ l, ChR H (Θ l))
    (hUc : ∀ K : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ γ ∈ V, γ ∈ H →
      ((U γ : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K) (K : ℕ) :
    ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ γ ∈ V, γ ∈ H →
      ((LocalCharacterFamily.chi h A a η₀ Θ σ U γ : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := by
  obtain ⟨U0, hU0, h0⟩ := hη₀.cts K
  choose Ul hUl hl using fun l => (hΘ l).cts (a + 2 + K)
  obtain ⟨Ud, hUd, hd⟩ := hUc K
  refine ⟨U0 ⊓ (⨅ l, Ul l) ⊓ Ud, ?_, fun γ hγV hγ => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hU0.inter (isOpen_iInter_of_finite hUl)).inter hUd
  obtain ⟨⟨hγ0, hγl⟩, hγd⟩ := Subgroup.mem_inf.1 hγV |>.imp_left Subgroup.mem_inf.1
  rw [Subgroup.mem_iInf] at hγl
  have hp := ExpSeriesCongruence.p_mem_maximalIdeal₂ A
  rw [LocalCharacterFamily.chi_val]
  refine ProductDerivationCongruence.sub_mul_mem (ProductDerivationCongruence.sub_mul_mem ?_ (ProductDerivationCongruence.prod_sub_mem _ _ fun l _ => ?_)) (hd γ hγd hγ)
  · have := h0 γ hγ0 hγ 0 0
    rw [diag_sub] at this
    exact PrincipalUnitPadicPower.dvd_mem A hp (ProductDerivationCongruence.prime_pow_dvd_e0_sub_one A this)
  · have := hl l γ (hγl l) hγ 0 0
    rw [diag_sub] at this
    exact PrincipalUnitPadicPower.dvd_mem A hp (ProductDerivationCongruence.prime_pow_dvd_th_sub_one h A (σ l) this)

theorem chi_der (γ : Γ p) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (hD : DerAt d D)
    (hσ : ∀ l, D (σ l) = 0) (hU : D ((U γ : A.Rˣ) : A.R) = 0) :
    D ((LocalCharacterFamily.chi h A a η₀ Θ σ U γ : A.Rˣ) : A.R) = 0 := by
  rw [LocalCharacterFamily.chi_val]
  exact derivation_mul_eq_zero hD (derivation_mul_eq_zero hD (ProductDerivationCongruence.e0_der A η₀ γ d D hD)
    (derivation_prod_eq_zero₂ hD _ _ fun l _ => ProductDerivationCongruence.th_der h A a (σ l) (Θ l) γ d D hD (hσ l))) hU

theorem chi_pt (hΘa : ∀ l, ∀ g ∈ H, (p : PadicHodge.OE E) ^ (a + 2) ∣ ((Θ l g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1)
    {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E') (hx : IsIdentityOnIntegers x) (n : Fin r → ℤ)
    (hσn : ∀ l, ((x (σ l) : PadicHodge.OE E') : Qp p) = (p : Qp p) ^ a * n l) {γ : Γ p} (hγ : γ ∈ H) :
    ((x ((LocalCharacterFamily.chi h A a η₀ Θ σ U γ : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) =
      (((η₀ γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (∏ l, (((Θ l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) ^ n l) *
        ((x ((U γ : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) := by
  rw [LocalCharacterFamily.chi_val, map_mul, map_mul, map_prod]
  push_cast
  rw [ProductDerivationCongruence.e0_pt A η₀ x hx γ]
  congr 2
  exact Finset.prod_congr rfl fun l _ => ProductDerivationCongruence.th_pt h A (σ l) (Θ l) (hΘa l γ hγ) x hx (n l) (hσn l)

end
end CharacterFamilyDerivation
end PeriodModule
end
section

open IsLocalRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule

theorem etaAll (p : ℕ) [Fact p.Prime] : EtaAll p := by
  intro E fd A k P j f a c r ϖ η₀ Θ σ z hI hk hRD hc hϖ hη₀ hΘ hη₀c hΘa hσ hz
  have h := adic_exponential p
  have hH : IsOpen (localGaloisComap j k P : Set (Γ p)) := ((PadicHodge.trans p).op P j k hI hk).1
  have hϖp : ϖ ∣ (p : LocalLiftingRing.OE E) := hϖ.2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have hπp : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ (p : A.R) := by
    have := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) hϖp; rwa [map_natCast] at this
  have hπm : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∈ maximalIdeal A.R := A.lam ϖ hϖ.1
  have hzc : algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c ∣ z - 1 := Ideal.mem_span_singleton.1 hz
  have hzπ : algebraMap (LocalLiftingRing.OE E) A.R ϖ ∣ z - 1 := (dvd_pow_self _ (by omega)).trans hzc
  have hϖ0 : ((ϖ : LocalLiftingRing.OE E) : Qp p) ≠ 0 := fun h0 => by
    obtain ⟨q, hq⟩ := hϖp
    have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) hq
    simp only [Subring.coe_mul, h0, zero_mul] at this
    exact LocalLiftingRing.l_ne (by simpa using this)
  let U : Γ p → A.Rˣ := fun γ => PrincipalUnitPadicPower.padicPowUnit hπp hπm hzπ (DegreeCharacter.dg f γ)
  have hUval : ∀ γ, ((U γ : A.Rˣ) : A.R) = PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f γ) := fun γ => rfl
  have hUm : ∀ γ ∈ localGaloisComap j k P, ∀ γ' ∈ localGaloisComap j k P, U (γ * γ') = U γ * U γ' := fun γ hγ γ' hγ' =>
    Units.ext (by rw [Units.val_mul, hUval, hUval, hUval, DegreeCharacter.degreeChar_mul hH hRD hγ hγ', PrincipalUnitPadicPower.padicPow_add₃ hπp hπm hzπ])
  have hUc : ∀ K : ℕ, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ γ ∈ V, γ ∈ localGaloisComap j k P →
      ((U γ : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := fun K => by
    obtain ⟨V, hV, hd⟩ := DegreeCharacter.exists_open_subgroup_pow_dvd_dg hH hRD K
    exact ⟨V, hV, fun γ hγV hγ => Ideal.pow_le_pow_right (Nat.le_succ K)
      (PrincipalUnitPadicPower.dvd_mem A hπm (PrincipalUnitPadicPower.pow_succ_dvd_padicPow_sub_one hπp hπm hzπ _ (hd γ hγV hγ)))⟩
  have h1 : DegreeCharacter.dg f (1 : Γ p) = 0 :=
    DegreeCharacter.dg_eq_zero_of_deg_zero hH hRD (localGaloisComap j k P).one_mem fun x _ => by simp
  refine ⟨fun g => LocalCharacterFamily.chi h A a η₀ Θ σ U (LocalCharacterFamily.resPreimage₂ j g), ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg g' hg'
    beta_reduce
    rw [LocalCharacterFamily.localGaloisInverse_mul hI hg hg']
    exact LocalCharacterFamily.chi_mul h A hη₀ hΘ hΘa hUm (LocalCharacterFamily.localLift_spec hI hg).2 (LocalCharacterFamily.localLift_spec hI hg').2
  · intro K
    obtain ⟨V, hV, hχ⟩ := CharacterFamilyDerivation.exists_open_chi_sub_one_mem_maximalIdeal_pow h A (a := a) (σ := σ) hη₀ hΘ hUc K
    obtain ⟨k', -, hk'f, hle⟩ := ((PadicHodge.trans p).op P j k hI hk).2.2 V hV
    refine ⟨k', hk'f, fun g hg hgN => ?_⟩
    obtain ⟨e1, e2⟩ := LocalCharacterFamily.localLift_spec hI hg
    have hk' : LocalCharacterFamily.resPreimage₂ j g ∈ localGaloisComap j k' P := by
      show res j (LocalCharacterFamily.resPreimage₂ j g) ∈ loc k' P
      rw [e1]; exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hgN⟩
    exact hχ _ (hle hk') e2
  · intro g hg
    exact CharacterFamilyDerivation.chi_mem h A hϖ0 (fun γ hγ => hη₀c γ hγ) hσ
      (fun γ _ => Ideal.mem_span_singleton.2 (LocalCharacterFamily.pow_dvd_zp_sub_one hπp hπm hzπ hzc _)) (LocalCharacterFamily.localLift_spec hI hg).2
  · intro d D hD hσ0
    constructor
    · intro g hg
      obtain ⟨hgl, hgi⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨e1, e2⟩ := LocalCharacterFamily.localLift_spec hI hgl
      have hdeg : Deg (LocalCharacterFamily.resPreimage₂ j g) 0 0 := ((PadicHodge.trans p).ine P j _ hI).1 (by rw [e1]; exact hgi)
      refine CharacterFamilyDerivation.chi_der h A _ d D hD hσ0 ?_
      rw [hUval, DegreeCharacter.dg_eq_zero_of_deg_zero hH hRD e2 hdeg, PrincipalUnitPadicPower.padicPow_zero₂ hπp hπm hzπ]
      exact ExponentialUnitDerivation.der_one hD
    · intro hall
      obtain ⟨h₀, h₀H, hd₀⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hRD
      have e := hall (res j h₀) h₀H
      simp only [LocalCharacterFamily.localGaloisInverse_res] at e
      rw [LocalCharacterFamily.chi_val, hUval, DegreeCharacter.degreeChar_frobenius hH hRD h₀H hd₀, PrincipalUnitPadicPower.padicPow_one₃ hπp hπm hzπ] at e
      have hB : D (((ProductDerivationCongruence.e0 A η₀ h₀ : A.Rˣ) : A.R) *
          ∏ l, ((ProductDerivationCongruence.th h A a (σ l) (Θ l) h₀ : A.Rˣ) : A.R)) = 0 :=
        CharacterFamilyDerivation.derivation_mul_eq_zero hD (ProductDerivationCongruence.e0_der A η₀ h₀ d D hD)
          (CharacterFamilyDerivation.derivation_prod_eq_zero₂ hD _ _ fun l _ => ProductDerivationCongruence.th_der h A a (σ l) (Θ l) h₀ d D hD (hσ0 l))
      rw [hD, hB, mul_zero, add_zero] at e
      have hBu : IsUnit (((ProductDerivationCongruence.e0 A η₀ h₀ : A.Rˣ) : A.R) *
          ∏ l, ((ProductDerivationCongruence.th h A a (σ l) (Θ l) h₀ : A.Rˣ) : A.R)) := by
        rw [← Units.coe_prod, ← Units.val_mul]; exact Units.isUnit _
      have hdB := hBu.map d
      have hne : ((d (((ProductDerivationCongruence.e0 A η₀ h₀ : A.Rˣ) : A.R) *
          ∏ l, ((ProductDerivationCongruence.th h A a (σ l) (Θ l) h₀ : A.Rˣ) : A.R)) : LocalLiftingRing.OE E) : Qp p) ≠ 0 := fun h0 =>
        not_isUnit_zero (by rwa [show d _ = 0 from Subtype.ext h0] at hdB)
      exact (mul_eq_zero.1 e).resolve_left hne
  · intro E' x n _ _ hx hσn
    refine ⟨fun γ => Units.map x.toMonoidHom (U γ), ⟨?_, fun g hg hd => ?_, fun g hg hd => ?_⟩, fun γ hγ => ?_⟩
    · refine UnitValueMap.isContinuousRep_of_norm_sub_one_le hH ?_ ?_ ?_
      · show ((x (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f 1)) : PadicHodge.OE E') : Qp p) = 1
        rw [h1, PrincipalUnitPadicPower.padicPow_zero₂ hπp hπm hzπ, map_one]; rfl
      · intro g hg g' hg'
        show ((x ((U (g * g') : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = _
        rw [hUm g hg g' hg', Units.val_mul, map_mul]; rfl
      · intro K
        obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2
          (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) : 0 < ‖(p : Qp p)‖) K) hϖ.1
        obtain ⟨V, hV, hd⟩ := DegreeCharacter.exists_open_subgroup_pow_dvd_dg hH hRD n0
        refine ⟨V, hV, fun g hgV hg => ?_⟩
        obtain ⟨w, hw⟩ := (pow_dvd_pow _ (Nat.le_succ n0)).trans (PrincipalUnitPadicPower.pow_succ_dvd_padicPow_sub_one hπp hπm hzπ _ (hd g hgV hg))
        show ‖((x (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f g)) : PadicHodge.OE E') : Qp p) - 1‖ ≤ _
        have e : ((x (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f g)) : PadicHodge.OE E') : Qp p) - 1 =
            ((ϖ : LocalLiftingRing.OE E) : Qp p) ^ n0 * ((x w : PadicHodge.OE E') : Qp p) := by
          rw [← sub_add_cancel (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f g)) 1, hw, map_add, map_mul, map_pow, map_one]
          push_cast
          rw [hx]; ring
        rw [e, norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (by positivity) (x w).2.2).trans hn0.le
    · refine Units.ext (Subtype.ext ?_)
      show ((x (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f g)) : PadicHodge.OE E') : Qp p) = 1
      rw [DegreeCharacter.dg_eq_zero_of_deg_zero hH hRD hg hd, PrincipalUnitPadicPower.padicPow_zero₂ hπp hπm hzπ, map_one]; rfl
    · show ((x (PrincipalUnitPadicPower.zp z (DegreeCharacter.dg f g)) : PadicHodge.OE E') : Qp p) = _
      rw [DegreeCharacter.degreeChar_frobenius hH hRD hg hd, PrincipalUnitPadicPower.padicPow_one₃ hπp hπm hzπ]
    · simp only [LocalCharacterFamily.localGaloisInverse_res]
      exact CharacterFamilyDerivation.chi_pt h A hΘa x hx n hσn hγ

end PeriodModule
end
section

namespace PeriodModule

theorem perFin2 (p : ℕ) [Fact p.Prime] : PerFin2 p :=
  perFin2_of p (wCrisK1_holds p) (periodLimit_holds p) (w2m_holds p) (chrLw p) (chrDir p) (PhiModuleTheory.T.deRhamBasis_laws p) (cycFAll p) (EichlerShimuraIwahori.laws_holds p)

end PeriodModule
end
section

namespace PeriodModule

theorem identL_of (p : ℕ) [Fact p.Prime] (h1 : PerFin2 p) (h2 : RamChr p) : IdentL p :=
  CharacterIdentification.main p (perChrM p) h1 h2

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def K3B : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m g : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p) (IsB : Sg E → Prop) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
  (ρ₀ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η₀ : ℕ → Γ p → (PadicHodge.OE E)ˣ) (wt w₁ : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ)
  (a : ℕ → Qp p) (ρ : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (β : GL (Fin m) (Qp p)),
  Big H E → Classicality.EmbeddingRepresentatives H f T π → (∀ δ ∈ T, π δ ∈ E) → Rp H (fun h => (ρ₀ h).val) →
  BasePointHypotheses H m g IsB kB IsA lo hi ρ₀ η₀ wt ew → (∀ i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter H f (η₀ i) (a i) (ew i)) →
  (∀ (i : ℕ) δ, 1 ≤ i → i ≤ m → IsA δ → ew i δ ≤ g + i * lo δ) →
  (∀ h ∈ H, ρ h * β.val = β.val * (ρ₀ h).val.map (PadicHodge.OE E).val) → ChangeOfWeight.LimAt H f T π ρ w₁ a →
  (∀ δ, Finset.univ.val.map (w₁ δ) = Finset.univ.val.map (wt δ)) ∧ ∀ δ σ, Cmp δ σ → IsB σ → w₁ δ = wt δ

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section

theorem k3B_of (p : ℕ) [Fact p.Prime] (h1 : PerFin2 p) (h2 : SenLim p) (h3 : RefinedPointFrameIndependent p) (h4 : ClPer p) :
    K3B p := by
  intro E _ H f m g T π IsB kB IsA lo hi ρ₀ η₀ wt w₁ ew a ρ β hBig hEmb hπ hRp0 hBase hCr hlo hcj hLim
  obtain ⟨-, -, -, hDB0, -, hmono, hAB, hbox, hkB0, hkB, -, hexact, -, -, -⟩ := hBase
  obtain ⟨E', hE'fd, ρ₁, β₁, hc1, hLoc⟩ := hLim
  have hle : E ≤ E ⊔ E' := le_sup_left
  have hle' : E' ≤ E ⊔ E' := le_sup_right
  have : FiniteDimensional ℚ_[p] (E ⊔ E' : PadicCoeffField p) := IntermediateField.finiteDimensional_sup E E'
  have hcj2 : ∀ h ∈ H, (ChangeOfWeight.ConjugateRefinedLimit.extendCoeffGL hle ρ₀ h).val.map (OE (E ⊔ E')).val =
      (β⁻¹ * β₁).val * (ρ₁ h).val.map (OE E').val * ((β⁻¹ * β₁)⁻¹).val := fun h hh => by
    rw [ChangeOfWeight.ConjugateRefinedLimit.extendCoeffGL_map_val]
    exact WeightMultisetLimit.eq_conj_of_intertwiners β β₁ (ρ h) _ _ (hcj h hh) (hc1 h hh)
  obtain ⟨ρ', wt₁, wt', hR2, hR', hDB, hlim⟩ := ChangeOfWeight.ConjugateRefinedLimit.limLoc_of_conj hle' (β⁻¹ * β₁) hcj2 hLoc
  set ρ₂ := ChangeOfWeight.ConjugateRefinedLimit.extendCoeffGL hle ρ₀ with hρ₂
  have hAdequacyOfBigResidualImage : Big H (E ⊔ E') := fun b hb γ => hle (hBig b hb γ)
  obtain ⟨M₀, hM₀, hPF⟩ := h1 E H f T π hBig hEmb hπ
  have hZ : ∀ i, ∃ Zi : Finset ℤ, 1 ≤ i → i ≤ m → ∀ j ∉ Zi, ∀ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m) → ℤ)
      (A' : ℕ → Qp p) (kk : Sg (E ⊔ E') → ℕ), M₀ ∣ M → (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → s δ = s δ') →
      Classicality.LimPts H f T π m M (twistedBlockSum n j (fun h => (ρ₂ h).val) fun h => (ρ' h).val) w s A' →
      A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i → (∀ δ, ew i δ + n * i ≤ g + partialWeightSum (w δ) i) →
      (∀ δ σ, Cmp δ σ → (kk σ : ℤ) ≤ g + partialWeightSum (w δ) i - n * i - ew i δ) →
      HasPer H (twistedExteriorPower₂ i (fun h => (ρ₂ h).val) (SequenceMemberLimit.upU hle (η₀ i))) (AlgHom.id ℤ_[p] (OE (E ⊔ E'))) g kk := by
    intro i
    by_cases hic : 1 ≤ i ∧ i ≤ m
    · obtain ⟨Zi, hZi⟩ := hPF m m H (E ⊔ E') (fun h => (ρ₂ h).val) (fun h => (ρ' h).val)
        (SequenceMemberLimit.upU hle (η₀ i)) (a i) (ew i) g i le_rfl hEmb.rd hle hAdequacyOfBigResidualImage hR2 hR' hic.1 hic.2
        (CrystallineCoefficientExtension.crystallineCharacter_extendCoefficients hle (hCr i hic.1 hic.2))
      exact ⟨Zi, fun _ _ => hZi⟩
    · exact ⟨∅, fun h1' h2' => absurd ⟨h1', h2'⟩ hic⟩
  choose Zf hZf using hZ
  obtain ⟨j, hj, n, M, w, s, A', hM, hws, hw, hgap, hLP, hA'⟩ := hlim M₀ hM₀ ((Finset.range (m + 1)).biUnion Zf)
  have hms : ∀ δ W, PhiModuleTheory.T.DBs (toL ρ₀) δ W → Finset.univ.val.map (w₁ δ) = Finset.univ.val.map W :=
    fun δ W hW => WeightMultisetLimit.limit_weights_multiset_eq h2 (E ⊔ E') H f m M T π ρ₂ ρ' n j w s A' δ (w₁ δ) (wt₁ δ) W (wt' δ) hR2 hR'
      (hDB δ).1 (hDB δ).2 (by rw [hρ₂, ChangeOfWeight.ConjugateRefinedLimit.toL_extendCoeffGL]; exact hW) (hw δ) (hgap δ) hLP
  have hP1 : ∀ δ, Finset.univ.val.map (w₁ δ) = Finset.univ.val.map (wt δ) := fun δ => hms δ _ (hDB0 δ)
  refine ⟨hP1, ?_⟩
  have hbx : ∀ δ, IsA δ → ∀ l, lo δ ≤ w₁ δ l := fun δ hA l => by
    obtain ⟨-, W, hWb, hWd⟩ := hbox δ hA
    exact (WeightMultisetLimit.mem_Icc_of_multiset_eq (hms δ W hWd) hWb l).1
  have hsw : ∀ δ i, i ≤ m → partialWeightSum (w δ) i = partialWeightSum (w₁ δ) i + n * i := fun δ i hi =>
    ContinuousFamilyRepresentation.partialSum_first_block_shift (w δ) (w₁ δ) n (hw δ) i hi
  have hew : ∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ g + partialWeightSum (w₁ δ) i := fun i δ hi1 him => by
    obtain ⟨σ, hσ⟩ := TangentBlockRepresentation.ex_cmp (E := E) δ
    by_cases hB : IsB σ
    · have e := hkB i δ σ hi1 him hσ hB
      have := WeightPartialSums.partialSum_le_of_strictMono ((hmono δ σ hσ).1 hB) (hP1 δ) i
      have : (0 : ℤ) ≤ kB i σ := Int.natCast_nonneg _
      linarith
    · have hA := (hAB δ σ hσ).2 hB
      have := hlo i δ hi1 him hA
      have := WeightMultisetLimit.mul_le_partialSum (w₁ δ) (lo δ) (hbx δ hA) i him
      linarith
  have hkle : ∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB i σ : ℤ) ≤ g + partialWeightSum (w₁ δ) i - ew i δ :=
    fun i δ σ hi1 him hσ => by
    by_cases hB : IsB σ
    · have e := hkB i δ σ hi1 him hσ hB
      have := WeightPartialSums.partialSum_le_of_strictMono ((hmono δ σ hσ).1 hB) (hP1 δ) i
      linarith
    · rw [hkB0 i σ hB]; have := hew i δ hi1 him; push_cast; linarith
  intro δ σ hδσ hB
  have hsm : StrictMono (wt δ) := (hmono δ σ hδσ).1 hB
  by_contra hne
  obtain ⟨i, hi1, him, hlt⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ partialWeightSum (wt δ) i < partialWeightSum (w₁ δ) i := by
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    exact hne (WeightPartialSums.eq_of_partialSum_le hsm (hP1 δ) hc)
  have hjZ : j ∉ Zf i := fun h => hj (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), h⟩)
  have hK : ∀ δ', Cmp δ' σ → w₁ δ' = w₁ δ ∧ wt δ' = wt δ := fun δ' hc => by
    have hk := SameEmbeddingWeights.sameK_of_cmp hBig hδσ hc
    have e1 : w₁ δ' = w₁ δ := funext fun l => by
      have := congrFun (hws δ δ' hk).1 (Fin.castAdd m l)
      linarith [hw δ l, hw δ' l]
    refine ⟨e1, WeightMultisetLimit.eq_of_strictMono_of_multiset_eq ((hmono δ' σ hc).1 hB) hsm ?_⟩
    rw [← hP1 δ', ← hP1 δ, e1]
  have hP := hZf i hi1 him j hjZ n M w s A'
    (fun τ => Function.update (kB i) σ (kB i σ + 1) (BaseCoefficientField.rs hle τ)) hM
    (fun δ₁ δ₂ h => (hws δ₁ δ₂ h).2) hLP (hA' i hi1 him)
    (fun δ' => by rw [hsw δ' i him]; have := hew i δ' hi1 him; linarith)
    (fun δ' τ hc => by
      rw [hsw δ' i him]
      have hc' := ContinuousFamilyRepresentation.compatible_restrict_embedding hle hc
      by_cases hτ : BaseCoefficientField.rs hle τ = σ
      · simp only [hτ, Function.update_self]
        rw [hτ] at hc'
        have e := hkB i δ' σ hi1 him hc' hB
        obtain ⟨e1, e2⟩ := hK δ' hc'
        rw [e2] at e
        rw [e1]
        push_cast; linarith
      · simp only [Function.update_of_ne hτ]
        have := hkle i δ' _ hi1 him hc'
        linarith)
  exact hexact i σ hi1 him hB (ExactOrderDescent.has_desc hle h4 hBig (WedgePeriodBaseChange.isContinuousRep_exteriorPowerTwist_val i ρ₀ (η₀ i) hRp0 (hCr i hi1 him).1)
    (WedgePeriodBaseChange.wdg_map_inc_eq hle i ρ₀ ρ₂ (η₀ i) (SequenceMemberLimit.upU hle (η₀ i)) (fun _ _ => rfl) (fun _ _ => rfl)) hP)

end
end PeriodModule
end
section

namespace PeriodModule
variable (p : ℕ) [Fact p.Prime]

theorem etaAllM : EtaAll p := etaAll p
theorem powCM : FractionalUnitPower p := powC p
theorem crystalline_character_laws : CrystallineCharacterLaws p := chrLw p
theorem chrDirM : ChrDir p := chrDir p
theorem finPtExM : FinPtEx p := finPtEx p
theorem refined_point_isPeriodDeRhamPoint : RefinedPointIsPeriodDeRhamPoint p := refinedPointMemEigenlocus_holds p
theorem curveFamM : CurveFam p := curveFam p
theorem discDensM : DiscDens p := discDens p
theorem tangent_bound_fixed_parameters : TangentBoundFixedParameters p := tanKk p
theorem sen_limit_holds : SenLimG p := senLimG p
theorem senLimM : SenLim p := senLim p
theorem perFin2M : PerFin2 p := perFin2 p
theorem limX_holds : RefinedLimitFirstBlock p := limX_of p (perFin2 p) (senLim p)
theorem ramChrM : RamChr p := ramChr p
theorem identLM : IdentL p := identL_of p (perFin2 p) (ramChr p)
theorem xConjM : RefinedPointConjugationInvariance p := xConj p
theorem refined_point_frame_independent : RefinedPointFrameIndependent p := refConj p
theorem baseDescM : BaseDesc p := baseDesc_of p (clPerM p)
theorem baseAscM : BaseAsc p := baseAsc_of p (clPerM p)
theorem k3B_holds : K3B p := k3B_of p (perFin2 p) (senLim p) (refConj p) (clPerM p)

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CharacterFrobeniusProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zpow_sum_of_ne_zero {K : Type} [Field K] {ι : Type} (x : K) (hx : x ≠ 0) (s : Finset ι) (g : ι → ℤ) :
    x ^ (∑ a ∈ s, g a) = ∏ a ∈ s, x ^ g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

theorem frob_eq {K : Type} [Field K] {ι κ : Type} [Fintype ι] (T : Finset κ) (π : κ → K) (hπ : ∀ δ ∈ T, π δ ≠ 0)
    (B : ι → K) (e : ι → κ → ℤ) (c : ι → ℕ) :
    (∏ a, (B a / ∏ δ ∈ T, π δ ^ e a δ) ^ c a) * ∏ δ ∈ T, π δ ^ (∑ a, (c a : ℤ) * e a δ) = ∏ a, B a ^ c a := by
  have hP : ∀ a, ∏ δ ∈ T, π δ ^ e a δ ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ δ hδ)
  have e2 : ∏ δ ∈ T, π δ ^ (∑ a, (c a : ℤ) * e a δ) = ∏ a, (∏ δ ∈ T, π δ ^ e a δ) ^ c a := by
    rw [Finset.prod_congr rfl fun δ hδ => zpow_sum_of_ne_zero (π δ) (hπ δ hδ) _ _, Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun δ _ => ?_
    rw [zpow_mul', zpow_natCast]
  rw [e2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← mul_pow, div_mul_cancel₀ _ (hP a)]

end
end CharacterFrobeniusProduct

noncomputable section
open CharacterFrobeniusProduct

theorem inBEx (p : ℕ) [Fact p.Prime] : DirectionCharactersExist p := by
  intro E _ H f d₀ T π hB hT hπ
  obtain ⟨M, hM, hD⟩ := chrDirM p E H f d₀ T π hB hT hπ
  refine ⟨M, hM, ?_⟩
  intro n₀ mC S C d r l₀ dr ϖv θ ρe ηe hd hd0 hR hA hU hπϖ h0 hK hMd
  have hL := crystalline_character_laws p
  obtain ⟨Θz, hΘz, -⟩ := hD (fun _ => 0) (fun _ _ _ => rfl)
  have h1 : Classicality.IsCrystallineCharacter H f (1 : Γ p → (OE E)ˣ) 1 0 := BlockProductCrystalline.crys_one hL hΘz
  have hq : ∀ (l : Fin r) (i : ℕ), ∃ Θ : Γ p → (OE E)ˣ, l ≠ l₀ →
      Classicality.IsCrystallineCharacter H f Θ (∏ δ ∈ T, π δ ^ partialWeightSum (dr l δ) i) (fun δ => partialWeightSum (dr l δ) i) ∧
      ∀ h ∈ H, (p : OE E) ^ d₀ ∣ ((Θ h : (OE E)ˣ) : OE E) - 1 := by
    intro l i
    by_cases hl : l = l₀
    · exact ⟨1, fun h => absurd hl h⟩
    have hs : ∀ δ, partialWeightSum (dr l δ) i = (M : ℤ) * partialWeightSum (fun b => dr l δ b / M) i := by
      intro δ
      unfold partialWeightSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact (Int.mul_ediv_cancel' (hMd l hl δ b)).symm
      · simp
    obtain ⟨Θ, hc, hv⟩ := hD (fun δ => partialWeightSum (fun b => dr l δ b / M) i) (fun δ δ' hδ => by rw [hK l δ δ' hδ])
    refine ⟨Θ, fun _ => ⟨?_, hv⟩⟩
    simp only [hs]
    exact hc
  choose Θo hΘo using hq
  have hπ0 : ∀ δ ∈ T, π δ ≠ 0 := by
    intro δ hδ h0'
    have h2 := hT.abs δ hδ
    rw [h0', norm_zero, zero_pow (Finset.card_ne_zero.2 ⟨δ, hδ⟩)] at h2
    exact (pow_ne_zero f (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))) h2.symm
  have hx : ∀ a, S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ ∈ E ∧
      ‖S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ - 1‖ ≤ ‖(p : Qp p)‖ ^ d := by
    intro a
    refine ⟨div_mem (CharacterPeriodGaloisAction.frobenius_eigenvalue_mem_field (EichlerShimuraIwahori.laws_holds p) hT.op hT.rd.1 (hA.th a).1.2.2.1)
      (prod_mem fun δ hδ => zpow_mem (hπ δ hδ) _), ?_⟩
    have h2 := (hR.nrm f T ϖv hT.rd hT.rep hU).1 a
    have e : ∏ δ ∈ T, π δ ^ S.dθ a δ = ∏ δ ∈ T, δ ϖv ^ S.dθ a δ :=
      Finset.prod_congr rfl fun δ hδ => by rw [hπϖ δ hδ]
    rw [e]
    exact h2
  have hp1 : ‖(p : Qp p)‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) (LocalLiftingRing.norm_l (l := p)).le
  have hxn : ∀ a, ‖S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ‖ ≤ 1 := by
    intro a
    have e : S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ = (S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ - 1) + 1 := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hx a).2.trans hp1) (by simp))
  let xo : Fin n₀ → LocalLiftingRing.OE E := fun a => ⟨S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(hx a).1, hxn a⟩⟩
  have hxd : ∀ a, (p : LocalLiftingRing.OE E) ^ d ∣ xo a - 1 := by
    intro a
    refine LocalLiftingRing.dvd_of_norm ?_ ?_
    · push_cast
      exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    · push_cast
      rw [norm_pow]
      exact (hx a).2
  have hxQ : ∀ (c : Fin n₀ → ℕ), (((∏ a, xo a ^ c a : LocalLiftingRing.OE E)) : Qp p) =
      ∏ a, (S.bθ a ^ f / ∏ δ ∈ T, π δ ^ S.dθ a δ) ^ c a := by
    intro c; push_cast; rfl
  have hθQ : ∀ (c : Fin n₀ → ℕ) h, (((∏ a, θ a ^ c a) h : (OE E)ˣ) : OE E) = ∏ a, ((θ a h : (OE E)ˣ) : OE E) ^ c a := by
    intro c h; simp [Finset.prod_apply]
  have hsw : ∀ i δ, partialWeightSum (dr l₀ δ) i = ∑ a, (S.cnt i a : ℤ) * S.dθ a δ := by
    intro i δ
    rw [← BlockProductCrystalline.initialSum_block_eq_sum_count_mul S (fun a => S.dθ a δ) i]
    congr 1; funext b; exact h0 δ b
  have hfr : ∀ i, ((∏ a, xo a ^ S.cnt i a : LocalLiftingRing.OE E) : Qp p) * ∏ δ ∈ T, π δ ^ partialWeightSum (dr l₀ δ) i =
      ∏ a, (S.bθ a ^ f) ^ S.cnt i a := by
    intro i
    rw [hxQ]; simp only [hsw]
    exact frob_eq T π hπ0 (fun a => S.bθ a ^ f) (fun a δ => S.dθ a δ) (S.cnt i)
  have hcp : ∀ i, Classicality.IsCrystallineCharacter H f (∏ a, θ a ^ S.cnt i a) (∏ a, (S.bθ a ^ f) ^ S.cnt i a)
      (∑ a, (S.cnt i a : ℤ) • S.dθ a) :=
    fun i => BlockProductCrystalline.crys_prod hL Finset.univ θ (fun a => S.bθ a ^ f) S.dθ (S.cnt i) h1 fun a _ => (hA.th a).1
  have hpd : ∀ i, ∀ h ∈ H, (p : OE E) ^ d₀ ∣ (((∏ a, θ a ^ S.cnt i a) h : (OE E)ˣ) : OE E) - 1 := by
    intro i h hh
    rw [hθQ]
    exact BlockProductCrystalline.dvd_prod _ _ _ _ fun a _ => (pow_dvd_pow _ hd).trans ((hA.th a).2 h hh).2
  have c1 : ((1 : LocalLiftingRing.OE E) : Qp p) = 1 := rfl
  refine ⟨fun i l => if l = l₀ then (if i ≤ n₀ * mC then ∏ a, θ a ^ S.cnt i a else 1) else Θo l i,
    fun i l => if l = l₀ then ∏ a, xo a ^ S.cnt i a else 1,
    ⟨fun i l => ?_, fun i l hi1 hi2 => ?_, fun i h hh => ?_, fun i hi1 hi2 => ?_⟩⟩
  · by_cases hl : l = l₀
    · rw [if_pos hl]
      split_ifs
      · exact ⟨(hcp i).1, hpd i⟩
      · exact ⟨h1.1, fun h _ => by simp⟩
    · rw [if_neg hl]
      exact ⟨(hΘo l i hl).1.1, (hΘo l i hl).2⟩
  · by_cases hl : l = l₀
    · subst hl
      rw [if_pos rfl, if_pos rfl, if_pos hi2]
      refine ⟨?_, BlockProductCrystalline.dvd_prod _ _ _ _ fun a _ => (pow_dvd_pow _ hd).trans (hxd a)⟩
      have ee : (fun δ => partialWeightSum (dr l δ) i) = ∑ a, (S.cnt i a : ℤ) • S.dθ a := by
        funext δ; rw [hsw]; simp [Finset.sum_apply]
      rw [hfr, ee]; exact hcp i
    · rw [if_neg hl, if_neg hl, c1, one_mul]
      exact ⟨(hΘo l i hl).1, by simp⟩
  · rw [if_pos rfl]
    split_ifs
    · rw [hθQ]; push_cast
      exact Finset.prod_congr rfl fun a _ => by rw [((hA.th a).2 h hh).1]
    · simp
  · rw [if_pos rfl, hfr, BlockProductCrystalline.prod_blk S (fun a => S.bθ a ^ f) i]

end
end PeriodModule
end

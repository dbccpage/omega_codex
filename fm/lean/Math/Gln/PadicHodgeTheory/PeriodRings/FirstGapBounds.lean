import Gln.PadicHodgeTheory.PeriodRings.LimitOfCoboundaries

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

theorem exists_rpow_pow_le {p : ℕ} (hp : 2 ≤ p) {w ρ : ℝ≥0} (h0 : 0 < w) (h1 : w < 1) (hρ : 0 < ρ) :
    ∃ c : ℝ≥0, 1 ≤ c ∧ ∀ t : ℕ, w ^ ((p : ℝ) ^ t / 2) ≤ c * ρ ^ t := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hρ (NNReal.rpow_lt_one h1 one_half_pos)
  have sq (t : ℕ) : t ^ 2 ≤ 2 * 2 ^ t := by
    induction t with
    | zero => simp
    | succ t ih => nlinarith [Nat.lt_two_pow_self (n := t), pow_succ 2 t]
  refine ⟨w ^ (-(N ^ 2 / 4) : ℝ), NNReal.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le
    (neg_nonpos.2 (by positivity)), fun t => le_trans ?_ (mul_le_mul_right (pow_le_pow_left' hN.le t) _)⟩
  rw [← pow_mul, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_add h0.ne']
  refine NNReal.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
  have h2 : (t : ℝ) ^ 2 ≤ 2 * p ^ t := by
    exact_mod_cast (sq t).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hp t))
  push_cast
  nlinarith [sq_nonneg ((t : ℝ) - N)]

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)
local notation "Q" => PeriodFractionField p O K

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

local notation "w" => ‖sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) ϖ‖₊

variable {η : PreTilt (AlgClosureIntegers O K) p} (h1 : sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) η = 1)
  (hη : IsPrimitiveRoot (sharp p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K) (rt 1 η)) p)

include hK h1 hη

theorem normAt_term_le_rpow_of_gap_zero {P : ℝ} (hP : Gap p 0 P) (n : ℕ) (i : ℤ) :
    nv P (term ϖ η n i) ≤ w ^ (P * (i / p ^ n) : ℝ) := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [normAt_term_of_generator hK h1 hη hP]
  refine (mul_le_of_le_one_left' (pow_le_one' (rad p R C).2.2.le _)).trans
    (NNReal.rpow_le_rpow_of_exponent_ge hK.pos_lt.1 hK.pos_lt.2.1.le
      (mul_le_mul_of_nonneg_left ?_ (by linarith [hP.1])))
  have : (i / p ^ n : ℚ) ≤ deg p E.natDegree 0 n i := le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity))
  simpa using (Rat.cast_le (K := ℝ)).2 this

theorem exists_rpow_le_gaussNorm_term : ∃ c : ℝ≥0, ∀ P, Gap p 0 P → ∀ (n : ℕ) (i : ℤ), i ≠ 0 →
    w ^ (P * (i / p ^ n) + |(i : ℝ)| / p ^ n / 2 : ℝ) ≤ c * nv P (term ϖ η n i) := by
  obtain ⟨w0, w1, -⟩ := hK.pos_lt
  have hp2 := (Fact.out : p.Prime).two_le
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  obtain ⟨c, hc1, hc⟩ := exists_rpow_pow_le hp2 w0 w1 (rad p R C).2.1
  refine ⟨c * w ^ (-(3 / 2 * (E.natDegree * p / (p - 1))) : ℝ), fun P hP n i hi => ?_⟩
  have a1 : w ^ (|(i : ℝ)| / p ^ n / 2) ≤ c * (rad p R C).1 ^ (padicValInt p i + 0 - n) := by
    obtain h | h := le_or_gt (padicValInt p i) n
    · rw [add_zero, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
      exact (NNReal.rpow_le_one w1.le (by positivity)).trans hc1
    refine le_trans (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_) (hc _)
    gcongr
    rw [le_div_iff₀ (by positivity), ← pow_add, add_zero, Nat.sub_add_cancel h.le]
    exact_mod_cast Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 (padicValInt_dvd i))
  have a2 : (deg p E.natDegree 0 n i : ℝ) ≤ i / p ^ n + E.natDegree * p / (p - 1) := by
    simp only [deg, if_neg hi]
    push_cast
    refine add_le_add_right (mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith))
      (zpow_le_one_of_nonpos₀ (by linarith) ?_)) _
    simp
  rw [normAt_term_of_generator hK h1 hη hP, if_neg hi, mul_mul_mul_comm, ← NNReal.rpow_add w0.ne', add_comm,
    NNReal.rpow_add w0.ne']
  refine mul_le_mul' a1 (NNReal.rpow_le_rpow_of_exponent_ge w0 w1.le ?_)
  have a3 : (0 : ℝ) ≤ E.natDegree * p / (p - 1) := div_nonneg (by positivity) (by linarith)
  have a4 : P < 3 / 2 := by simpa using hP.2.2
  nlinarith [mul_le_mul_of_nonneg_left a2 (zero_le_one.trans hP.1)]

theorem exists_gaussNorm_term_le : ∃ c : ℝ≥0, ∀ P, Gap p 0 P → ∀ (n m : ℕ) (i : ℤ), i < 0 → 0 < m →
    nv P (term ϖ η n i) ≤ c * nv P (term ϖ η n (p ^ m * i)) := by
  obtain ⟨c, hc⟩ := exists_rpow_le_gaussNorm_term hK h1 hη
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨c, fun P hP n m i hi hm => (normAt_term_le_rpow_of_gap_zero hK h1 hη hP n i).trans (le_trans
    (NNReal.rpow_le_rpow_of_exponent_ge hK.pos_lt.1 hK.pos_lt.2.1.le ?_) (hc P hP n _
      (mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hi.ne)))⟩
  have h2 : (2 : ℝ) ≤ p ^ m := hp.trans (le_self_pow₀ (by linarith) hm.ne')
  have h3 : (i : ℝ) / p ^ n < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.2 hi) (by positivity)
  push_cast
  rw [abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.2 hi)), neg_div,
    mul_div_assoc]
  generalize (i : ℝ) / p ^ n = s at *
  nlinarith [hP.1, mul_nonneg (sub_nonneg.2 hP.1) (mul_nonneg (sub_nonneg.2 h2) (neg_pos.2 h3).le),
    mul_nonneg (sub_nonneg.2 h2) (neg_pos.2 h3).le, mul_nonneg (sub_nonneg.2 hP.1) (neg_pos.2 h3).le]

theorem exists_gaussNorm_teichmuller_zpow_le : ∃ c : ℝ≥0, ∀ P, Gap p 0 P → ∀ (n : ℕ) (i : ℤ), 0 < i →
    nv p (tz ϖ n i) ≤ c * nv P (term ϖ η n i) := by
  obtain ⟨c, hc⟩ := exists_rpow_le_gaussNorm_term hK h1 hη
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨c, fun P hP n i hi => le_trans ?_ (hc P hP n i hi.ne')⟩
  rw [normAt_tz_eq_rpow (by linarith)]
  refine NNReal.rpow_le_rpow_of_exponent_ge hK.pos_lt.1 hK.pos_lt.2.1.le ?_
  have h3 : 0 < (i : ℝ) / p ^ n := div_pos (Int.cast_pos.2 hi) (by positivity)
  have a4 : P < 3 / 2 := by simpa using hP.2.2
  rw [abs_of_pos (Int.cast_pos.2 hi)]
  nlinarith

end PeriodRingTheory

import Gln.PadicHodgeTheory.PeriodRings.KummerTower
import Gln.PadicHodgeTheory.PeriodRings.TermDegrees

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

variable (p O K) in
def PeriodFractionField : Type := FractionRing B

instance : Field (PeriodFractionField p O K) := inferInstanceAs (Field (FractionRing B))
instance : Algebra B (PeriodFractionField p O K) := inferInstanceAs (Algebra B (FractionRing B))
instance : IsFractionRing B (PeriodFractionField p O K) := inferInstanceAs (IsFractionRing B (FractionRing B))

local notation "Q" => PeriodFractionField p O K

def tz (x : PreTilt R p) (n : ℕ) (i : ℤ) : Q :=
  algebraMap B Q (ιb p R C (teichmuller p (rt n x))) ^ i

def term (ϖ η : PreTilt R p) (n : ℕ) (i : ℤ) : Q :=
  if i = 0 then algebraMap B Q (lg p R C η) else tz ϖ n i * (tz η n i - 1)

def dX (ϖ η : PreTilt R p) (n : ℕ) (b : ℤ →₀ K0 p O K) : Q :=
  b.sum fun i x => algebraMap B Q x * term ϖ η n i

theorem exists_gaussValuation_fractionField : ∃ N : ℝ → Valuation Q ℝ≥0, ∀ P, 1 ≤ P → ∀ x : B,
    N P (algebraMap B Q x) = (exists_nrm (p := p)).choose P x := by
  have h (P : ℝ) : nonZeroDivisors B ≤ ((exists_nrm (p := p)).choose (max P 1)).supp.primeCompl :=
    fun x hx h => nonZeroDivisors.ne_zero hx
      (exists_nrm.choose_spec.2.2.2.2.2.2.1 _ (le_max_right ..) x h)
  refine ⟨fun P => Valuation.extendToLocalization _ (h P) Q, fun P hP x => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, max_eq_left hP]

def nq : ℝ → Valuation Q ℝ≥0 := exists_gaussValuation_fractionField.choose

abbrev nv (P : ℝ) (x : Q) : ℝ≥0 := nq (p := p) (O := O) (K := K) P x

theorem normAt_algebraMap {P : ℝ} (hP : 1 ≤ P) (x : B) :
    nv P (algebraMap B Q x) = (exists_nrm (p := p)).choose P x := exists_gaussValuation_fractionField.choose_spec P hP x

theorem normAt_algebraMap_anti {P P' : ℝ} (hP : 1 ≤ P) (h : P ≤ P') (x : B) :
    nv P' (algebraMap B Q x) ≤ nv P (algebraMap B Q x) := by
  rw [normAt_algebraMap hP, normAt_algebraMap (hP.trans h)]
  exact exists_nrm.choose_spec.2.2.2.2.1 P P' hP h x

theorem gaussNorm_algebraMap_le_nnnorm {P : ℝ} (hP : 1 ≤ P) (x : B) : nv P (algebraMap B Q x) ≤ ‖x‖₊ :=
  (normAt_algebraMap_anti le_rfl hP x).trans_eq (by rw [normAt_algebraMap le_rfl, exists_nrm.choose_spec.1])

theorem normAt_p_eq_rad {P : ℝ} (hP : 1 ≤ P) : nv P (p : Q) = (rad p R C).1 := by
  rw [← map_natCast (algebraMap B Q), normAt_algebraMap hP, exists_nrm.choose_spec.2.1 P hP]

theorem normAt_teichmuller {P : ℝ} (hP : 1 ≤ P) (s : PreTilt R p) :
    nv P (algebraMap B Q (ιb p R C (teichmuller p s))) = ‖sharp p R C s‖₊ ^ P := by
  rw [normAt_algebraMap hP, exists_nrm.choose_spec.2.2.1 P hP, (exists_tiltValuation p R C).choose_spec.2]

theorem normAt_teichmuller_add_mul_p {P : ℝ} (hP : 1 ≤ P) (s : PreTilt R p) (a : Ainf p R) :
    nv P (algebraMap B Q (ιb p R C (teichmuller p s + a * p))) =
      max (‖sharp p R C s‖₊ ^ P) ((rad p R C).1 * nv P (algebraMap B Q (ιb p R C a))) := by
  rw [normAt_algebraMap hP, normAt_algebraMap hP, exists_nrm.choose_spec.2.2.2.1 P hP, (exists_tiltValuation p R C).choose_spec.2]

theorem normAt_K0_eq_nnnorm {P : ℝ} (hP : 1 ≤ P) (x : K0 p O K) : nv P (algebraMap B Q x) = ‖(x : B)‖₊ := by
  obtain rfl | h0 := eq_or_ne x 0
  · simp
  obtain ⟨y, hy⟩ := isField_K0.mul_inv_cancel h0
  have h1 : (x : B) * y = 1 := congrArg Subtype.val hy
  refine (gaussNorm_algebraMap_le_nnnorm hP _).antisymm ?_
  calc ‖(x : B)‖₊ = ‖(x : B)‖₊ * nv P (algebraMap B Q (y * x)) := by
        rw [mul_comm (y : B), h1]
        simp
    _ ≤ ‖(x : B)‖₊ * (‖(y : B)‖₊ * nv P (algebraMap B Q x)) := by
        rw [map_mul, nv, map_mul]
        gcongr
        exact gaussNorm_algebraMap_le_nnnorm hP _
    _ = _ := by rw [← mul_assoc, ← nnnorm_mul, h1, nnnorm_one, one_mul]

theorem nnnorm_sharp_tiltRoot (n : ℕ) (x : PreTilt R p) :
    ‖sharp p R C (rt n x)‖₊ = ‖sharp p R C x‖₊ ^ ((p : ℝ) ^ n)⁻¹ := by
  conv_rhs => rw [← tiltRoot_pow₃ n x, map_pow, nnnorm_pow, ← Nat.cast_pow,
    NNReal.pow_rpow_inv_natCast _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem normAt_tz_eq_rpow {P : ℝ} (hP : 1 ≤ P) (x : PreTilt R p) (n : ℕ) (i : ℤ) :
    nv P (tz x n i) = ‖sharp p R C x‖₊ ^ (P * (i / p ^ n) : ℝ) := by
  have := normAt_teichmuller hP (rt n x)
  rw [tz, nv, map_zpow₀, ← nv, this, nnnorm_sharp_tiltRoot, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_mul]
  congr 1
  ring

theorem frobenius_symm_iterate (j : ℕ) (a : Ainf p R) :
    (WittVector.frobeniusEquiv p (PreTilt R p)).symm^[j] a = WittVector.map (rt j) a := by
  induction j with
  | zero => ext; simp [rt]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    simp [rt, pow_succ']

theorem normAt_Ainf_le_of_dvd {P : ℝ} (hP : 1 ≤ P) {a b : Ainf p R} (h : a ∣ b) :
    nv P (algebraMap B Q (ιb p R C b)) ≤ nv P (algebraMap B Q (ιb p R C a)) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_mul, nv, map_mul]
  exact mul_le_of_le_one_right' ((gaussNorm_algebraMap_le_nnnorm hP _).trans (norm_ιb_le c))

theorem normAt_root_kerTheta_generator {P : ℝ} (hP : 1 ≤ P) {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) (j : ℕ) :
    nv P (algebraMap B Q (ιb p R C (WittVector.map (rt j) ξ))) =
      ‖(p : C)‖₊ ^ min (P / p ^ j) (3 / 2) := by
  obtain ⟨π, hπ⟩ : ∃ π, sharp p R C π = p := exists_sharp _ (IsC.norm_p R).le
  have h' := (kerTheta_eq_span_sub hπ).symm.trans h
  have e : nv P (algebraMap B Q (ιb p R C (WittVector.map (rt j) ξ))) =
      nv P (algebraMap B Q (ιb p R C (WittVector.map (rt j) (teichmuller p π - p)))) :=
    (normAt_Ainf_le_of_dvd hP (map_dvd _ (Ideal.span_singleton_le_span_singleton.1 h'.ge))).antisymm
      (normAt_Ainf_le_of_dvd hP (map_dvd _ (Ideal.span_singleton_le_span_singleton.1 h'.le)))
  rw [e, map_sub, WittVector.map_teichmuller, map_natCast, sub_eq_add_neg, ← neg_one_mul, normAt_algebraMap hP,
    exists_nrm.choose_spec.2.2.2.1 P hP, (exists_tiltValuation p R C).choose_spec.2, nnnorm_sharp_tiltRoot, hπ, ← NNReal.rpow_mul, map_neg, map_one,
    Valuation.map_neg, map_one, mul_one, inv_mul_eq_div]
  have h0 : 0 < ‖(p : C)‖₊ := norm_p_pos p C
  have h1 : ‖(p : C)‖₊ ≤ 1 := (IsC.norm_p R).le
  exact (Antitone.map_min (fun _ _ => NNReal.rpow_le_rpow_of_exponent_ge h0 h1)).symm

theorem exists_nnnorm_K0 {x : K0 p O K} (hx : x ≠ 0) : ∃ k : ℤ, ‖(x : B)‖₊ = (rad p R C).1 ^ k := by
  obtain ⟨k, m, u, -, e⟩ := exists_unit_K0 x.2 (by simpa using hx)
  have h0 := (rad p R C).2.1
  refine ⟨m - k, NNReal.eq ?_⟩
  have := congrArg norm e
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_p_gaussCompletion, norm_ιb_unit, mul_one] at this
  rw [zpow_sub₀ h0.ne', zpow_natCast, zpow_natCast, NNReal.coe_div, NNReal.coe_pow, ← this]
  simp [h0.ne']

theorem nnnorm_sharp_sub_one {η : PreTilt R p} (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) :
    ‖sharp p R C (η - 1)‖₊ = ‖(p : C)‖₊ ^ (p / (p - 1) : ℝ) := by
  have hp : p.Prime := Fact.out
  have h1 : sharp p R C (rt 2 η) ^ p = sharp p R C (rt 1 η) := by rw [← map_pow, tiltRoot_succ_pow₂]
  have h2 : IsPrimitiveRoot (sharp p R C (rt 2 η)) (p ^ (1 + 1)) := by
    rw [← orderOf_eq_prime_pow (x := sharp p R C (rt 2 η)) (by simpa [h1] using hη.ne_one hp.one_lt)
      (by rw [pow_succ', pow_mul, h1, pow_one, hη.pow_eq_one])]
    exact IsPrimitiveRoot.orderOf _
  have h3 := norm_one_sub_pow h2
  have hp0 := norm_p_pos p C
  have hp1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have h4 : ‖(p : C)‖ < ‖1 - sharp p R C (rt 2 η)‖ := by
    by_contra! h
    have : 1 < p ^ 1 * (p - 1) := by
      have := hp.two_le
      rw [pow_one]
      nlinarith [show 1 ≤ p - 1 by omega]
    exact ((pow_le_pow_left₀ (norm_nonneg _) h _).trans_lt (pow_lt_self_of_lt_one₀ hp0 hp1 this)).ne h3
  have h5 : ‖sharp p R C (rt 2 (η - 1))‖ = ‖1 - sharp p R C (rt 2 η)‖ := by
    have := lt_of_le_of_lt (b := ‖(p : C)‖) (norm_sharp_add_sub' (rt 2 (η - 1)) 1) h4
    rw [map_one, show rt 2 (η - 1) + 1 = rt 2 η by simp] at this
    rw [← max_eq_left this.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
      ← norm_neg]
    congr 1
    ring
  have h6 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne_one)
  apply NNReal.eq
  rw [← tiltRoot_pow₃ 2 (η - 1), map_pow, NNReal.coe_rpow, coe_nnnorm, coe_nnnorm, norm_pow, h5, ← h3,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast [hp.one_le]
  field_simp

theorem normAt_teichmuller_pow_sub_one {η : PreTilt R p} (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {l : ℕ}
    {P : ℝ} (hP : Gap p l P) (n k : ℕ) :
    nv P (tz η (n + l + 1) 1 ^ p ^ k - 1) = (rad p R C).1 ^ (k - (n + 1)) *
      ‖(p : C)‖₊ ^ (P * (p / (p - 1)) * p ^ min k (n + 1) / p ^ (n + l + 1) : ℝ) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp' : (0 : ℝ) < p - 1 := sub_pos.2 hp
  have h0 : 0 < ‖(p : C)‖₊ := norm_p_pos p C
  have h1 : ‖(p : C)‖₊ < 1 := IsC.norm_p R
  have hP0 : 0 < P := one_pos.trans_le hP.1
  have hlt {a b : ℝ} : a < b → ‖(p : C)‖₊ ^ b < ‖(p : C)‖₊ ^ a :=
    NNReal.rpow_lt_rpow_of_exponent_gt h0 h1
  have hl : (0 : ℝ) < p ^ l := by positivity
  have e : nv P (tz η (n + l + 1) 1 - 1) =
      ‖(p : C)‖₊ ^ (P * (p / (p - 1)) / p ^ (n + l + 1) : ℝ) := by
    obtain ⟨c, hc⟩ := exists_eq_teichmuller_add (teichmuller p (rt (n + l + 1) η) - 1)
    have h2 := normAt_teichmuller_add_mul_p hP.1 (rt (n + l + 1) (η - 1)) c
    rw [nnnorm_sharp_tiltRoot, nnnorm_sharp_sub_one hη,
      ← NNReal.rpow_mul, ← NNReal.rpow_mul, max_eq_left, mul_comm c] at h2
    · rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
        teichmuller_coeff_zero] at hc
      rw [map_sub, map_one, ← hc] at h2
      convert h2 using 2
      · simp [tz]
      · ring
    · refine (mul_le_of_le_one_right' ((gaussNorm_algebraMap_le_nnnorm hP.1 _).trans (norm_ιb_le c))).trans (hlt ?_).le
      have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ hp.le
      have h3 : P < 3 / 2 * p ^ l * (p ^ n * (p - 1)) :=
        hP.2.2.trans_le (le_mul_of_one_le_right (by positivity) (by nlinarith))
      field_simp
      linear_combination 2 * p * h3
  have hc : ((p - 1 : ℕ) : ℝ) = p - 1 := Nat.cast_pred (Fact.out : p.Prime).pos
  have := val_pow_pow_sub_one (p := p) (nq P) (y := tz η (n + l + 1) 1) (m := n)
    ((normAt_p_eq_rad hP.1).trans_lt (rad p R C).2.2) (e.trans_lt (NNReal.rpow_lt_one h1 (by positivity))) ?_ ?_ k
  · rw [nv, this, ← nv, ← nv, normAt_p_eq_rad hP.1, e, ← NNReal.rpow_mul_natCast]
    congr 2
    push_cast
    ring
  all_goals
    rw [← nv, ← nv, normAt_p_eq_rad hP.1, e, ← NNReal.rpow_mul_natCast]
    refine hlt ?_
    push_cast [hc]
    field_simp
  · linear_combination 2 * p * p ^ n * hP.2.2
  · linear_combination 2 * p * p ^ n * hP.2.1

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

theorem IsKummer.nnnorm_ne_zero (hK : IsKummer U ϖ E) : ‖sharp p R C ϖ‖₊ ≠ 0 := 
  nnnorm_ne_zero_iff.2 hK.sharp_ne_zero

theorem normAt_term_of_generator (hK : IsKummer U ϖ E) {η : PreTilt R p} (h1 : sharp p R C η = 1)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {l : ℕ} {P : ℝ} (hP : Gap p l P) (n : ℕ) (i : ℤ) :
    nv P (term ϖ η n i) = HMul.hMul
      ((rad p R C).1 ^ (if i = 0 then l else padicValInt p i + l - n : ℕ))
      (‖sharp p R C ϖ‖₊ ^ (P * (deg p E.natDegree l n i : ℝ) : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := NeZero.ne _
  have hw : ‖(p : C)‖₊ = ‖sharp p R C ϖ‖₊ ^ (E.natDegree : ℝ) := NNReal.eq (by simp [hK.norm])
  have hw0 := hK.nnnorm_ne_zero
  have h1 : ‖(p : C)‖₊ < 1 := IsC.norm_p R
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' := sub_pos.2 hp
  have hP0 := one_pos.trans_le hP.1
  have ht (n j : ℕ) : tz η (n + j) 1 ^ p ^ j = tz η n 1 := by
    simp only [tz, zpow_one, ← map_pow]
    rw [show rt (n + j) (η ^ p ^ j) = rt n (rt j η ^ p ^ j) by simp [rt, pow_add], tiltRoot_pow₃]
  have hρ := (rad p R C).2
  rw [term, deg]
  split_ifs with h
  · have h2 (j : ℕ) : nv P (algebraMap B Q (((pB p _ _ ^ j)⁻¹ : (B)ˣ) *
        (ιb p R C (teichmuller p η) ^ p ^ j - 1))) = (rad p R C).1 ^ l *
          ‖(p : C)‖₊ ^ (P * (p / (p - 1)) / p ^ l : ℝ) := by
      have := normAt_teichmuller_pow_sub_one hη hP 0 (l + 1 + j)
      rw [pow_add, pow_mul, add_assoc 0, ht 0, min_eq_right (by omega),
        show l + 1 + j - (0 + 1) = j + l by omega] at this
      have h3 : nv P (algebraMap B Q ((pB p _ _ ^ j)⁻¹ : (B)ˣ)) * (rad p R C).1 ^ j = 1 := by
        rw [← normAt_p_eq_rad hP.1, ← map_pow, ← map_natCast (algebraMap B Q), ← map_pow, ← map_mul, ← map_mul,
          ← coe_pB_eq_p, ← Units.val_pow_eq_pow_val, Units.inv_mul, map_one, map_one]
      rw [map_mul, nv, map_mul, ← nv, ← nv, map_sub, map_pow, map_one]
      convert congrArg (nv P (algebraMap B Q ((pB p _ _ ^ j)⁻¹ : (B)ˣ)) * ·) this using 1
      · simp [tz, rt]
      · rw [pow_add, ← mul_assoc, ← mul_assoc, h3, one_mul]
        congr 2
        field_simp
        ring
    have h3 : 0 < (rad p R C).1 ^ l * ‖(p : C)‖₊ ^ (P * (p / (p - 1)) / p ^ l : ℝ) :=
      mul_pos (pow_pos hρ.1 _) (NNReal.rpow_pos (norm_p_pos p C))
    have h4 : ‖sharp p R C (η - 1)‖ < 1 := by
      rw [← coe_nnnorm, nnnorm_sharp_sub_one hη]
      exact NNReal.rpow_lt_one h1 (by positivity)
    obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.1 (tendsto_teichmullerLog h4)) _ (NNReal.coe_pos.2 h3)
    have h5 := hj j le_rfl
    rw [dist_comm, dist_eq_norm] at h5
    rw [nv, (nq P).map_eq_of_sub_lt (by
      rw [← map_sub, ← nv, ← nv, h2 j]
      exact (gaussNorm_algebraMap_le_nnnorm hP.1 _).trans_lt h5), ← nv, h2, hw, ← NNReal.rpow_mul]
    congr 2
    push_cast [h]
    simp
    ring
  · obtain ⟨u, hu⟩ := padicValInt_dvd (p := p) i
    have hu' : ¬ (p : ℤ) ∣ u := fun ⟨c, hc⟩ => by
      have := (padicValInt_dvd_iff (p := p) (padicValInt p i + 1) i).1 ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← hu]⟩
      omega
    set v := padicValInt p i
    have h2 := normAt_teichmuller_pow_sub_one hη hP n (l + 1 + v)
    have h3 : tz η n i = (tz η (n + l + 1) 1 ^ p ^ (l + 1 + v)) ^ u := by
      rw [pow_add, pow_mul, add_assoc, ht, hu, tz, tz, zpow_one, ← zpow_natCast, ← _root_.zpow_mul]
      simp
    rw [nv, map_mul, h3, val_zpow_sub_one (p := p) _ ((normAt_p_eq_rad hP.1).trans_lt hρ.2) ?_ hu', ← nv, ← nv, h2,
      normAt_tz_eq_rpow hP.1, hw, ← NNReal.rpow_mul, mul_left_comm, ← NNReal.rpow_add hw0]
    · congr 2
      · omega
      · rw [show min (v - n : ℤ) (-l) = (min (l + 1 + v) (n + 1) : ℕ) - (n + l + 1 : ℕ) by omega,
          zpow_sub₀ (NeZero.ne (p : ℚ)), zpow_natCast, zpow_natCast]
        push_cast
        ring
    · rw [← nv, h2]
      exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one' hρ.2.le _) zero_le
        (NNReal.rpow_lt_one h1 (by positivity))

theorem normAt_dX_single_le_of_irrational (hK : IsKummer U ϖ E) {η : PreTilt R p} (h1 : sharp p R C η = 1)
    (hη : IsPrimitiveRoot (sharp p R C (rt 1 η)) p) {l n : ℕ} (hn : l ≤ n) {P : ℝ} (hP : Gap p l P)
    (hi : Irrational P) (b : ℤ →₀ K0 p O K) (i : ℤ) :
    nv P (dX ϖ η n (Finsupp.single i (b i))) ≤ nv P (dX ϖ η n b) := by
  obtain h | h := eq_or_ne (b i) 0
  · simp [dX, h]
  rw [dX, Finsupp.sum_single_index (by simp)]
  refine val_le_sum (nq P) (f := fun i => algebraMap B Q (b i) * term ϖ η n i) (fun i hi' j hj e => ?_)
    (Finsupp.mem_support_iff.2 h)
  obtain ⟨a, ha⟩ := exists_nnnorm_K0 (Finsupp.mem_support_iff.1 hi')
  obtain ⟨c, hc⟩ := exists_nnnorm_K0 (Finsupp.mem_support_iff.1 hj)
  have hw : (rad p R C).1 = ‖sharp p R C ϖ‖₊ ^ (E.natDegree * (3 / 2) : ℝ) := by
    rw [NNReal.rpow_mul]
    exact congrArg (· ^ (3 / 2 : ℝ)) (NNReal.eq (by simp [hK.norm]))
  have h0 := hK.nnnorm_ne_zero
  have h0' : ‖sharp p R C ϖ‖₊ ≠ 1 := fun h => (rad p R C).2.2.ne (by simp [hw, h])
  simp only [map_mul] at e
  rw [← nv, ← nv, ← nv, ← nv, normAt_K0_eq_nnnorm hP.1, normAt_K0_eq_nnnorm hP.1, normAt_term_of_generator hK h1 hη hP, normAt_term_of_generator hK h1 hη hP, ha, hc,
    hw] at e
  simp only [← NNReal.rpow_intCast, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_add h0] at e
  refine deg_injective (p := p) (e := E.natDegree) l n hn (by_contra fun hne => ?_)
  have e' := (Real.rpow_right_inj (NNReal.coe_pos.2 h0.bot_lt) (by exact_mod_cast h0')).1
    (by simpa only [NNReal.coe_rpow] using congrArg NNReal.toReal e)
  generalize (if i = 0 then l else padicValInt p i + l - n : ℕ) = x at e'
  generalize (if j = 0 then l else padicValInt p j + l - n : ℕ) = y at e'
  refine hi.mul_ratCast (sub_ne_zero.2 hne) ⟨E.natDegree * (3 / 2) * (c + y - a - x), ?_⟩
  push_cast
  linear_combination -e'

def DD (ϖ : PreTilt R p) (E : Polynomial (Ainf p R)) (m r : ℕ) : B :=
  ιb p R C (∏ j ∈ Finset.range r, 
    (WittVector.frobeniusEquiv p (PreTilt R p)).symm^[j] (E.eval (teichmuller p ϖ))) ^ m

def Cong (ϖ : PreTilt R p) (D : B) (r Λ : ℕ) (ε : ℝ) (c x : Q) : Prop :=
  ∃ z y : B, ‖y‖ ≤ ε ∧ tz ϖ r Λ * (x - c) = algebraMap B Q (D * z + y)

def SupportInDegreeWindow (e m r n L : ℕ) (b : ℤ →₀ K0 p O K) : Prop := ∀ i ∈ b.support,
  -(L / p ^ r : ℚ) ≤ deg p e r n i ∧
    deg p e r n i < m * e * (∑ j ∈ Finset.range r, (p : ℚ)⁻¹ ^ j) - L / p ^ r

include hK

end PeriodRingTheory

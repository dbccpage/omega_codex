import Gln.PadicHodgeTheory.PeriodRings.MapToDeRhamRing
import Gln.PadicHodgeTheory.PeriodRings.Tilt

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "B" => BB p R C

section
variable {p} {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

omit [NormOneClass A] in
theorem norm_sub_le_max' (x y : A) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [← sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_one_add_pow_sub {x : A} (h : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(1 + x) ^ n - 1 - n * x‖ ≤ ‖x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (1 + x) ^ (n + 1) - 1 - (n + 1 : ℕ) * x =
      (1 + x) * ((1 + x) ^ n - 1 - n * x) + n * x ^ 2 by push_cast; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le_of_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le norm_one.le h)) ih).trans_eq (one_mul _)
    · exact (norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one A n)
        (norm_pow_le x 2)).trans_eq (one_mul _)

theorem exists_norm_pow_sub_le (hp0 : 0 < ‖(p : A)‖) (hp : ‖(p : A)‖ < 1) {r : ℝ} (h : r < 1) :
    ∃ c, ∀ y : A, ‖y - 1‖ ≤ r → ∀ n, ‖y ^ p ^ n - 1‖ ≤ c * ‖(p : A)‖ ^ n := by
  have hr := max_lt hp h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp0 hr
  refine ⟨(‖(p : A)‖ ^ m)⁻¹, fun y hy n => ?_⟩
  have step : ∀ (n : ℕ) (r : ℝ), ‖(p : A)‖ ≤ r → ‖y ^ p ^ n - 1‖ ≤ r → r ≤ 1 →
      ‖y ^ p ^ (n + 1) - 1‖ ≤ ‖y ^ p ^ n - 1‖ * r := fun n r h1 h2 h3 => by
    have := norm_one_add_pow_sub (h2.trans h3) p
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at this
    rw [← sub_add_cancel (y ^ p ^ (n + 1) - 1) (p * (y ^ p ^ n - 1))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this.trans ?_) ?_)
    · exact (sq _).trans_le <| mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    · exact (norm_mul_le_of_le h1 le_rfl).trans_eq (mul_comm _ _)
  have geo : ∀ (m : ℕ) (r : ℝ), ‖(p : A)‖ ≤ r → ‖y ^ p ^ m - 1‖ ≤ r → r ≤ 1 → ∀ n,
      ‖y ^ p ^ (m + n) - 1‖ ≤ r * r ^ n := fun m r h1 h2 h3 n => by
    have h0 := hp0.le.trans h1
    induction n with
    | zero => simpa using h2
    | succ n ih =>
      refine (step _ r h1 (ih.trans (mul_le_of_le_one_right h0 (pow_le_one₀ h0 h3))) h3).trans ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih h0
  have h1 := geo 0 _ (le_max_left _ _) (by simp [hy]) hr.le
  have le : ∀ n, ‖y ^ p ^ n - 1‖ ≤ max ‖(p : A)‖ r ^ n := fun n => by
    simpa using (h1 n).trans (mul_le_of_le_one_left (by positivity) hr.le)
  obtain hn | hn := le_total n m
  · refine (le n).trans ((pow_le_one₀ (by positivity) hr.le).trans ?_)
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact pow_le_pow_of_le_one hp0.le hp.le hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add ‖(p : A)‖, inv_mul_cancel_left₀ (by positivity)]
    exact (geo m _ le_rfl ((le m).trans hm.le) hp.le k).trans
      (mul_le_of_le_one_left (by positivity) hp.le)

end

def lg (η : PreTilt R p) : B :=
  limUnder atTop fun n : ℕ =>
    ((pB p _ _ ^ n)⁻¹ : (B)ˣ) * (ιb p R C (teichmuller p η) ^ p ^ n - 1)

variable {p R C}

omit [Fact (¬ IsUnit (p : R))] in
theorem cc_teich (x : R) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x

theorem norm_teichmuller_sub_one {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) :
    ‖ιb p R C (teichmuller p η) - 1‖ < 1 := by
  obtain ⟨s, a, e⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul (teichmuller p η - 1)
  have hs : η - 1 = s := by
    simpa [-constantCoeff_apply, cc_teich] using congrArg constantCoeff e
  rw [← map_one (ιb p R C), ← map_sub, e, norm_ιb_add_mul, ← hs]
  exact max_lt h ((mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le a)).trans_lt norm_p_tiltCompletion_lt_one)

theorem norm_inv_p_pow_mul (n : ℕ) (x : B) :
    ‖((pB p _ _ ^ n)⁻¹ : (B)ˣ) * x‖ = ‖x‖ / ‖(p : B)‖ ^ n := by
  rw [eq_div_iff (pow_pos norm_p_tiltCompletion_pos n).ne', ← norm_pow, ← norm_mul, mul_right_comm]
  exact congrArg norm ((congrArg (· * x) (pB p _ _ ^ n).inv_mul).trans (one_mul x))

theorem tendsto_teichmuller_pow {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) :
    Tendsto (fun n : ℕ => ιb p R C (teichmuller p η) ^ p ^ n - 1) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_norm_pow_sub_le (A := B) norm_p_tiltCompletion_pos norm_p_tiltCompletion_lt_one
    (norm_teichmuller_sub_one h)
  refine squeeze_zero_norm (hc _ le_rfl) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : B)) norm_p_tiltCompletion_lt_one).const_mul c

theorem tendsto_teichmullerLog {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) : Tendsto
    (fun n : ℕ => ((pB p _ _ ^ n)⁻¹ : (B)ˣ) * (ιb p R C (teichmuller p η) ^ p ^ n - 1)) atTop
      (𝓝 (lg p R C η)) := by
  obtain ⟨c, hc⟩ := exists_norm_pow_sub_le (A := B) norm_p_tiltCompletion_pos norm_p_tiltCompletion_lt_one
    (norm_teichmuller_sub_one h)
  replace hc := hc _ le_rfl
  have h0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  refine (cauchySeq_of_le_geometric ‖(p : B)‖ (c ^ 2 / ‖(p : B)‖) norm_p_tiltCompletion_lt_one fun n => ?_).tendsto_limUnder
  set y := ιb p R C (teichmuller p η)
  have h1 : ‖y ^ p ^ n - 1‖ ≤ 1 := (norm_sub_le_max' _ _).trans
    (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ιb_le _)) norm_one.le)
  have h2 := norm_one_add_pow_sub h1 p
  rw [add_sub_cancel, ← pow_mul, ← pow_succ] at h2
  have e : (((pB p _ _ ^ n)⁻¹ : (B)ˣ) : B) = ((pB p _ _ ^ (n + 1))⁻¹ : (B)ˣ) * p := by
    rw [pow_succ', mul_inv_rev, Units.val_mul, mul_assoc, ← coe_pB_eq_p, Units.inv_mul, mul_one]
  rw [dist_comm, dist_eq_norm, e, mul_assoc, ← mul_sub, norm_inv_p_pow_mul,
    div_le_iff₀ (by positivity)]
  refine h2.trans ((pow_le_pow_left₀ (norm_nonneg _) (hc n) 2).trans_eq ?_)
  field_simp
  ring

theorem map_inv_p_pow {f : B →+* B} (n : ℕ) :
    f ((pB p _ _ ^ n)⁻¹ : (B)ˣ) = ((pB p _ _ ^ n)⁻¹ : (B)ˣ) :=
  Units.eq_inv_of_mul_eq_one_right <| by
    rw [Units.val_pow_eq_pow_val, coe_pB_eq_p, ← map_natCast f, ← map_pow, ← map_mul, ← map_one f]
    exact congrArg f (pB p _ _ ^ n).inv_mul

theorem eigenvector_teichmullerLog {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) : Eig 1 1 (lg p R C η) := by
  refine tendsto_nhds_unique ((continuous_fr.tendsto _).comp (tendsto_teichmullerLog h))
    ((((tendsto_teichmullerLog h).comp (tendsto_add_atTop_nat 1)).const_mul _).congr fun n => ?_)
  have := fr_iterate_teich (hv := (exists_tiltValuation p R C).choose_spec.1) (ρ := rad p R C) 1 η
  simp only [Function.iterate_one, pow_one, map_pow] at this
  simp only [Function.comp_apply, map_mul, map_inv_p_pow, map_sub, map_pow, map_one, this, zpow_one,
    ← pow_mul, pow_succ', mul_inv_rev, Units.val_mul, mul_comm (_ : B) ((pB p _ _)⁻¹ : (B)ˣ),
    ← mul_assoc, Units.inv_mul, one_mul]

theorem teichmullerLog_mul {η η' : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1)
    (h' : ‖sharp p R C (η' - 1)‖ < 1) : lg p R C (η * η') = lg p R C η + lg p R C η' := by
  have h'' : ‖sharp p R C (η * η' - 1)‖ < 1 := by
    rw [show η * η' - 1 = η * (η' - 1) + (η - 1) by ring]
    refine (norm_sharp_add_le _ _).trans_lt (max_lt ?_ h)
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sharp_le _)).trans_lt h'
  have := ((tendsto_teichmullerLog h).add (tendsto_teichmullerLog h')).add
    ((tendsto_teichmullerLog h).mul (tendsto_teichmuller_pow h'))
  rw [mul_zero, add_zero] at this
  refine tendsto_nhds_unique (tendsto_teichmullerLog h'') (this.congr fun n => ?_)
  simp only [map_mul, mul_pow]
  ring

theorem norm_sharp_sub_one {η : PreTilt R p} (h : sharp p R C η = 1) :
    ‖sharp p R C (η - 1)‖ < 1 := by
  have := norm_theta_sub_sharp (C := C) (teichmuller p η - 1)
  rw [← constantCoeff_apply, map_sub, map_sub, map_one, map_one, constantCoeff_apply,
    teichmuller_coeff_zero, show theta p R C (teichmuller p η) = 1 from h, sub_self, zero_sub,
    norm_neg] at this
  exact this.trans_lt (IsC.norm_p R)

theorem isLog_teichmullerLog {η : PreTilt R p} (h : sharp p R C η = 1) :
    IsLog p R (iota p R (teichmuller p η)) (jB p R C (lg p R C η)) := by
  have h1 := norm_sharp_sub_one h
  obtain ⟨l, -, hl⟩ := exists_log_teichmuller C h
  convert hl
  refine sub_eq_zero.1 (eq_zero_of_mem_lat C fun m => ?_)
  set x := fun n => ιb p R C (teichmuller p η) ^ p ^ n - 1
  have lim : Tendsto (fun n => ((pB p _ _ ^ n)⁻¹ : (B)ˣ) * logSum (padicToTiltCompletion p R C) (m + 1) (x n)) atTop
      (𝓝 (lg p R C η)) := by
    have := tendsto_finsetSum (Finset.range (m + 1)) fun i _ => (((tendsto_teichmuller_pow h1).pow
      i).mul (tendsto_teichmullerLog h1)).const_mul (padicToTiltCompletion p R C ((-1) ^ i / (i + 1)))
    convert this using 2 with n
    · rw [logSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [Finset.sum_range_succ']
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 lim) _
    (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (m + m))).exists
  rw [dist_comm, dist_eq_norm] at hn
  have h2 : jB p R C (logSum (padicToTiltCompletion p R C) (m + 1) (x n)) - p ^ n * l ∈ fil p R m := by
    have hq : (jB p R C).comp (padicToTiltCompletion p R C) = qp p R :=
      RingHom.ext (exists_padicToTiltCompletion p R C).choose_spec.2.1
    have := neg_mem (fil_anti (show m ≤ m + 1 + 1 by omega) (isLog_iff.1 (hl.pow C (p ^ n)) (m + 1)))
    simpa [map_logSum, hq, x, toDeRham_apply_Ainf] using this
  have h3 : jB p R C ((pB p _ _ ^ n)⁻¹ : (B)ˣ) * p ^ n = 1 := by
    rw [← map_natCast (jB p R C), ← map_pow, ← map_mul, ← map_one (jB p R C)]
    exact congrArg _ (pB p _ _ ^ n).inv_mul
  obtain ⟨a, ha⟩ := toDeRham_mem_lat_of_norm_le m hn.le
  refine ⟨a, ?_⟩
  convert add_mem ha (Ideal.mul_mem_left _ (jB p R C ((pB p _ _ ^ n)⁻¹ : (B)ˣ)) h2) using 1
  rw [map_sub, map_mul]
  linear_combination l * h3

variable (p R C) in
theorem exists_cyclotomicPeriod_associated : ∃ (t : B) (ε : PreTilt R p) (ξ : Ainf p R), t = lg p R C (ε ^ p) ∧
    IsPrimitiveRoot (sharp p R C ε) p ∧ IsCyclotomicPeriod₃ p R (jB p R C t) ∧
    fil p R 1 = Ideal.span {jB p R C t} ∧ Eig 1 1 t ∧ kerTheta p R = Ideal.span {ξ} ∧
    teichmuller p ε ^ p - 1 = ξ * (teichmuller p ε - 1) ∧
    Associated t (ιb p R C (teichmuller p ε ^ p - 1)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ε, t, hε, hprim, h1, ht, hfil⟩ := exists_eps (p := p) (R := R) C
  have h0 := (teichmuller_mem_fil C).1 ht.mem_fil
  have hj : jB p R C (lg p R C (ε 0)) = t := (isLog_teichmullerLog h0).unique ht
  have hT : IsCyclotomicPeriod₃ p R t := ⟨_, h1, ht⟩
  have hlt := norm_sharp_sub_one h0
  have hker := kerTheta_eq_span_geom (ε := ε (1 + 1)) C (hprim 2)
  rw [hε] at hker
  refine ⟨_, ε 1, _, congrArg _ (hε 0).symm, by simpa using hprim 1, hj ▸ hT, hj ▸ hfil,
    eigenvector_teichmullerLog hlt, hker, (geom_sum_mul _ _).symm, ?_⟩
  rw [← map_pow, hε]
  have ass : ∀ n, Associated (ιb p R C (teichmuller p (ε 0)) ^ p ^ n - 1)
      (ιb p R C (teichmuller p (ε 0) - 1)) := fun n => by
    induction n with
    | zero => simp [Associated.refl]
    | succ n ih =>
      refine .trans ?_ ih
      rw [pow_succ, pow_mul, ← geom_sum_mul]
      refine associated_unit_mul_left _ _ ?_
      have := (isUnit_fr_xi (C := C) hker).map (fr ^ n : B →+* B)
      simp only [← fr_ιB, map_sum, map_pow, RingHom.coe_pow, ← Function.iterate_succ_apply,
        fr_iterate_teich] at this
      simpa only [← map_pow, pow_succ', pow_mul, hε 0] using this
  have h2 : lg p R C (ε 0) ≠ 0 := fun e => hT.ne_zero C (by rw [← hj, e, map_zero])
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 (tendsto_teichmullerLog hlt)) _ (norm_pos_iff.2 h2)).exists
  refine .trans ?_ ((associated_unit_mul_left _ _ (pB p _ _ ^ n)⁻¹.isUnit).trans (ass n))
  generalize hs : ((pB p _ _ ^ n)⁻¹ : (B)ˣ) * (ιb p R C (teichmuller p (ε 0)) ^ p ^ n - 1) = s
    at hn
  obtain ⟨w, hw⟩ : s ∣ lg p R C (ε 0) := (isClosed_dvd s).mem_of_tendsto (tendsto_teichmullerLog hlt)
    (.of_forall fun k => hs ▸ ((associated_unit_mul_left _ _ (Units.isUnit _)).trans
      ((ass n).trans (ass k).symm)).dvd.mul_left _)
  rw [dist_eq_norm] at hn
  have hs : ‖s‖ = ‖lg p R C (ε 0)‖ := by
    rw [← norm_neg (lg p R C (ε 0))]
    exact IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (lt_max_of_lt_right (by rwa [← sub_eq_add_neg, norm_neg]))
  rw [← hs, hw, ← mul_one_sub, norm_mul] at hn
  rw [hw]
  refine associated_mul_unit_left _ _ ?_
  simpa using (Units.oneSub _ (lt_of_mul_lt_mul_left (hn.trans_eq (mul_one _).symm) (norm_nonneg _))).isUnit

variable (p R C) in
def tB : B := (exists_cyclotomicPeriod_associated p R C).choose

theorem theta_fr_ιb (i : ℕ) (a : Ainf p R) : thetaP p R C (jB p R C (fr^[i] (ιb p R C a))) =
    theta p R C (frobenius^[i] a) := by
  rw [← Function.Semiconj.iterate_right (fun x => (fr_ιB x).symm) i, toDeRham_apply_Ainf, thetaP_iota]

theorem exists_eq_mu_mul {ν ξ μ : Ainf p R} (hξ : kerTheta p R = Ideal.span {ξ}) (hμ : μ = ξ * ν)
    (hν : frobenius ν = μ) (h0 : μ.coeff 0 ≠ 0) {a : Ainf p R}
    (ha : ∀ i, theta p R C (frobenius^[i] a) = 0) : ∃ b a', a = μ * b + a' * p := by
  have key : ∀ n (a : Ainf p R), (∀ i < n, theta p R C (frobenius^[i] a) = 0) →
      frobenius^[n] μ ∣ frobenius^[n] a * μ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a ha
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 (hξ ▸ mem_kerTheta.2 (ha 0 n.succ_pos))
      have := ih (frobenius a) fun i hi => by
        have := ha (i + 1) (by omega)
        rw [iterate_map_mul, map_mul] at this
        refine (mul_eq_zero.1 this).resolve_left (IsUnit.ne_zero ?_)
        rw [Function.iterate_succ_apply, ← theta_fr_ιb, ← RingHom.coe_pow]
        exact (((isUnit_fr_xi hξ).map _).map _).map _
      rw [iterate_map_mul, mul_assoc]
      nth_rw 1 [hμ]
      rw [iterate_map_mul, Function.iterate_succ_apply _ _ ν, hν]
      exact mul_dvd_mul_left _ this
  have hm : 0 < ‖sharp p R C (μ.coeff 0)‖ := norm_pos_iff.2 (sharp_eq_zero.not.2 h0)
  obtain ⟨c, hc⟩ : μ.coeff 0 ∣ a.coeff 0 := by
    refine dvd_of_norm_sharp_le (C := C) (not_lt.1 fun h => ?_)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖sharp p R C (μ.coeff 0)‖⁻¹ ((one_lt_div hm).2 h)
    obtain ⟨b, hb⟩ := key n a fun i _ => ha i
    have := congrArg (fun x : Ainf p R => ‖sharp p R C (x.coeff 0)‖) hb
    simp only [mul_coeff_zero, iterate_frobenius_coeff, map_mul, map_pow, norm_mul, norm_pow] at this
    have h1 := hn.trans_le (pow_le_pow_right₀ ((one_lt_div hm).2 h).le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
    rw [div_pow, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ hm, mul_comm, this] at h1
    exact h1.not_ge (mul_le_of_le_one_right (by positivity) (norm_sharp_le _))
  obtain ⟨a', h⟩ : ∃ a', a' * p = a - μ * teichmuller p c := by
    rw [← Ideal.mem_span_singleton', mem_span_p_iff_coeff_zero_eq_zero, ← constantCoeff_apply,
      map_sub, map_mul]
    simp [hc]
  exact ⟨_, a', by rw [h, add_sub_cancel]⟩

theorem exists_teichmuller_mul_add {m : PreTilt R p} {k : ℕ} {b : Ainf p R} {y : B}
    (e : p ^ k * y = ιb p R C b) (hy : ‖y‖ ≤ ‖sharp p R C m‖) :
    ∃ g a, y = ιb p R C (teichmuller p m) * g + ιb p R C a ∧ ‖sharp p R C m‖ * ‖g‖ ≤ ‖y‖ := by
  induction k generalizing b y with
  | zero => exact ⟨0, b, by simpa using e, by simp⟩
  | succ k ih =>
    obtain ⟨s, b, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul b
    have h0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
    have hn := congrArg norm e
    rw [norm_ιb_add_mul, norm_mul, norm_pow] at hn
    obtain ⟨c, rfl⟩ : m ∣ s := dvd_of_norm_sharp_le (C := C) ((le_max_left _ _).trans (hn.ge.trans
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0.le norm_p_tiltCompletion_lt_one.le)).trans hy)))
    have hu : ∀ n, (p : B) ^ n * ((pB p _ _ ^ n)⁻¹ : (B)ˣ) = 1 := fun n => (pB p _ _ ^ n).mul_inv
    have h1 : ‖((pB p _ _ ^ k)⁻¹ : (B)ˣ) * ιb p R C b‖ ≤ ‖y‖ := by
      rw [norm_inv_p_pow_mul, div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left ((le_max_right _ _).trans (hn.ge.trans_eq ?_)) h0
      ring
    obtain ⟨g, a, h2, h3⟩ := ih (b := b) (by rw [← mul_assoc, hu, one_mul]) (h1.trans hy)
    refine ⟨g + ((pB p _ _ ^ (k + 1))⁻¹ : (B)ˣ) * ιb p R C (teichmuller p c), a, ?_, ?_⟩
    · refine mul_left_cancel₀ (pow_ne_zero (k + 1) (norm_pos_iff.1 h0)) ?_
      simp only [e, map_add, map_mul, map_natCast]
      linear_combination (p : B) ^ (k + 1) * h2 - p * ιb p R C b * hu k -
        ιb p R C (teichmuller p m) * ιb p R C (teichmuller p c) * hu (k + 1)
    · refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _)
        (norm_nonneg _)).trans ?_
      rw [mul_max_of_nonneg _ _ (norm_nonneg _), norm_inv_p_pow_mul, norm_ιb_teichmuller,
        ← mul_div_assoc, ← norm_mul, ← map_mul]
      refine max_le (h3.trans h1) ((div_le_iff₀ (by positivity)).2 ?_)
      exact (le_max_left _ _).trans (hn.ge.trans_eq (mul_comm _ _))

theorem exists_eq_mul_add {μ : B} {m : PreTilt R p}
    (h : ‖μ - ιb p R C (teichmuller p m)‖ < ‖sharp p R C m‖) {x : B} (hx : ‖x‖ ≤ ‖sharp p R C m‖) :
    ∃ a, μ ∣ x - ιb p R C a := by
  set r := ‖sharp p R C m‖
  have hr : 0 < r := (norm_nonneg _).trans_lt h
  obtain ⟨κ, hκ, h1⟩ := exists_between ((div_lt_one hr).2 h)
  have hκ0 : 0 < κ := (by positivity : (0 : ℝ) ≤ _).trans_lt hκ
  have h0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have step : ∀ n (x : B), ‖x‖ ≤ r → ∃ g a, ‖x - μ * g - ιb p R C a‖ ≤ κ ^ n * r := fun n x hx => by
    induction n with
    | zero => exact ⟨0, 0, by simpa⟩
    | succ n ih =>
      obtain ⟨g, a, ih⟩ := ih
      obtain ⟨k, b, y, e, hy⟩ := exists_near (x - μ * g - ιb p R C a)
        (show 0 < κ ^ (n + 1) * r by positivity)
      have hle : κ ^ (n + 1) * r ≤ κ ^ n * r := by gcongr ?_ * _; exact pow_le_pow_of_le_one hκ0.le h1.le n.le_succ
      have h2 : ‖y‖ ≤ κ ^ n * r := by
        rw [← sub_sub_cancel (x - μ * g - ιb p R C a) y]
        exact (norm_sub_le_max' _ _).trans (max_le ih (hy.le.trans hle))
      obtain ⟨g', a', e', hg⟩ := exists_teichmuller_mul_add e
        (h2.trans (mul_le_of_le_one_left hr.le (pow_le_one₀ hκ0.le h1.le)))
      refine ⟨g + g', a + a', ?_⟩
      rw [show x - μ * (g + g') - ιb p R C (a + a') = x - μ * g - ιb p R C a - y -
        (μ - ιb p R C (teichmuller p m)) * g' by rw [map_add, e']; ring]
      refine (norm_sub_le_max' _ _).trans (max_le hy.le ?_)
      rw [norm_mul, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).1 hκ).le (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg.trans h2) hκ0.le
  have digit : ∀ x : {x : B // ‖x‖ ≤ r}, ∃ (x' : {x : B // ‖x‖ ≤ r}) (a : Ainf p R),
      μ ∣ x - ιb p R C a - p * x' := fun x => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 h1
    obtain ⟨g, a, h⟩ := step n x x.2
    refine ⟨⟨((pB p _ _ ^ 1)⁻¹ : (B)ˣ) * (x - μ * g - ιb p R C a), ?_⟩, a, g, ?_⟩
    · rw [norm_inv_p_pow_mul, pow_one, div_le_iff₀' h0]
      exact h.trans (by gcongr)
    · rw [← mul_assoc, pow_one, ← coe_pB_eq_p, Units.mul_inv]
      ring
  choose f a hf using digit
  let s : ℕ → Ainf p R := fun n => ∑ i ∈ Finset.range n, p ^ i * a (f^[i] ⟨x, hx⟩)
  have hs : ∀ n, μ ∣ x - ιb p R C (s n) - p ^ n * (f^[n] ⟨x, hx⟩ :) := fun n => by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      convert dvd_add ih ((hf (f^[n] ⟨x, hx⟩)).mul_left (p ^ n)) using 1
      simp only [s, Finset.sum_range_succ, Function.iterate_succ_apply', map_add, map_mul, map_pow,
        map_natCast]
      ring
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : Ainf p R)}) s fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, ← neg_mem_iff,
      neg_sub, ← Finset.sum_Ico_eq_sub _ hmn]
    exact sum_mem fun i hi => Ideal.mem_span_singleton.2
      ((pow_dvd_pow _ (Finset.mem_Ico.1 hi).1).mul_right _)
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hb
  refine ⟨b, (isClosed_dvd μ).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))
  obtain ⟨c, hc⟩ := hb n
  refine ⟨_, hs n, lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, show x - ιb p R C b - (x - ιb p R C (s n) - p ^ n * (f^[n] ⟨x, hx⟩ :)) =
    ιb p R C (s n - b) + p ^ n * (f^[n] ⟨x, hx⟩ :) by rw [map_sub]; ring, hc, map_mul, map_pow,
    map_natCast, ← mul_add, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (norm_ιb_le c) ((f^[n] ⟨x, hx⟩).2.trans (norm_sharp_le _))))

theorem tB_dvd_of_forall_frobenius_mem_fil {x : B} (hx : ∀ i, jB p R C (fr^[i] x) ∈ fil p R 1) : tB p R C ∣ x := by
  obtain ⟨ε, ξ, -, hε, -, -, -, hξ, hμ, ass⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
  have hp : p.Prime := Fact.out
  have h0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have h1 := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  refine ass.dvd.trans ?_
  have hν : WittVector.frobenius (teichmuller p ε - 1) = teichmuller p ε ^ p - 1 := by
    simp [frobenius_eq_map_frobenius, frobenius_def]
  generalize teichmuller p ε ^ p - 1 = μ at hμ hν ⊢
  obtain ⟨s, b, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul ξ
  obtain ⟨s', b', e⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul (teichmuller p ε - 1)
  have hs' : s' ≠ 0 := fun h => by
    have : ε - 1 = s' := by simpa [-constantCoeff_apply, cc_teich] using congrArg constantCoeff e
    exact hε.ne_one hp.one_lt (by rw [sub_eq_zero.1 (this.trans h), map_one])
  rw [e] at hμ hν
  have c0 : μ.coeff 0 = s * s' := by
    simpa [-constantCoeff_apply, cc_teich] using! congrArg constantCoeff hμ
  have c1 : s' ^ p = s * s' := by
    rw [← c0, ← hν, coeff_frobenius_charP]
    simp [add_coeff_zero, mul_charP_coeff_zero]
  have hs : ‖(p : B)‖ < ‖sharp p R C s‖ := by
    obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1
      (hξ ▸ kerTheta_eq_span_sub hϖ ▸ Ideal.mem_span_singleton_self _)
    have : ϖ = s * c.coeff 0 := by
      simpa [-constantCoeff_apply, cc_teich] using! congrArg constantCoeff hc
    refine lt_of_lt_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _)
      (norm_sharp_le (C := C) (c.coeff 0)))
    rw [← norm_mul, ← map_mul, ← this, hϖ, norm_p_tiltCompletion_eq_rpow]
    exact Real.rpow_lt_self_of_lt_one (norm_pos_iff.2 (NeZero.ne _)) (IsC.norm_p R) (by norm_num)
  have hn' : 0 < ‖sharp p R C s'‖ := norm_pos_iff.2 (sharp_eq_zero.not.2 hs')
  have hss : ‖sharp p R C s‖ ≤ ‖sharp p R C s'‖ := by
    refine le_of_mul_le_mul_right ?_ hn'
    rw [← norm_mul, ← map_mul, ← c1, map_pow, norm_pow, ← sq]
    exact pow_le_pow_of_le_one hn'.le (norm_sharp_le _) hp.two_le
  have hdom : ‖ιb p R C μ - ιb p R C (teichmuller p (s * s'))‖ < ‖sharp p R C (s * s')‖ := by
    rw [show ιb p R C μ - ιb p R C (teichmuller p (s * s')) = p * (ιb p R C b *
      ιb p R C (teichmuller p s' + b' * p) + ιb p R C (teichmuller p s) * ιb p R C b') by
        simp only [hμ, map_mul, map_add, map_natCast]; ring, norm_mul, map_mul (sharp p R C),
      norm_mul]
    refine (mul_le_mul_of_nonneg_left ?_ h0.le).trans_lt (mul_lt_mul_of_pos_right hs hn')
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ιb_le _)).trans ?_
      rw [norm_ιb_add_mul]
      exact max_le le_rfl
        ((mul_le_of_le_one_right h0.le (norm_ιb_le _)).trans (hs.le.trans hss))
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le _)).trans
        ((norm_ιb_teichmuller s).trans_le hss)
  have hm : 0 < ‖sharp p R C (s * s')‖ := (norm_nonneg _).trans_lt hdom
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const ‖x‖).eventually_lt
    tendsto_const_nhds (by simpa using hm : 0 * ‖x‖ < ‖sharp p R C (s * s')‖) |>.exists
  obtain ⟨a, g, hg⟩ := exists_eq_mul_add hdom (x := p ^ k * x) (by rw [norm_mul, norm_pow]; exact hk.le)
  have hμ0 : ∀ i, theta p R C (frobenius^[i] μ) = 0 := fun i => by
    have : frobenius^[i] μ = frobenius^[i + 1] (teichmuller p ε - 1) := by
      rw [Function.iterate_succ_apply, e, hν]
    rw [this, ← theta_fr_ιb, map_sub, iterate_map_sub, fr_iterate_teich, map_one, iterate_map_one, map_sub,
      map_sub, toDeRham_apply_Ainf, thetaP_iota, map_one, map_one, sub_eq_zero, pow_succ', pow_mul]
    change sharp p R C _ = 1
    rw [map_pow, map_pow, hε.pow_eq_one, one_pow]
  have ha : ∀ i, theta p R C (frobenius^[i] a) = 0 := fun i => by
    rw [← theta_fr_ιb, ← sub_sub_cancel (p ^ k * x) (ιb p R C a), hg, iterate_map_sub, fr_iterate_p_mul,
      iterate_map_mul]
    simp only [map_sub, map_mul, theta_fr_ιb, hμ0, mem_fil_one.1 (hx i), mul_zero, zero_mul, sub_zero]
  have key : ∀ n, ∃ b a', a = μ * b + a' * p ^ n := fun n => by
    clear hg
    induction n generalizing a with
    | zero => exact ⟨0, a, by simp⟩
    | succ n ih =>
      obtain ⟨b, a', rfl⟩ := exists_eq_mu_mul hξ hμ hν
        (c0 ▸ sharp_eq_zero.not.1 (norm_pos_iff.1 hm)) ha
      obtain ⟨b', a', rfl⟩ := ih a' fun i => by
        have := ha i
        simp only [← RingHom.coe_pow, map_add, map_mul, map_natCast] at this hμ0 ⊢
        simpa [hμ0, hp.ne_zero, -RingHom.coe_pow] using this
      exact ⟨b + b' * p, a', by ring⟩
  rw [← ((isUnit_p_gaussCompletion p _ _).pow k).dvd_mul_left, eq_add_of_sub_eq hg]
  refine dvd_add (dvd_mul_right _ _) ((isClosed_dvd _).closure_subset
    (Metric.mem_closure_iff.2 fun δ hδ => ?_))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1
  obtain ⟨b, a', rfl⟩ := key n
  refine ⟨_, dvd_mul_right _ (ιb p R C b), lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, map_add, map_mul, add_sub_cancel_left, map_mul, map_pow, map_natCast, norm_mul,
    norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_ιb_le _)

theorem Eig.iterate {h : ℕ} {a : ℤ} {x : B} (hx : Eig h a x) (k : ℕ) :
    Eig (h * k) (a * k) x := by
  induction k with
  | zero => simp [Eig]
  | succ k ih =>
    rw [Eig, Nat.mul_succ, Function.iterate_add_apply, hx, iterate_map_mul, ih, ← RingHom.coe_pow,
      Nat.cast_succ, mul_add_one, zpow_add, Units.val_mul, mul_left_comm, mul_assoc]
    congr 2
    have : Units.map ((fr ^ (h * k) : B →+* B) : B →* B) (pB p _ _) = pB p _ _ :=
      Units.ext (map_natCast (fr ^ (h * k) : B →+* B) p)
    exact congrArg Units.val ((map_zpow _ _ a).trans (congrArg (· ^ a) this))

theorem eigenvector_cyclotomicPeriod (h : ℕ) : Eig h h (tB p R C) := by
  obtain ⟨-, -, -, -, -, -, ht, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
  simpa [tB] using ht.iterate h

theorem period_tB_ne_zero : tB p R C ≠ 0 := fun e => by
  obtain ⟨-, -, -, -, ht, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
  exact ht.ne_zero C ((congrArg _ e).trans (map_zero _))

theorem Eig.eigenvector_of_cyclotomicPeriod_mul {h : ℕ} {a : ℤ} {y : B} (hx : Eig h a (tB p R C * y)) : Eig h (a - h) y := by
  rw [Eig, iterate_map_mul, eigenvector_cyclotomicPeriod h, mul_assoc, ← Units.eq_inv_mul_iff_mul_eq] at hx
  refine mul_left_cancel₀ period_tB_ne_zero (hx.trans ?_)
  rw [zpow_sub, Units.val_mul]
  ring

theorem Eig.exists_eq_cyclotomicPeriod_mul {h : ℕ} (hh : 0 < h) {a : ℤ} {x : B} (hx : Eig h a x)
    (h1 : ∀ i < h, jB p R C (fr^[i] x) ∈ fil p R 1) : 
    ∃ y, Eig h (a - h) y ∧ x = tB p R C * y := by
  obtain ⟨y, rfl⟩ : tB p R C ∣ x := tB_dvd_of_forall_frobenius_mem_fil fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      obtain hi | hi := lt_or_ge i h
      · exact h1 i hi
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [Function.iterate_add_apply, hx, iterate_map_mul, map_mul]
        exact Ideal.mul_mem_left _ _ (ih j (by omega))
  exact ⟨y, hx.eigenvector_of_cyclotomicPeriod_mul, rfl⟩

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G C] [IsAct G R C]

theorem smul_teichmullerLog (g : G) {η : PreTilt R p} (h : ‖sharp p R C (η - 1)‖ < 1) :
    g • lg p R C η = lg p R C (g • η) := by
  have h' : ‖sharp p R C (g • η - 1)‖ < 1 := by
    rwa [← smul_one g, ← smul_sub, sharp_smul, IsAct.norm_smul (R := R)]
  refine tendsto_nhds_unique (((continuous_const_smul_tiltCompletion g).tendsto _).comp (tendsto_teichmullerLog h))
    ((tendsto_teichmullerLog h').congr fun n => ?_)
  have := map_inv_p_pow (f := MulSemiringAction.toRingHom G B g) n
  rw [MulSemiringAction.toRingHom_apply] at this
  simp only [Function.comp_apply, smul_mul', this, smul_sub, smul_pow', smul_one, smul_ιb,
    map_teichmuller, MulSemiringAction.toRingHom_apply]

theorem smul_cyclotomicPeriod (g : G) : ∃ c : ℚ_[p], c ≠ 0 ∧ g • tB p R C = padicToTiltCompletion p R C c * tB p R C := by
  obtain ⟨-, -, -, -, -, hfil, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
  have h : Eig 1 1 (g • tB p R C) := by
    have := congrArg (fun x : B => g • x) (eigenvector_cyclotomicPeriod (p := p) (R := R) (C := C) 1)
    have hp : g • (p : B) = p := map_natCast (MulSemiringAction.toRingHom G B g) p
    simpa [Eig, fr_smul, hp] using this
  obtain ⟨y, hy, e⟩ := h.exists_eq_cyclotomicPeriod_mul one_pos fun i hi => by
    rw [Nat.lt_one_iff.1 hi, Function.iterate_zero_apply, toDeRham_smul₂]
    exact deRhamPlusAction_mem_fil g (hfil ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := (exists_padicToTiltCompletion p R C).choose_spec.2.2.2 y (by simpa [Eig] using hy)
  refine ⟨c, fun h0 => period_tB_ne_zero (p := p) (R := R) (C := C) ((smul_eq_zero_iff_eq g).1 ?_), e.trans (mul_comm _ _)⟩
  rw [e, h0, map_zero, mul_zero]


variable (p R C) in
def ev (i : ℕ) : B →+* C := (thetaP p R C).comp ((jB p R C).comp (fr ^ i))

theorem ev_apply (i : ℕ) (x : B) : ev p R C i x = thetaP p R C (jB p R C (fr^[i] x)) := by
  rw [← RingHom.coe_pow]
  rfl

theorem ev_teich (i : ℕ) (x : PreTilt R p) :
    ev p R C i (ιb p R C (teichmuller p x)) = sharp p R C x ^ p ^ i := by
  rw [ev_apply, fr_iterate_teich, toDeRham_apply_Ainf, thetaP_iota, ← map_pow]
  rfl

theorem mem_lat_one {y : DeRhamPeriodRingPlus₂ p R} {k : ℕ} :
    y ∈ lat p R k 1 ↔ ‖thetaP p R C y‖ ≤ ‖(p : C)‖ ^ k := by
  have hp : (p : C) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  change (∃ a, _) ↔ _
  simp only [mem_fil_one (C := C), map_sub, map_mul, map_pow, map_natCast, thetaP_iota, sub_eq_zero]
  refine ⟨fun ⟨a, e⟩ => ?_, fun h => ?_⟩
  · rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_theta_le a)
  · obtain ⟨x, hx⟩ := exists_sharp (p := p) (R := R) (thetaP p R C y / p ^ k) (by
      rwa [norm_div, norm_pow, div_le_one (by rw [← norm_pow]; exact norm_pos_iff.2 hp)])
    exact ⟨teichmuller p x, by rw [← mul_div_cancel₀ (thetaP p R C y) hp, ← hx]; rfl⟩

theorem norm_ev_le (i : ℕ) {k : ℕ} {x : B} (h : ‖x‖ ≤ ‖(p : B)‖ ^ (k + 1)) :
    ‖ev p R C i x‖ ≤ ‖(p : C)‖ ^ k :=
  ev_apply i x ▸ mem_lat_one.1 (toDeRham_mem_lat_of_norm_le 1 ((norm_fr_iterate_le i x).trans h))

theorem continuous_ev (i : ℕ) : Continuous (ev p R C i) := by
  refine continuous_of_continuousAt_zero _ (Metric.continuousAt_iff.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (IsC.norm_p (p := p) R (C := C))
  refine ⟨‖(p : B)‖ ^ (k + 1), pow_pos norm_p_tiltCompletion_pos _, fun x hx => ?_⟩
  rw [map_zero, dist_zero_right]
  exact (norm_ev_le i (by simpa using hx.le)).trans_lt hk

theorem Eig.ev_add {h : ℕ} {a : ℤ} {x : B} (hx : Eig h a x) (i : ℕ) :
    ev p R C (i + h) x = p ^ a * ev p R C i x := by
  rw [ev_apply, Function.iterate_add_apply, hx, ← ev_apply, map_mul]
  congr 1
  exact (congrArg Units.val (map_zpow (Units.map (ev p R C i : B →* C)) _ a)).trans (by simp)

variable (p R C) in
def frobeniusEigenspace (h : ℕ) (a : ℤ) : AddSubgroup B :=
  (fr ^ h : B →+* B).toAddMonoidHom.eqLocus (.mulLeft (pB p _ _ ^ a : (B)ˣ))

theorem mem_frobeniusEigenspace {h : ℕ} {a : ℤ} {x : B} : x ∈ frobeniusEigenspace p R C h a ↔ Eig h a x := by
  rw [Eig, ← RingHom.coe_pow]
  rfl

theorem Eig.p_mul {h : ℕ} {a : ℤ} {x : B} (hx : Eig h a x) (k : ℕ) : Eig h a ((p : B) ^ k * x) := by
  rw [Eig, fr_iterate_p_mul, hx, mul_left_comm]

theorem Eig.inv_mul {h : ℕ} {a : ℤ} {x : B} (hx : Eig h a x) (k : ℕ) :
    Eig h a ((((pB p _ _ ^ k)⁻¹ : (B)ˣ) : B) * x) := by
  rw [Eig, iterate_map_mul, hx, ← RingHom.coe_pow, map_inv_p_pow, mul_left_comm]

theorem eval_inv_p_pow (i k : ℕ) : ev p R C i ((pB p _ _ ^ k)⁻¹ : (B)ˣ) = ((p : C) ^ k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_natCast (ev p R C i), ← map_pow, ← map_mul, ← map_one (ev p R C i)]
  exact congrArg _ (pB p _ _ ^ k).inv_mul

theorem exists_eig_near : ∃ c : ℝ, ∀ z : C, ‖z‖ ≤ ‖(p : C)‖ ^ 2 →
    ∃ u : B, Eig 1 1 u ∧ ‖u‖ ≤ c ∧ ‖z - ev p R C 0 u‖ ≤ ‖(p : C)‖ ^ 3 := by
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have h0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (NeZero.ne _)
  obtain ⟨c, hc⟩ := exists_norm_pow_sub_le (A := B) norm_p_tiltCompletion_pos norm_p_tiltCompletion_lt_one h1
  refine ⟨c, fun z hz => ?_⟩
  have hz1 : ‖z‖ ≤ ‖(p : C)‖ := hz.trans (pow_le_of_le_one h0.le h1.le two_ne_zero)
  obtain ⟨η, hη⟩ := exists_sharp (p := p) (R := R) (1 + z)
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le (hz1.trans h1.le)))
  have hs : ‖sharp p R C (η - 1)‖ ≤ ‖(p : C)‖ := by
    have := norm_theta_sub_sharp (C := C) (teichmuller p η - 1)
    rw [← constantCoeff_apply, map_sub, map_sub, map_one, map_one, cc_teich,
      show theta p R C (teichmuller p η) = 1 + z from hη, add_sub_cancel_left] at this
    rw [← sub_sub_cancel z (sharp p R C (η - 1))]
    exact (norm_sub_le_max' _ _).trans (max_le hz1 this)
  have hy : ‖ιb p R C (teichmuller p η) - 1‖ ≤ ‖(p : C)‖ := by
    obtain ⟨s, a, e⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul (teichmuller p η - 1)
    have : η - 1 = s := by simpa [-constantCoeff_apply, cc_teich] using congrArg constantCoeff e
    rw [← map_one (ιb p R C), ← map_sub, e, norm_ιb_add_mul, ← this]
    exact max_le hs ((mul_le_of_le_one_right (norm_nonneg _) (norm_ιb_le a)).trans norm_p_tiltCompletion_le)
  have lim := tendsto_teichmullerLog (hs.trans_lt h1)
  have key : ∀ n, ‖(1 + z) ^ p ^ n - 1 - p ^ n * z‖ ≤ ‖(p : C)‖ ^ (n + 3) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx : ‖(1 + z) ^ p ^ n - 1‖ ≤ ‖(p : C)‖ ^ (n + 2) := by
        rw [← sub_add_cancel ((1 + z) ^ p ^ n - 1) (p ^ n * z)]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          (ih.trans (pow_le_pow_of_le_one h0.le h1.le (by omega))) ?_)
        rw [norm_mul, norm_pow, pow_add]
        gcongr
      have := norm_one_add_pow_sub (hx.trans (pow_le_one₀ h0.le h1.le)) p
      rw [add_sub_cancel, ← pow_mul, ← pow_succ] at this
      rw [show (1 + z) ^ p ^ (n + 1) - 1 - p ^ (n + 1) * z = (1 + z) ^ p ^ (n + 1) - 1 -
        p * ((1 + z) ^ p ^ n - 1) + p * ((1 + z) ^ p ^ n - 1 - p ^ n * z) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this.trans
        ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_)) ?_)
      · rw [← pow_mul]
        exact pow_le_pow_of_le_one h0.le h1.le (by omega)
      · rw [norm_mul, show n + 1 + 3 = n + 3 + 1 from rfl, pow_succ']
        gcongr
  refine ⟨_, eigenvector_teichmullerLog (hs.trans_lt h1), le_of_tendsto' lim.norm fun n => ?_,
    le_of_tendsto' (((continuous_ev 0).tendsto _).comp lim |>.const_sub z).norm fun n => ?_⟩
  · rw [norm_inv_p_pow_mul, div_le_iff₀ (pow_pos norm_p_tiltCompletion_pos n)]
    exact hc _ hy n
  · have hp : (p : C) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    simp only [Function.comp_apply, map_mul, eval_inv_p_pow, map_sub, map_pow, ev_teich, hη, map_one,
      pow_zero, pow_one]
    rw [norm_sub_rev, ← inv_mul_cancel_left₀ hp z, ← mul_sub, norm_mul, norm_inv, norm_pow,
      inv_mul_le_iff₀ (by positivity), ← pow_add, inv_mul_cancel_left₀ hp]
    exact key n

theorem exists_eig_one (M : ℝ) : ∃ c : ℝ, ∀ z : C, ‖z‖ ≤ M →
    ∃ u : B, Eig 1 1 u ∧ ‖u‖ ≤ c ∧ ev p R C 0 u = z := by
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have hp : (p : C) ≠ 0 := NeZero.ne _
  have h0 := norm_pos_iff.2 hp
  obtain ⟨c, hc⟩ := exists_eig_near (p := p) (R := R) (C := C)
  have step : ∀ z : {z : C // ‖z‖ ≤ ‖(p : C)‖ ^ 2}, ∃ (z' : {z : C // ‖z‖ ≤ ‖(p : C)‖ ^ 2})
      (u : B), Eig 1 1 u ∧ ‖u‖ ≤ c ∧ ev p R C 0 u = z - p * z' := fun z => by
    obtain ⟨u, hu, h2, h3⟩ := hc z z.2
    refine ⟨⟨(z - ev p R C 0 u) / p, ?_⟩, u, hu, h2, ?_⟩
    · rwa [norm_div, div_le_iff₀ h0, ← pow_succ]
    · rw [mul_div_cancel₀ _ hp, sub_sub_cancel]
  choose f u hu hn e using step
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const M).eventually_lt
    tendsto_const_nhds (by rw [zero_mul]; positivity : 0 * M < ‖(p : C)‖ ^ 2)).exists
  refine ⟨c / ‖(p : B)‖ ^ k, fun z hz => ?_⟩
  let z0 : {z : C // ‖z‖ ≤ ‖(p : C)‖ ^ 2} := ⟨p ^ k * z, by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans hk.le⟩
  have hB := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  have hle : ∀ n, ‖(p : B) ^ n * u (f^[n] z0)‖ ≤ c * ‖(p : B)‖ ^ n := fun n => by
    rw [norm_mul, norm_pow, mul_comm]
    gcongr
    exact hn _
  have hs := ((summable_geometric_of_lt_one (norm_nonneg _) hB).mul_left c).of_norm_bounded hle
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hn z0)
  refine ⟨_, Eig.inv_mul (x := ∑' n, (p : B) ^ n * u (f^[n] z0)) ?_ k, ?_, ?_⟩
  · refine mem_frobeniusEigenspace.1 (IsClosed.mem_of_tendsto ?_ hs.hasSum
      (.of_forall fun s => sum_mem fun n _ => mem_frobeniusEigenspace.2 ((hu _).p_mul n)))
    exact isClosed_eq (by simpa using continuous_fr) (continuous_const.mul continuous_id)
  · rw [norm_inv_p_pow_mul]
    gcongr
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc0 fun n => (hle n).trans
      (mul_le_of_le_one_right hc0 (pow_le_one₀ (norm_nonneg _) hB.le))
  · rw [map_mul, eval_inv_p_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hp)]
    have lim : Tendsto (fun n => (p : C) ^ n * (f^[n] z0 :)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity)
        ((f^[n] z0).2.trans (pow_le_one₀ h0.le h1.le))
    refine tendsto_nhds_unique (((continuous_ev 0).tendsto _).comp hs.hasSum.tendsto_sum_nat)
      ((sub_zero (z0 : C) ▸ lim.const_sub (z0 : C)).congr fun n => ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.comp_apply, Finset.sum_range_succ, map_add, map_mul, map_pow,
        map_natCast, e, Function.iterate_succ_apply'] at ih ⊢
      rw [← ih]
      ring

theorem exists_omega {h : ℕ} (hh : 0 < h) : ∃ ω : PreTilt R p, ω ^ p ^ h = ω ∧
    Set.InjOn (fun i => sharp p R C ω ^ p ^ i) (Finset.range h) := by
  have hp : p.Prime := Fact.out
  have := isDomain_tilt (p := p) (R := R) C
  have hq := Nat.one_lt_pow hh.ne' hp.one_lt
  have hn : ((p ^ h - 1 : ℕ) : PreTilt R p) = -1 := by simp [Nat.cast_sub hq.le, hh.ne']
  have : NeZero ((p ^ h - 1 : ℕ) : PreTilt R p) := ⟨by simp [hn]⟩
  obtain ⟨ω, hω⟩ := exists_root_tilt (p := p) (R := R) C _ (Polynomial.cyclotomic.monic (p ^ h - 1) _)
    (by rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega))
  rw [Polynomial.isRoot_cyclotomic_iff] at hω
  have ne : ∀ i j, i < j → j < h → sharp p R C ω ^ p ^ i ≠ sharp p R C ω ^ p ^ j := by
    intro i j hij hj e
    have h1 := Nat.pow_lt_pow_right hp.one_lt hij
    have h2 := Nat.pow_lt_pow_right hp.one_lt hj
    have h3 := pow_pos hp.pos i
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1.le
    rw [hc, pow_add, left_eq_mul₀ (pow_ne_zero _ (sharp_eq_zero.not.2 (hω.ne_zero (by omega)))),
      ← map_pow] at e
    have h4 : ∑ k ∈ Finset.range (p ^ h - 1), (ω ^ c) ^ k = 0 := by
      have := geom_sum_mul (ω ^ c) (p ^ h - 1)
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      exact this.resolve_right (hω.pow_ne_one_of_pos_of_lt (by omega) (by omega))
    obtain ⟨y, hy⟩ : ω ^ c - 1 ∣ ∑ k ∈ Finset.range (p ^ h - 1), ((ω ^ c) ^ k - 1) :=
      Finset.dvd_sum fun k _ => sub_one_dvd_pow_sub_one _ k
    rw [Finset.sum_sub_distrib, h4, Finset.sum_const, Finset.card_range, nsmul_one, hn, zero_sub,
      neg_neg] at hy
    have := congrArg (fun x => ‖sharp p R C x‖) hy
    simp only [map_one, norm_one, map_mul, norm_mul] at this
    exact this.not_gt ((mul_le_of_le_one_right (norm_nonneg _) (norm_sharp_le _)).trans_lt
      (norm_sharp_sub_one e))
  refine ⟨ω, by rw [← Nat.sub_add_cancel hq.le, pow_succ, hω.pow_eq_one, one_mul],
    fun i hi j hj e => ?_⟩
  obtain hij | hij | hij := lt_trichotomy i j
  exacts [(ne i j hij (by simpa using hj) e).elim, hij, (ne j i hij (by simpa using hi) e.symm).elim]

theorem exists_eig_ne_zero {h : ℕ} (hh : 0 < h) : ∃ v : B, Eig h 1 v ∧ v ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have h0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (NeZero.ne _)
  have hB0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have hB1 := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  obtain ⟨x, hx⟩ := exists_sharp (p := p) (R := R) ((p : C) ^ 2)
    (by rw [norm_pow]; exact pow_le_one₀ h0.le h1.le)
  set r := ‖sharp p R C x‖
  have hr : r < ‖(p : B)‖ := by
    rw [show r = _ from congrArg norm hx, norm_pow, norm_p_tiltCompletion_eq_rpow, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 (by norm_num)
  have hr0 : 0 < r := by
    rw [show r = _ from congrArg norm hx, norm_pow]
    positivity
  have hκ := (div_lt_one hB0).2 hr
  have cf : Continuous (fr ^ h : B →+* B) := by simpa using continuous_fr.iterate h
  have cp : Continuous (AddMonoidHom.mulLeft (p : B)) := continuous_const.mul continuous_id
  have hle : ∀ n, ‖(p : B) ^ (n + 1) * ιb p R C (teichmuller p (rt (h * (n + 1)) x))‖ ≤
      ‖(p : B)‖ ^ n := fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (norm_ιb_le _)).trans
      (pow_le_pow_of_le_one hB0.le hB1.le n.le_succ)
  have rth : ∀ n, rt (h * (n + 1)) x ^ p ^ h = rt (h * n) x := fun n => by
    rw [← tiltRoot_pow₃ h (rt (h * n) x), Nat.mul_succ, add_comm, rt, rt, rt, pow_add]
    rfl
  obtain ⟨y, hy, e, -⟩ := telescope ((AddMonoidHom.mulRight (p : B)).comp
    (ιb p R C).toAddMonoidHom).range.topologicalClosure (AddSubgroup.isClosed_topologicalClosure _)
    (f := (fr ^ h : B →+* B)) cf cp
    (fun n => (p : B) ^ (n + 1) * ιb p R C (teichmuller p (rt (h * (n + 1)) x)))
    (fun n => AddSubgroup.le_topologicalClosure _ ⟨p ^ n * teichmuller p (rt (h * (n + 1)) x), by
      simp [pow_succ, mul_right_comm]⟩)
    (squeeze_zero_norm hle (tendsto_pow_atTop_nhds_zero_of_lt_one hB0.le hB1))
    (fun n => (hle n).trans (pow_le_one₀ hB0.le hB1.le)) fun n => by
      rw [AddMonoidHom.coe_coe, RingHom.coe_pow, fr_iterate_p_mul, fr_iterate_teich, rth,
        pow_succ' _ (n + 1), mul_assoc, AddMonoidHom.coe_mulLeft]
  have hle' : ∀ n, ‖((pB p _ _ ^ (n + 1))⁻¹ : (B)ˣ) *
      ιb p R C (teichmuller p (x ^ p ^ (h * (n + 1))))‖ ≤ r * (r / ‖(p : B)‖) ^ (n + 1) := fun n => by
    rw [norm_inv_p_pow_mul, norm_ιb_teichmuller, map_pow, norm_pow, div_pow, ← mul_div_assoc,
      ← pow_succ']
    gcongr ?_ / _
    exact pow_le_pow_of_le_one hr0.le (hr.trans hB1).le ((Nat.lt_pow_self hp.one_lt).trans_le'
      (Nat.le_mul_of_pos_left _ hh))
  obtain ⟨y', -, e', hy'⟩ := telescope ⊤ isClosed_univ (g := (fr ^ h : B →+* B)) cp cf
    (fun n => ((pB p _ _ ^ (n + 1))⁻¹ : (B)ˣ) * ιb p R C (teichmuller p (x ^ p ^ (h * (n + 1)))))
    (fun _ => trivial) (squeeze_zero_norm hle' (by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hκ).comp
        (tendsto_add_atTop_nat 1)).const_mul r))
    (c := r * (r / ‖(p : B)‖)) (fun n => (hle' n).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) hκ.le n.succ_ne_zero) hr0.le)) fun n => by
      rw [AddMonoidHom.coe_coe, AddMonoidHom.coe_mulLeft, map_mul, map_inv_p_pow, RingHom.coe_pow,
        fr_iterate_teich, ← pow_mul, ← pow_add, ← Nat.mul_succ, pow_succ _ (n + 1), mul_inv_rev,
        Units.val_mul, mul_assoc, ← coe_pB_eq_p, Units.mul_inv_cancel_left]
  have hyx : r ≤ ‖ιb p R C (teichmuller p x) + y‖ := by
    refine closure_minimal (t := {y | r ≤ ‖ιb p R C (teichmuller p x) + y‖}) ?_
      (isClosed_le continuous_const (by fun_prop)) hy
    rintro _ ⟨a, rfl⟩
    simpa using (le_max_left _ _).trans (norm_ιb_add_mul x a).ge
  refine ⟨ιb p R C (teichmuller p x) + y + y', ?_, fun e0 => ?_⟩
  · have := rth 0
    simp only [AddMonoidHom.coe_coe, AddMonoidHom.coe_mulLeft, map_mul, map_pow, map_natCast,
      zero_add, pow_one, mul_one] at e e' this
    rw [← coe_pB_eq_p, Units.mul_inv_cancel_left, coe_pB_eq_p] at e'
    rw [Eig, ← RingHom.coe_pow, map_add, map_add, zpow_one, eq_add_of_sub_eq e]
    simp only [RingHom.coe_pow, fr_iterate_teich, this] at e' ⊢
    simp only [map_pow, coe_pB_eq_p, mul_zero, rt, pow_zero, RingHom.coe_one, id] at e' ⊢
    linear_combination -e'
  · rw [eq_neg_of_add_eq_zero_left e0, norm_neg] at hyx
    exact (hyx.trans hy').not_gt (mul_lt_of_lt_one_right hr0 hκ)

theorem exists_eig_ev_ne_zero {h : ℕ} (hh : 0 < h) {j : ℕ} (hj : j < h) (m : ℕ) :
    ∃ g : B, Eig h m g ∧ ev p R C j g ≠ 0 := by
  obtain ⟨v, i, hv, hi⟩ : ∃ (v : B) (i : ℕ), Eig h 1 v ∧ ev p R C i v ≠ 0 := by
    obtain rfl | h1 := (show 1 ≤ h from hh).eq_or_lt
    · obtain ⟨c, hc⟩ := exists_eig_one (p := p) (R := R) (C := C) 1
      obtain ⟨u, hu, -, e⟩ := hc 1 norm_one.le
      exact ⟨u, 0, hu, e ▸ one_ne_zero⟩
    · obtain ⟨v, hv, h0⟩ := exists_eig_ne_zero (p := p) (R := R) (C := C) hh
      by_contra! hc
      obtain ⟨y, hy, rfl⟩ := hv.exists_eq_cyclotomicPeriod_mul hh fun i _ =>
        mem_fil_one.2 ((ev_apply i v).symm.trans (hc v i hv))
      exact h0 (by rw [hy.eq_zero (by omega), mul_zero])
  have h1 : Eig h 1 (fr^[i + h - j] v) := by
    rw [Eig, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hv, zpow_one,
      coe_pB_eq_p, ← pow_one (p : B), fr_iterate_p_mul]
  have h2 : ev p R C j (fr^[i + h - j] v) ≠ 0 := by
    rw [ev_apply, ← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), ← ev_apply,
      hv.ev_add]
    exact mul_ne_zero (zpow_ne_zero _ (NeZero.ne _)) hi
  refine ⟨fr^[i + h - j] v ^ m, ?_, by simpa using fun e => (h2 e).elim⟩
  induction m with
  | zero => simp [Eig]
  | succ m ih => simpa only [pow_succ, Nat.cast_succ] using ih.mul h1

theorem exists_eig_values {h : ℕ} (hh : 0 < h) {a : ℤ} (ha : h ≤ a) : ∃ c : ℝ, ∀ z : ℕ → C,
    (∀ i, ‖z i‖ ≤ 1) → ∃ u : B, Eig h a u ∧ ‖u‖ ≤ c ∧
      ∀ i < h, thetaP p R C (jB p R C (fr^[i] u)) = z i := by
  obtain ⟨m, rfl⟩ := Int.le.dest ha
  obtain ⟨ω, hω, inj⟩ := exists_omega (p := p) (R := R) (C := C) hh
  have single : ∀ j : Fin h, ∃ c : ℝ, ∀ z : C, ‖z‖ ≤ 1 → ∃ u : B, Eig h (h + m) u ∧ ‖u‖ ≤ c ∧
      ∀ i < h, ev p R C i u = if i = j then z else 0 := fun j => by
    obtain ⟨g, hg, h0⟩ := exists_eig_ev_ne_zero (p := p) (R := R) (C := C) hh j.2 m
    let f := Lagrange.basis (Finset.range h) (fun i => sharp p R C ω ^ p ^ i) j
    choose c hc using fun l => exists_eig_one (p := p) (R := R) (C := C)
      ‖f.coeff l / (p ^ j.1 * ev p R C j g)‖
    refine ⟨(∑ l ∈ Finset.range (f.natDegree + 1), c l) * ‖g‖, fun z hz => ?_⟩
    choose u hu hn e using fun l => hc l (f.coeff l / (p ^ j.1 * ev p R C j g) * z)
      (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz)
    refine ⟨(∑ l ∈ Finset.range (f.natDegree + 1), ιb p R C (teichmuller p (ω ^ l)) * u l) * g,
      Eig.mul (mem_frobeniusEigenspace.1 (sum_mem fun l _ => mem_frobeniusEigenspace.2 ?_)) hg, ?_, fun i hi => ?_⟩
    · have : Eig h 0 (ιb p R C (teichmuller p (ω ^ l))) := by
        rw [Eig, fr_iterate_teich, pow_right_comm, hω, zpow_zero, Units.val_one, one_mul]
      simpa using this.mul (by simpa using (hu l).iterate h : Eig h h (u l))
    · rw [norm_mul]
      gcongr
      refine norm_sum_le_of_le _ fun l _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ιb_le _)).trans (hn l)
    · have evu : ∀ l, ev p R C i (u l) = p ^ i * ev p R C 0 (u l) := fun l => by
        simpa using ((hu l).iterate i).ev_add 0
      have : ev p R C i (∑ l ∈ Finset.range (f.natDegree + 1), ιb p R C (teichmuller p (ω ^ l)) *
          u l) = f.eval (sharp p R C ω ^ p ^ i) * (p ^ i * z / (p ^ j.1 * ev p R C j g)) := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ev_teich, evu, e, map_pow]
        ring
      rw [map_mul, this]
      split_ifs with hij
      · subst hij
        have : (p : C) ≠ 0 := NeZero.ne _
        rw [Lagrange.eval_basis_self inj (Finset.mem_range.2 hi)]
        field_simp
      · rw [Lagrange.eval_basis_of_ne (v := fun i => sharp p R C ω ^ p ^ i) (Ne.symm hij)
          (Finset.mem_range.2 hi), zero_mul, zero_mul]
  choose c hc using single
  refine ⟨∑ j, c j, fun z hz => ?_⟩
  choose u hu hn e using fun j : Fin h => hc j (z j) (hz j)
  refine ⟨∑ j, u j, mem_frobeniusEigenspace.1 (sum_mem fun j _ => mem_frobeniusEigenspace.2 (hu j)),
    norm_sum_le_of_le _ fun j _ => hn j, fun i hi => ?_⟩
  rw [← ev_apply, map_sum, Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) (by simp)]
  · simp [e _ i hi]
  · rw [e _ i hi, if_neg fun h => hj (Fin.ext h.symm)]

theorem exists_near_xi_mul {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) (i : ℕ) {k : ℕ} {x : B}
    (hx : ‖ev p R C i x‖ ≤ ‖(p : C)‖ ^ k) :
    ∃ g, ‖x - ιb p R C (teichmuller p (rt i ϖ) - p) * g‖ ≤ ‖(p : B)‖ ^ k := by
  obtain ⟨l, z, a, ha, hz⟩ := exists_pow_mul_near x (k + 1)
  have h1 : ‖theta p R C (frobenius^[i] a)‖ ≤ ‖(p : C)‖ ^ (l + k) := by
    rw [← theta_fr_ιb, ← ev_apply, ← ha, map_mul, map_pow, map_natCast, norm_mul, norm_pow, pow_add,
      ← sub_sub_cancel x z, map_sub]
    gcongr
    exact (norm_sub_le_max' _ _).trans (max_le hx (norm_ev_le i hz))
  obtain ⟨b, hb⟩ := exists_sub_mem_kerTheta h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (kerTheta_eq_span_sub hϖ ▸ hb)
  have h2 : WittVector.map (rt i) (frobenius^[i] a) = a := by
    ext n : 1
    rw [map_coeff, iterate_frobenius_coeff, map_pow, tiltRoot_pow₃]
  replace hc := congrArg (fun a => ιb p R C (WittVector.map (rt i) a)) hc
  simp only [map_sub, map_mul, map_pow, map_natCast, h2, map_teichmuller, ← ha] at hc
  refine ⟨((pB p _ _ ^ l)⁻¹ : (B)ˣ) * ιb p R C (WittVector.map (rt i) c), ?_⟩
  have hu : (((pB p _ _ ^ l)⁻¹ : (B)ˣ) : B) * p ^ l = 1 := (pB p _ _ ^ l).inv_mul
  rw [map_sub, map_natCast, mul_left_comm, ← hc, show x - ((pB p _ _ ^ l)⁻¹ : (B)ˣ) *
    ((p : B) ^ l * z - p ^ (l + k) * ιb p R C (WittVector.map (rt i) b)) =
    x - z + p ^ k * ιb p R C (WittVector.map (rt i) b) by
      linear_combination (p ^ k * ιb p R C (WittVector.map (rt i) b) - z) * hu]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz.trans ?_) ?_)
  · exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_tiltCompletion_lt_one.le k.le_succ
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_ιb_le _)

theorem norm_fr_le_of_ev {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) (m i : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ k, ∀ (x : B) n, i + m ≤ n →
      (∀ j, i ≤ j → j < i + m → ‖ev p R C j x‖ ≤ ‖(p : C)‖ ^ k) →
      ‖fr^[n] x‖ ≤ max ε (‖(p : B)‖ ^ m * ‖x‖ / ‖sharp p R C (rt i ϖ)‖ ^ 2) := by
  have hp : p.Prime := Fact.out
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have h0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (NeZero.ne _)
  have hB0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have hB1 := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  have hr : ∀ i, 0 < ‖sharp p R C (rt i ϖ)‖ := fun i => norm_pos_iff.2 fun e => by
    rw [← tiltRoot_pow₃ i ϖ, map_pow, e, zero_pow (pow_pos hp.pos i).ne'] at hϖ
    exact NeZero.ne _ hϖ.symm
  induction m generalizing i with
  | zero =>
    refine ⟨0, fun x n _ _ => le_max_of_le_right ((norm_fr_iterate_le n x).trans ?_)⟩
    rw [pow_zero, one_mul]
    exact le_div_self (norm_nonneg _) (pow_pos (hr i) 2)
      (pow_le_one₀ (norm_nonneg _) (norm_sharp_le _))
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (i + 1)
    obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε hB1
    refine ⟨l + k + 1 + 1, fun x n hn hx => ?_⟩
    obtain ⟨g, hg⟩ := exists_near_xi_mul hϖ i (hx i le_rfl (by omega))
    have hgε := (hg.trans (pow_le_pow_of_le_one hB0.le hB1.le (by omega : l ≤ _))).trans hl.le
    set ξ := ιb p R C (teichmuller p (rt i ϖ) - p) with hξ
    have small : ∀ j, i < j → ‖sharp p R C (rt i ϖ) ^ p ^ j‖ ≤ ‖(p : C)‖ ^ 2 := fun j hj => by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hj
      rw [add_assoc, pow_add, pow_mul, ← map_pow, tiltRoot_pow₃, hϖ, norm_pow]
      exact pow_le_pow_of_le_one h0.le h1.le
        (hp.two_le.trans (Nat.le_self_pow s.succ_ne_zero p))
    obtain hxg | hxg := le_total ‖x‖ ‖x - ξ * g‖
    · exact le_max_of_le_left ((norm_fr_iterate_le n x).trans (hxg.trans hgε))
    have h2 : ‖sharp p R C (rt i ϖ)‖ * ‖g‖ ≤ ‖x‖ := by
      refine le_trans ?_ ((norm_sub_le_max' x (x - ξ * g)).trans (max_le le_rfl hxg))
      rw [sub_sub_cancel, norm_mul, hξ, sub_eq_add_neg, ← neg_one_mul, norm_ιb_add_mul]
      gcongr
      exact le_max_left _ _
    have h3 : ‖fr^[n] ξ‖ ≤ ‖(p : B)‖ := by
      rw [hξ, map_sub, map_natCast, iterate_map_sub, fr_iterate_teich, ← RingHom.coe_pow,
        map_natCast]
      refine (norm_sub_le_max' _ _).trans (max_le ?_ le_rfl)
      rw [norm_ιb_teichmuller, map_pow, norm_p_tiltCompletion_eq_rpow]
      refine (small n (by omega)).trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by norm_num)
    have h4 := hk g n (by omega) fun j hj hj' => by
      have e : ‖ev p R C j ξ‖ = ‖(p : C)‖ := by
        rw [hξ, map_sub, map_sub, ev_teich, map_natCast, map_natCast, sub_eq_add_neg,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg, max_eq_right]
        · exact (small j hj).trans (pow_le_of_le_one h0.le h1.le two_ne_zero)
        · rw [norm_neg]
          exact ((small j hj).trans_lt (pow_lt_self_of_lt_one₀ h0 h1 one_lt_two)).ne
      refine le_of_mul_le_mul_left ?_ h0
      rw [← e, ← norm_mul, ← map_mul, e, ← pow_succ', ← sub_sub_cancel x (ξ * g), map_sub]
      exact (norm_sub_le_max' _ _).trans (max_le ((hx j (by omega) (by omega)).trans
        (pow_le_pow_of_le_one h0.le h1.le (by omega))) ((norm_ev_le j hg).trans
        (pow_le_pow_of_le_one h0.le h1.le (by omega))))
    rw [← sub_add_cancel x (ξ * g), iterate_map_add, sub_add_cancel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (le_max_of_le_left ((norm_fr_iterate_le n _).trans hgε)) ?_)
    rw [iterate_map_mul, norm_mul]
    refine (mul_le_mul h3 h4 (norm_nonneg _) hB0.le).trans ?_
    rw [mul_max_of_nonneg _ _ hB0.le]
    refine max_le_max (mul_le_of_le_one_left hε.le hB1.le) ?_
    have h5 : ‖sharp p R C (rt i ϖ)‖ ≤ ‖sharp p R C (rt (i + 1) ϖ)‖ ^ 2 := by
      rw [← tiltRoot_succ_pow₂ i ϖ, map_pow, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (norm_sharp_le _) hp.two_le
    rw [← mul_div_assoc, ← mul_assoc, ← pow_succ', div_le_div_iff₀ (pow_pos (hr _) 2)
      (pow_pos (hr _) 2), mul_assoc, mul_assoc, sq ‖sharp p R C (rt i ϖ)‖, ← mul_assoc ‖g‖,
      mul_comm ‖g‖]
    gcongr

theorem exists_near_cyclotomicPeriod_mul {h : ℕ} (hh : 0 < h) (a : ℤ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ w : B,
    Eig h a w → (∀ i < h, ‖ev p R C i w‖ ≤ ‖(p : C)‖ ^ k) →
      ∃ y, Eig h (a - h) y ∧ ‖w - tB p R C * y‖ ≤ ε := by
  have h1 : ‖(p : C)‖ < 1 := IsC.norm_p R
  have hp : (p : C) ≠ 0 := NeZero.ne _
  have h0 := norm_pos_iff.2 hp
  have hB0 := norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)
  have hB1 := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  obtain ha | ha := le_or_gt (h : ℤ) a
  · obtain ⟨c, hc⟩ := exists_eig_values (p := p) (R := R) (C := C) hh ha
    obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hB0.le hB1).mul_const
      c).eventually_lt tendsto_const_nhds (by rwa [zero_mul] : 0 * c < ε)).exists
    refine ⟨k, fun w hw hv => ?_⟩
    obtain ⟨u, hu, hn, e⟩ := hc (fun i => if i < h then ev p R C i w / p ^ k else 0) fun i => by
      split_ifs with hi
      · rw [norm_div, norm_pow, div_le_one (by positivity)]
        exact hv i hi
      · simp
    obtain ⟨y, hy, e'⟩ := (mem_frobeniusEigenspace.1 (sub_mem (mem_frobeniusEigenspace.2 hw)
      (mem_frobeniusEigenspace.2 (hu.p_mul k)))).exists_eq_cyclotomicPeriod_mul hh fun i hi => by
        rw [mem_fil_one (C := C), ← ev_apply, map_sub, map_mul, map_pow, map_natCast, ev_apply i u,
          e i hi, if_pos hi, mul_div_cancel₀ _ (pow_ne_zero _ hp), sub_self]
    refine ⟨y, hy, ?_⟩
    rw [← e', sub_sub_cancel, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans hk.le
  obtain ha0 | ha0 := lt_or_ge a 0
  · exact ⟨0, fun w hw _ => ⟨0, by simp [Eig], by simp [hw.eq_zero ha0, hε.le]⟩⟩
  lift a to ℕ using ha0
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) h1.le
  obtain ⟨k, hk⟩ := norm_fr_le_of_ev hϖ (h * 2) 0 (show 0 < ‖(p : B)‖ ^ (a * 2) * ε by positivity)
  refine ⟨k, fun w hw hv => ⟨0, by simp [Eig], ?_⟩⟩
  have h2 := hk w (h * 2) (by omega) fun j _ hj => by
    obtain hj' | hj' := lt_or_ge j h
    · exact hv j hj'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj'
      rw [hw.ev_add, norm_mul, zpow_natCast, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0.le h1.le)).trans
        (hv i (by omega))
  rw [hw.iterate 2, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, coe_pB_eq_p, norm_mul,
    norm_pow, show rt 0 ϖ = ϖ by simp [rt], hϖ, le_max_iff] at h2
  rw [mul_zero, sub_zero]
  obtain h2 | h2 := h2
  · exact le_of_mul_le_mul_left h2 (by positivity)
  have h3 : ‖(p : B)‖ ^ 2 = ‖(p : C)‖ ^ 3 := by
    rw [norm_p_tiltCompletion_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast]
    norm_num
  have h4 : ‖(p : B)‖ ^ (h * 2) ≤ ‖(p : B)‖ ^ (a * 2) * ‖(p : C)‖ ^ 3 := by
    rw [← h3, ← pow_add]
    exact pow_le_pow_of_le_one hB0.le hB1.le (by omega)
  rw [le_div_iff₀ (by positivity)] at h2
  have h5 : ‖w‖ ≤ ‖(p : C)‖ * ‖w‖ := by
    refine le_of_mul_le_mul_left ?_ (show 0 < ‖(p : B)‖ ^ (a * 2) * ‖(p : C)‖ ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg w)]
  nlinarith [norm_nonneg w]

include C in
theorem exists_mem_lat_of_mul {t : DeRhamPeriodRingPlus₂ p R} (ht : fil p R 1 = Ideal.span {t}) (k N : ℕ) :
    ∃ l, ∀ y, t * y ∈ lat p R l (N + 1) → y ∈ lat p R k N := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  obtain ⟨ξ, h0, hξ⟩ := exists_xi p R C
  rw [fil_eq_span C hξ, pow_one, Ideal.span_singleton_eq_span_singleton] at ht
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨l, b, hb⟩ := exists_iota_approx ((u⁻¹ : (DeRhamPeriodRingPlus₂ p R)ˣ) : DeRhamPeriodRingPlus₂ p R) N
  refine ⟨k + l, fun y ⟨a, ha⟩ => ?_⟩
  have hθ := (mem_fil_one (C := C)).1 (fil_anti (Nat.le_add_left 1 N) ha)
  have hp : (p : C) ≠ 0 := NeZero.ne _
  have hξ0 : theta p R C ξ = 0 := mem_kerTheta.1 (hξ ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1
    (hξ ▸ mem_kerTheta.2 (by simpa [hξ0, hp] using hθ) : a ∈ _)
  rw [← u.inv_mul_cancel_left y]
  refine mul_mem_lat ⟨b, by simpa using hb⟩ ⟨c, ?_⟩
  rw [fil_eq_span C hξ, Ideal.mem_span_singleton] at ha ⊢
  rwa [pow_succ', map_mul, mul_left_comm, mul_assoc, ← mul_sub, mul_dvd_mul_iff_left
    ((map_ne_zero_iff _ (iota_injective C)).2 h0)] at ha

theorem exists_near_cyclotomicPeriod_pow_mul {h : ℕ} (hh : 0 < h) (a : ℤ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ w : B, Eig h a w →
      (∀ i < h, ∃ b, jB p R C (fr^[i] w) - p ^ k * iota p R b ∈ fil p R N) →
        ∃ y, Eig h (a - N * h) y ∧ ‖w - tB p R C ^ N * y‖ ≤ ε := by
  induction N generalizing a ε with
  | zero => exact ⟨0, fun w hw _ => ⟨w, by simpa using hw, by simpa using hε.le⟩⟩
  | succ N ih =>
    have ht := norm_pos_iff.2 (period_tB_ne_zero (p := p) (R := R) (C := C))
    obtain ⟨-, -, -, -, -, hfil, -⟩ := (exists_cyclotomicPeriod_associated p R C).choose_spec
    obtain ⟨k, hk⟩ := ih (a - h) (div_pos hε ht)
    obtain ⟨l, hl⟩ := exists_mem_lat_of_mul (C := C) hfil k N
    obtain ⟨m, hm⟩ := exists_near_cyclotomicPeriod_mul (p := p) (R := R) (C := C) hh a (lt_min hε
      (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (l + h + (N + 1))))
    refine ⟨l + h + m, fun w hw hv => ?_⟩
    obtain ⟨y, hy, e⟩ := hm w hw fun i hi => ev_apply i w ▸ mem_lat_one.1
      (lat_anti (Nat.le_add_left m _) (Nat.le_add_left 1 N) (hv i hi))
    obtain ⟨y', hy', e'⟩ := hk y hy fun i hi => hl _ <| mem_lat_of_pow_mul (l := i) <| by
      have := sub_mem (lat_anti (show l + i ≤ _ by omega) le_rfl (hv i hi))
        (lat_anti (show l + i ≤ _ by omega) le_rfl (toDeRham_mem_lat_of_norm_le (N + 1)
          ((norm_fr_iterate_le i _).trans (e.trans (min_le_right _ _)))))
      rw [iterate_map_sub, map_sub, sub_sub_cancel, iterate_map_mul, eigenvector_cyclotomicPeriod i] at this
      simpa [mul_assoc, tB] using this
    refine ⟨y', by convert hy' using 1; push_cast; ring, ?_⟩
    rw [show w - tB p R C ^ (N + 1) * y' = w - tB p R C * y +
      tB p R C * (y - tB p R C ^ N * y') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e.trans (min_le_left _ _)) ?_)
    rwa [norm_mul, ← le_div_iff₀' ht]


end PeriodRingTheory

import Gln.PadicHodgeTheory.PeriodRings.GaussNormCompletion
import Gln.PadicHodgeTheory.PeriodRings.Logarithm
import Gln.PadicHodgeTheory.PeriodRings.TiltValuation
import Gln.PadicHodgeTheory.PeriodRings.CanonicalTopology

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

include R in
theorem rad_mem : ‖(p : C)‖₊ ^ (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ≥0) 1 :=
  ⟨NNReal.rpow_pos (nnnorm_pos.2 (NeZero.ne _)),
    NNReal.rpow_lt_one (IsC.norm_p (R := R)) (by norm_num)⟩

def rad : Set.Ioo (0 : ℝ≥0) 1 := ⟨_, rad_mem p R C⟩

abbrev BB : Type := GaussNormCompletionRing p (exists_tiltValuation p R C).choose_spec.1 (rad p R C)

local notation "B" => BB p R C

abbrev ιb : Ainf p R →+* B := ιB p _ _

theorem norm_p_tiltCompletion_eq_rpow : ‖(p : B)‖ = ‖(p : C)‖ ^ (3 / 2 : ℝ) := by
  rw [← map_natCast (ιb p R C), norm_ιB, WittGaussValuation.gaussValuation_p]
  simp [rad]

theorem isClosed_dvd {A : Type} [NormedCommRing A] [NormMulClass A] [CompleteSpace A] (a : A) :
    IsClosed {x | a ∣ x} := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rw [show {x | a ∣ x} = Set.range (a * ·) from Set.ext fun _ => exists_congr fun _ => eq_comm]
  refine (AntilipschitzWith.of_le_mul_dist (K := ‖a‖₊⁻¹) fun y z => ?_).isClosed_range
    (Ring.uniformContinuousConstSMul A |>.uniformContinuous_const_smul a)
  simp [dist_eq_norm, ← mul_sub, h0]

variable {p R C}

theorem norm_ιb_add_mul (s : PreTilt R p) (a : Ainf p R) :
    ‖ιb p R C (teichmuller p s + a * p)‖ = max ‖sharp p R C s‖ (‖(p : B)‖ * ‖ιb p R C a‖) := by
  rw [norm_ιB, norm_ιB, WittGaussValuation.gaussValuation_add_mul, (exists_tiltValuation p R C).choose_spec.2, norm_p_tiltCompletion_eq_rpow]
  simp [rad]

theorem norm_ιb_teichmuller (s : PreTilt R p) :
    ‖ιb p R C (teichmuller p s)‖ = ‖sharp p R C s‖ := by
  simpa using norm_ιb_add_mul (C := C) s 0

theorem norm_ιb_le (a : Ainf p R) : ‖ιb p R C a‖ ≤ 1 :=
  (norm_ιB a).trans_le (WittGaussValuation.gaussSup_le_one (exists_tiltValuation p R C).choose_spec.1 (rad p R C).2.2 a)

theorem norm_p_tiltCompletion_pos : 0 < ‖(p : B)‖ := norm_pos_iff.2 (isUnit_p_gaussCompletion ..).ne_zero

theorem norm_p_tiltCompletion_le : ‖(p : B)‖ ≤ ‖(p : C)‖ := by
  rw [norm_p_tiltCompletion_eq_rpow]
  exact Real.rpow_le_self_of_le_one (norm_nonneg _) (IsC.norm_p (R := R)).le (by norm_num)

theorem norm_p_tiltCompletion_lt_one : ‖(p : B)‖ < 1 := norm_p_tiltCompletion_le.trans_lt (IsC.norm_p (R := R))

theorem mem_pow_of_norm_le {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) {a : Ainf p R} {k : ℕ}
    (h : ‖ιb p R C a‖ ≤ ‖(p : B)‖ ^ k) :
    a ∈ (Ideal.span {(p : Ainf p R)} ⊔ Ideal.span {teichmuller p ϖ}) ^ k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨s, b, rfl⟩ := WittGaussValuation.exists_eq_teichmuller_add_mul a
    rw [norm_ιb_add_mul, max_le_iff, pow_succ', mul_le_mul_iff_right₀ norm_p_tiltCompletion_pos] at h
    refine add_mem ?_ ?_
    · obtain ⟨c, rfl⟩ : ϖ ^ (k + 1) ∣ s := dvd_of_norm_sharp_le (C := C) <| by
        rw [map_pow, hϖ, norm_pow]
        exact h.1.trans ((pow_succ' _ _).symm.trans_le
          (pow_le_pow_left₀ (norm_nonneg _) norm_p_tiltCompletion_le _))
      rw [map_mul, map_pow]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _)
    · rw [pow_succ]
      exact Ideal.mul_mem_mul (ih h.2) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

theorem iota_mem_lat {a : Ainf p R} {k m : ℕ} (h : ‖ιb p R C a‖ ≤ ‖(p : B)‖ ^ k) :
    (p : DeRhamPeriodRingPlus₂ p R) ^ m * iota p R a ∈ lat p R k m := by
  rcases le_total k m with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨p ^ j * a, by simp [pow_add, mul_assoc]⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  have hle : Ideal.span {(p : Ainf p R)} ⊔ Ideal.span {teichmuller p ϖ} ≤
      Ideal.span {(p : Ainf p R)} ⊔ kerTheta p R := by
    rw [kerTheta_eq_span_sub hϖ, sup_le_iff, Ideal.span_singleton_le_iff_mem (x := teichmuller p ϖ)]
    exact ⟨le_sup_left, Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton_self _, _,
      Ideal.mem_span_singleton_self _, add_sub_cancel _ _⟩⟩
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow
    (Ideal.pow_right_mono hle _ (mem_pow_of_norm_le hϖ h)))
  rw [Ideal.span_singleton_pow] at hb
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hb
  refine ⟨b, ?_⟩
  convert Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ m) ((iota_mem_fil C).2 hc) using 1
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

theorem mem_lat_of_pow_mul {y : DeRhamPeriodRingPlus₂ p R} {k l m : ℕ}
    (h : (p : DeRhamPeriodRingPlus₂ p R) ^ l * y ∈ lat p R (k + l) m) : y ∈ lat p R k m := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, mem_fil_of_pow_mul (k := l) ?_⟩
  convert ha using 1
  ring

variable (p R C) in
theorem exists_toDeRham : ∃ j : B →+* DeRhamPeriodRingPlus₂ p R, (∀ a, j (ιb p R C a) = iota p R a) ∧
    ∀ (x : B) (k m : ℕ), ‖x‖ ≤ ‖(p : B)‖ ^ k →
      ∃ a, (p : DeRhamPeriodRingPlus₂ p R) ^ m * j x - p ^ k * iota p R a ∈ fil p R m := by
  let f : B0 p (exists_tiltValuation p R C).choose_spec.1 (rad p R C) →+* DeRhamPeriodRingPlus₂ p R :=
    IsLocalization.Away.lift (p : Ainf p R) (g := iota p R) (by rw [map_natCast]; exact isUnit_p_deRhamPlus)
  let c : B0 p (exists_tiltValuation p R C).choose_spec.1 (rad p R C) →+* B :=
    UniformSpace.Completion.coeRingHom
  have hf (z) (k m : ℕ) (h : ‖c z‖ ≤ ‖(p : B)‖ ^ k) : (p : DeRhamPeriodRingPlus₂ p R) ^ m * f z ∈ lat p R k m := by
    obtain ⟨l, a, ha⟩ := IsLocalization.Away.surj (p : Ainf p R) z
    have h1 : c z * p ^ l = ιb p R C a := by
      have := congrArg c ha
      rwa [map_mul, map_pow, map_natCast, map_natCast] at this
    have h2 : f z * p ^ l = iota p R a := by simpa [f] using congrArg f ha
    refine mem_lat_of_pow_mul (l := l) ?_
    rw [mul_left_comm, mul_comm _ (f z), h2]
    refine iota_mem_lat (C := C) ?_
    rw [← h1, norm_mul, norm_pow, pow_add]
    gcongr
  obtain ⟨j, hj, hc⟩ := exists_extend C f fun n =>
    ⟨_, pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (n + n), fun z hz =>
      mem_lat_of_pow_mul (hf z _ _ ((UniformSpace.Completion.norm_coe z).trans_lt hz).le)⟩
  refine ⟨j, fun a => (hj _).trans (IsLocalization.Away.lift_eq ..), fun x k m hx => ?_⟩
  obtain ⟨ε, h0, hε⟩ := Metric.eventually_nhds_iff.1 (hc (max k m))
  obtain ⟨z, hz⟩ := (show DenseRange c from UniformSpace.Completion.denseRange_coe).exists_dist_lt x
    (lt_min h0 (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) k))
  rw [lt_min_iff, dist_eq_norm] at hz
  have h1 : ‖c z‖ ≤ ‖(p : B)‖ ^ k := by
    rw [← sub_sub_cancel x (c z), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ((norm_neg _).trans_le hz.2.le))
  have h2 := lat_anti (le_max_left k m) (le_max_right k m) (hε ((dist_zero_right _).trans_lt hz.1))
  have := add_mem (nsmul_mem h2 (p ^ m)) (hf z k m h1)
  have e : j (x - c z) = j x - f z := (map_sub j x _).trans (congrArg _ (hj z))
  rwa [e, nsmul_eq_mul, Nat.cast_pow, ← mul_add, sub_add_cancel] at this

variable (p R C) in
def jB : B →+* DeRhamPeriodRingPlus₂ p R := (exists_toDeRham p R C).choose

theorem toDeRham_apply_Ainf (a : Ainf p R) : jB p R C (ιb p R C a) = iota p R a :=
  (exists_toDeRham p R C).choose_spec.1 a

theorem toDeRham_mem_lat_of_norm_le {x : B} {k : ℕ} (m : ℕ) (h : ‖x‖ ≤ ‖(p : B)‖ ^ (k + m)) :
    jB p R C x ∈ lat p R k m :=
  mem_lat_of_pow_mul ((exists_toDeRham p R C).choose_spec.2 x _ m h)

theorem exists_pow_mul_near (x : B) (k : ℕ) : ∃ (l : ℕ) (z : B) (a : Ainf p R),
    (p : B) ^ l * z = ιb p R C a ∧ ‖x - z‖ ≤ ‖(p : B)‖ ^ k := by
  obtain ⟨l, a, h⟩ := exists_ιB_near x (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) k)
  refine ⟨l, _, a, ?_, h.le⟩
  rw [← mul_assoc]
  exact (congrArg (· * _) (pB p _ _ ^ l).mul_inv).trans (one_mul _)

theorem dvd_of_toDeRham_mem_fil_one {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) {x : B}
    (hx : jB p R C x ∈ fil p R 1) : ιb p R C ξ ∣ x := by
  refine (isClosed_dvd _).closure_subset <| Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))
    obtain ⟨l, z, a, ha, hz⟩ := exists_pow_mul_near x (k + 1)
    obtain ⟨b, hb⟩ := toDeRham_mem_lat_of_norm_le 1 hz
    have h1 : a + p ^ (l + k) * b ∈ kerTheta p R := by
      rw [← pow_one (kerTheta p R), ← iota_mem_fil C]
      convert Ideal.mul_mem_left _ ((p : DeRhamPeriodRingPlus₂ p R) ^ l) (sub_mem hx hb) using 1
      have := congrArg (jB p R C) ha
      simp only [map_add, map_mul, map_pow, map_natCast, map_sub, toDeRham_apply_Ainf] at this ⊢
      rw [← this]
      ring
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (h ▸ h1)
    obtain ⟨u, hu⟩ := ((isUnit_p_gaussCompletion p (exists_tiltValuation p R C).choose_spec.1 (rad p R C)).pow l).exists_left_inv
    refine ⟨_, ⟨u * ιb p R C c, rfl⟩, lt_of_le_of_lt ?_ hk⟩
    have e : ιb p R C ξ * (u * ιb p R C c) = z + p ^ k * ιb p R C b := by
      have := congrArg (ιb p R C) hc
      simp only [map_add, map_mul, map_pow, map_natCast, ← ha] at this
      linear_combination -u * this + (z + p ^ k * ιb p R C b) * hu
    rw [dist_eq_norm, e, ← sub_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz.trans ?_) ?_)
    · exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_tiltCompletion_lt_one.le k.le_succ
    · rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_ιb_le b)

theorem pow_dvd_of_toDeRham_mem_fil {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) {x : B} {m : ℕ}
    (hx : jB p R C x ∈ fil p R m) : ιb p R C ξ ^ m ∣ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨y, rfl⟩ := ih (fil_anti m.le_succ hx)
    have := isDomain_deRhamPlus (p := p) (R := R) C
    obtain ⟨ξ', h0, h'⟩ := exists_xi p R C
    have h0 : iota p R ξ ≠ 0 := by
      rw [map_ne_zero_iff _ (iota_injective C)]
      rintro rfl
      exact h0 (by simpa [h] using h'.symm)
    rw [fil_eq_span C h, Ideal.mem_span_singleton, map_mul, map_pow, toDeRham_apply_Ainf, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ h0)] at hx
    rw [pow_succ]
    refine mul_dvd_mul_left _ (dvd_of_toDeRham_mem_fil_one h ?_)
    rwa [fil_eq_span C h, pow_one, Ideal.mem_span_singleton]

theorem isUnit_fr_xi {ξ : Ainf p R} (h : kerTheta p R = Ideal.span {ξ}) :
    IsUnit (ιb p R C (frobenius ξ)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  have := isDomain_tilt (p := p) (R := R) C
  rw [kerTheta_eq_span_sub hϖ, Ideal.span_singleton_eq_span_singleton] at h
  rw [← ((h.map WittVector.frobenius).map (ιb p R C)).isUnit_iff]
  have hp := isUnit_p_gaussCompletion p (exists_tiltValuation p R C).choose_spec.1 (rad p R C)
  have e : ιb p R C (frobenius (teichmuller p ϖ - p)) =
      -((hp.unit : B) - ιb p R C (teichmuller p (ϖ ^ p))) := by
    simp [frobenius_eq_map_frobenius, frobenius_def]
  rw [e, IsUnit.neg_iff, sub_eq_add_neg]
  refine (hp.unit.add _ ?_).isUnit
  have h1 : ‖((hp.unit⁻¹ : (B)ˣ) : B)‖⁻¹ = ‖(p : B)‖ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← norm_mul, hp.val_inv_mul, norm_one]
  rw [h1, norm_neg, norm_ιb_teichmuller, map_pow, hϖ, norm_pow, norm_p_tiltCompletion_eq_rpow, ← Real.rpow_natCast]
  refine Real.rpow_lt_rpow_of_exponent_gt (norm_pos_iff.2 (NeZero.ne _)) (IsC.norm_p (R := R)) ?_
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  linarith

theorem toDeRham_injective₂ : Function.Injective (jB p R C) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  obtain ⟨N, -, -, -, hξ, -, -, h0, hc⟩ :=
    exists_nrm (p := p) (hv := (exists_tiltValuation p R C).choose_spec.1) (ρ := rad p R C)
  set q := ‖(p : C)‖₊
  have hq : 0 < q := nnnorm_pos.2 (NeZero.ne _)
  have hq1 : q < 1 := IsC.norm_p (R := R)
  have hN (P) (hP : 1 ≤ P) : N P (ιb p R C (teichmuller p ϖ - p)) = q ^ min P (3 / 2 : ℝ) := by
    have := hξ P hP ϖ (-1)
    rw [neg_one_mul, ← sub_eq_add_neg, (exists_tiltValuation p R C).choose_spec.2, hϖ] at this
    rw [this, map_neg, map_one, Valuation.map_neg, map_one, mul_one]
    exact (Antitone.map_min (f := fun t : ℝ => q ^ t) fun _ _ =>
      NNReal.rpow_le_rpow_of_exponent_ge hq hq1.le).symm
  refine h0 (3 / 2) (by norm_num) x (pow_eq_zero_iff two_ne_zero |>.1 (le_zero_iff.1 ?_))
  have lim := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (NNReal.rpow_lt_one hq1 one_half_pos)).mul_const (N 1 x * N 2 x)
  rw [zero_mul] at lim
  refine ge_of_tendsto' lim fun m => ?_
  obtain ⟨y, rfl⟩ := pow_dvd_of_toDeRham_mem_fil (kerTheta_eq_span_sub hϖ) (m := m) (hx ▸ zero_mem _ :
    jB p R C x ∈ _)
  have hy := pow_le_pow_left' (hc 1 2 (1 / 2) le_rfl one_le_two (by norm_num) (by norm_num) y) 2
  have e (r : ℝ≥0) : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [one_div, ← Nat.cast_ofNat, NNReal.rpow_inv_natCast_pow _ two_ne_zero]
  norm_num only at hy
  rw [mul_pow, e, e] at hy
  simp only [map_mul, map_pow, hN _ le_rfl, hN _ one_le_two, hN (3 / 2) (by norm_num)]
  have e' : (q ^ min (3 / 2) (3 / 2 : ℝ)) ^ 2 =
      q ^ (1 / 2 : ℝ) * (q ^ min 1 (3 / 2 : ℝ) * q ^ min 2 (3 / 2 : ℝ)) := by
    rw [sq, ← NNReal.rpow_add hq.ne', ← NNReal.rpow_add hq.ne', ← NNReal.rpow_add hq.ne']
    norm_num
  rw [mul_pow, pow_right_comm, e', mul_pow, mul_pow, mul_mul_mul_comm _ (N 1 y), mul_assoc]
  gcongr

theorem exists_pdEnv_of_norm_le {a : Ainf p R} {k : ℕ} (h : ‖ιb p R C a‖ ≤ ‖(p : B)‖ ^ k) :
    ∃ e ∈ pdEnv p R, iota p R (frobenius a) = p ^ k * e := by
  obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  let f : Ainf p R →+* pdEnv p R :=
    ((iota p R).comp WittVector.frobenius).codRestrict _ fun _ => iota_mem_pdEnv _
  have hle : Ideal.span {(p : Ainf p R)} ⊔ Ideal.span {teichmuller p ϖ} ≤
      (Ideal.span {(p : pdEnv p R)}).comap f := by
    simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast,
      Ideal.mem_span_singleton, dvd_refl, true_and]
    have pp : p.Prime := Fact.out
    obtain ⟨c, hc⟩ := exists_add_pow_prime_eq pp (teichmuller p ϖ - p) (p : Ainf p R)
    obtain ⟨n, hn⟩ := Nat.dvd_factorial pp.pos le_rfl
    let y := qp p R (p.factorial : ℚ_[p])⁻¹ * iota p R (teichmuller p ϖ - p) ^ p
    have hy : (p.factorial : DeRhamPeriodRingPlus₂ p R) * y = iota p R (teichmuller p ϖ - p) ^ p := by
      rw [← mul_assoc, ← map_natCast (qp p R), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 p.factorial_ne_zero)]
      simp
    have hm : y ∈ pdEnv p R := Subring.subset_closure (.inr ⟨_, by
      rw [kerTheta_eq_span_sub hϖ]
      exact Ideal.mem_span_singleton_self _, p, hy⟩)
    refine ⟨n * ⟨y, hm⟩ + ⟨_, iota_mem_pdEnv ((p : Ainf p R) ^ (p - 1) + (teichmuller p ϖ - p : Ainf p R) * (p : Ainf p R) * c)⟩,
      Subtype.ext ?_⟩
    have e : (f (teichmuller p ϖ) : DeRhamPeriodRingPlus₂ p R) = iota p R (teichmuller p ϖ ^ p) := by
      simp [f, frobenius_eq_map_frobenius, frobenius_def]
    rw [sub_add_cancel] at hc
    rw [hn, Nat.cast_mul] at hy
    rw [e, hc]
    have h1 : (p : DeRhamPeriodRingPlus₂ p R) ^ p = p * p ^ (p - 1) := (mul_pow_sub_one pp.ne_zero _).symm
    simp only [map_add, map_mul, map_pow, map_natCast, ← hy, h1]
    push_cast
    ring
  have := Ideal.le_comap_pow f k (Ideal.pow_right_mono hle k (mem_pow_of_norm_le hϖ h))
  rw [Ideal.mem_comap, Ideal.span_singleton_pow] at this
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 this
  exact ⟨e, e.2, (congrArg Subtype.val he).trans (by simp)⟩

theorem toDeRham_frobenius_mem_Acris {x : B} (hx : ‖x‖ ≤ 1) : jB p R C (fr x) ∈ Acris p R := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have hp := norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C)
  have key (z : B) (hz : ∃ l a, (p : B) ^ l * z = ιb p R C a) (k : ℕ) (h : ‖z‖ ≤ ‖(p : B)‖ ^ k) :
      ∃ e ∈ pdEnv p R, jB p R C (fr z) = p ^ k * e := by
    obtain ⟨l, a, ha⟩ := hz
    obtain ⟨e, he, h1⟩ := exists_pdEnv_of_norm_le (C := C) (a := a) (k := l + k) (by
      rw [← ha, norm_mul, norm_pow, pow_add]
      gcongr)
    refine ⟨e, he, mul_left_cancel₀ (isUnit_p_deRhamPlus.pow l).ne_zero ?_⟩
    rw [← mul_assoc, ← pow_add, ← h1, ← toDeRham_apply_Ainf (C := C), ← fr_ιB, ← ha]
    simp
  choose l z a ha hz using exists_pow_mul_near x
  have sub (u v w : B) (r) (h : ‖u - v‖ ≤ r) (h' : ‖u - w‖ ≤ r) : ‖w - v‖ ≤ r := by
    rw [← sub_add_sub_cancel w u v]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_sub_rev u w ▸ h') h)
  refine ⟨fun k => jB p R C (fr (z k)), fun k => ?_, fun k => ?_, fun m n => ?_⟩
  · obtain ⟨e, he, h⟩ := key _ ⟨_, _, ha k⟩ 0 (by
      simpa using sub x 0 (z k) 1 (by simpa) ((hz k).trans (pow_le_one₀ (norm_nonneg _) hp.le)))
    simpa [h]
  · rw [← map_sub, ← map_sub]
    refine key _ ⟨l (k + 1) + l k, p ^ l k * a (k + 1) - p ^ l (k + 1) * a k, ?_⟩ k
      (sub x _ _ _ (hz k) ((hz _).trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le k.le_succ)))
    simp only [map_sub, map_mul, map_pow, map_natCast, ← ha]
    ring
  · filter_upwards [eventually_ge_atTop (n + m)] with k hk
    rw [← map_sub, ← map_sub]
    exact toDeRham_mem_lat_of_norm_le m ((norm_fr_le _).trans
      ((hz k).trans (pow_le_pow_of_le_one (norm_nonneg _) hp.le hk)))

theorem toDeRham_frobenius_mem_Bcris (x : B) : toB p R (jB p R C (fr x)) ∈ Bcris p R := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))).mul_const ‖x‖).eventually_le_const
      (u := 1) (by simp) |>.exists
  have h := toDeRham_frobenius_mem_Acris (x := (p : B) ^ k * x) (by rwa [norm_mul, norm_pow])
  have e : jB p R C (fr x) = qp p R ((p : ℚ_[p]) ^ k)⁻¹ * jB p R C (fr ((p : B) ^ k * x)) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, ← mul_assoc,
      ← map_natCast (qp p R), ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), map_one,
      one_mul]
  rw [e, map_mul]
  exact mul_mem (toB_qp_mem_Bcris C _) (Subring.subset_closure (.inl ⟨_, h, rfl⟩))

omit [Fact (¬ IsUnit (p : R))] in
theorem pow_sub_eq_prod {S : Type} [CommRing S] [CharP S p] (s : S) :
    s ^ p - s = ∏ i : ZMod p, (s - ZMod.castHom (dvd_refl p) S i) := by
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (p := (Polynomial.X ^ Fintype.card (ZMod p) - Polynomial.X : Polynomial (ZMod p)))
    (Polynomial.monic_X_pow_sub (by simpa using (Fact.out : p.Prime).one_lt)) (by
      rw [FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]
      rfl)
  rw [FiniteField.roots_X_pow_card_sub_X, ← Finset.prod_eq_multiset_prod, ZMod.card] at h
  simpa [Polynomial.eval₂_finsetProd] using
    (congrArg (Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) S) s) h).symm

variable (p R C) in
theorem exists_padicToTiltCompletion : ∃ q : ℚ_[p] →+* B, Continuous q ∧ (∀ x, jB p R C (q x) = qp p R x) ∧
    (∀ x, fr (q x) = q x) ∧ ∀ y, fr y = y → y ∈ q.range := by
  have hp := isUnit_p_gaussCompletion p (exists_tiltValuation p R C).choose_spec.1 (rad p R C)
  let w := WittVector.map (p := p) (ZMod.castHom (dvd_refl p) (PreTilt R p))
  let z : ℤ_[p] →+* B := (ιb p R C).comp (w.comp (WittVector.equiv p).symm.toRingHom)
  let q : ℚ_[p] →+* B := IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := z) fun y => by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero y), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map _).mul (hp.pow _)
  have hq (x : ℤ_[p]) : q x = z x := IsLocalization.lift_eq _ x
  have ext {T : Type} [CommRing T] {f g : ℚ_[p] →+* T} (h : ∀ x : ℤ_[p], f x = g x) (x) :
      f x = g x :=
    DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext h)) x
  refine ⟨q, ?_, ext (f := (jB p R C).comp q) fun x => ?_, ext (f := fr.comp q) fun x => ?_,
    fun y hy => ?_⟩
  · refine continuous_of_tendsto_nhds_zero q (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))
    have h0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    filter_upwards [Metric.closedBall_mem_nhds 0 (norm_pos_iff.2 h0)] with x hx
    rw [mem_closedBall_zero_iff] at hx
    let u : ℤ_[p] := ⟨x / p ^ k, by
      rw [norm_div]
      exact div_le_one_of_le₀ hx (norm_nonneg _)⟩
    rw [← mul_div_cancel₀ x h0, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity)
      ((congrArg norm (hq u)).trans_le (norm_ιb_le _))).trans_lt hk
  · rw [RingHom.comp_apply, hq, qp_coe_eq_zp]
    exact toDeRham_apply_Ainf _
  · rw [RingHom.comp_apply, hq]
    refine (fr_ιB _).trans (congrArg (ιb p R C) ?_)
    ext n
    rw [coeff_frobenius_charP, RingHom.comp_apply, map_coeff, ← map_pow, ZMod.pow_card]
  · have := isDomain_tilt (p := p) (R := R) C
    obtain ⟨k, a, ha, hk⟩ := Eig.exists_of_zero one_pos (x := y) (by simpa [Eig]) fun s hs => by
      rw [pow_one, pow_sub_eq_prod, map_prod, map_prod] at hs
      by_contra! h
      refine hs.not_ge (Finset.one_le_prod' fun i _ => h _ ?_)
      rw [pow_one, ← map_pow, ZMod.pow_card]
    have hb (n) : ∃ i, ZMod.castHom (dvd_refl p) (PreTilt R p) i = a.coeff n := by
      have := ha n
      rw [pow_one, ← sub_eq_zero, pow_sub_eq_prod, Finset.prod_eq_zero_iff] at this
      exact this.imp fun i hi => (sub_eq_zero.1 hi.2).symm
    choose b hb using hb
    have e : q (WittVector.equiv p (WittVector.mk p b)) = ιb p R C a := by
      rw [hq]
      refine congrArg (ιb p R C) ?_
      ext n : 1
      simpa [w] using hb n
    refine ⟨WittVector.equiv p (WittVector.mk p b) / p ^ k, (hp.pow k).mul_left_cancel ?_⟩
    rw [hk, ← map_natCast q, ← map_pow, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _)),
      e]

variable (p R C) in
def padicToTiltCompletion : ℚ_[p] →+* B := (exists_padicToTiltCompletion p R C).choose

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G C] [IsAct G R C]

variable (p R C G) in
theorem exists_tiltCompletion_action : ∃ a : G →* (B ≃+* B), (∀ g x, ‖a g x‖ = ‖x‖) ∧
    ∀ g x, a g (ιb p R C x) = ιb p R C (ainfMap p R (MulSemiringAction.toRingHom G R g) x) := by
  have hv := (exists_tiltValuation p R C).choose_spec
  choose a ha hn using fun g : G => exists_gaussCompletion_map (p := p) (hv := hv.1) (ρ := rad p R C) hv.1
    (MulSemiringAction.toRingHom G (PreTilt R p) g) fun x => by
      rw [hv.2, hv.2]
      exact ((congrArg norm (sharp_tiltMap g x)).trans (IsAct.norm_smul (R := R) g _)).le
  have hc (g) : Continuous (a g) := AddMonoidHomClass.continuous_of_bound (a g) 1 (by simpa using hn g)
  have h1 : a 1 = .id _ := gaussCompletion_ringHom_ext (hc _) continuous_id fun x => by
    rw [ha]
    exact congrArg _ (WittVector.ext fun n => one_smul G _)
  have hm (g h) : a (g * h) = (a g).comp (a h) :=
    gaussCompletion_ringHom_ext (hc _) ((hc _).comp (hc _)) fun x => by
      rw [RingHom.comp_apply, ha, ha, ha]
      exact congrArg _ (WittVector.ext fun n => mul_smul g h _)
  have hi (g) : (a g⁻¹).comp (a g) = .id _ := by rw [← hm, inv_mul_cancel, h1]
  refine ⟨MonoidHom.mk' (fun g => .ofRingHom (a g) (a g⁻¹) (by simpa using hi g⁻¹) (hi g))
    fun g h => RingEquiv.ext fun x => DFunLike.congr_fun (hm g h) x, fun g x => (hn g x).antisymm ?_, ha⟩
  exact (congrArg norm (DFunLike.congr_fun (hi g) x)).symm.trans_le (hn _ _)

instance : MulSemiringAction G B := MulSemiringAction.compHom _ (exists_tiltCompletion_action p R C G).choose

theorem norm_smul_tiltCompletion (g : G) (x : B) : ‖g • x‖ = ‖x‖ := (exists_tiltCompletion_action p R C G).choose_spec.1 g x

theorem smul_ιb (g : G) (a : Ainf p R) :
    g • ιb p R C a = ιb p R C (WittVector.map (MulSemiringAction.toRingHom G _ g) a) :=
  (exists_tiltCompletion_action p R C G).choose_spec.2 g a

theorem continuous_const_smul_tiltCompletion (g : G) : Continuous fun x : B => g • x :=
  AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G B g) 1 fun x => by
    simp [norm_smul_tiltCompletion]

theorem fr_smul (g : G) (x : B) : fr (g • x) = g • fr x := by
  have hf : Continuous (fr : B →+* B) :=
    AddMonoidHomClass.continuous_of_bound fr 1 fun x => by simpa using norm_fr_le x
  refine DFunLike.congr_fun (gaussCompletion_ringHom_ext (f := fr.comp (MulSemiringAction.toRingHom G B g))
    (g := (MulSemiringAction.toRingHom G B g).comp fr) (hf.comp (continuous_const_smul_tiltCompletion g))
    ((continuous_const_smul_tiltCompletion g).comp hf) fun a => ?_) x
  simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, smul_ιb, fr_ιB]
  exact congrArg _ (WittVector.ext fun n => by simp)

theorem toDeRham_smul₂ (g : G) (x : B) : jB p R C (g • x) = deRhamPlusAction p R g (jB p R C x) := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  refine sub_eq_zero.1 (eq_zero_of_mem_lat C fun n => ?_)
  obtain ⟨l, z, a, ha, hz⟩ := exists_pow_mul_near x (n + n)
  have e : jB p R C (g • z) = deRhamPlusAction p R g (jB p R C z) := by
    refine (isUnit_p_deRhamPlus.pow l).mul_left_cancel ?_
    have h1 := congrArg (fun y => jB p R C (g • y)) ha
    have h2 := congrArg (fun y => deRhamPlusAction p R g (jB p R C y)) ha
    simp only [smul_ιb, toDeRham_apply_Ainf, deRhamPlusAction_iota, smul_mul', smul_pow', map_mul, map_pow, map_natCast,
      show g • (p : B) = p from map_natCast (MulSemiringAction.toRingHom G B g) p] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨b, hb⟩ := toDeRham_mem_lat_of_norm_le n hz
  have h2 : deRhamPlusAction p R g (jB p R C (x - z)) ∈ lat p R n n :=
    ⟨_, by simpa only [map_sub, map_mul, map_pow, map_natCast, deRhamPlusAction_iota] using deRhamPlusAction_mem_fil g hb⟩
  convert sub_mem (toDeRham_mem_lat_of_norm_le n ((norm_smul_tiltCompletion g _).trans_le hz)) h2 using 1
  simp only [smul_sub, map_sub, e]
  ring

end PeriodRingTheory

import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod
import Gln.PadicHodgeTheory.DeRham.PeriodRings.PrincipalCompletion

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace BdRAux

variable (p) in
def omegaP : AinfP p := algebraMap (Ainf p) (AinfP p) (omega p)

theorem kerThetaP_eq : kerThetaP p = Ideal.span {omegaP p} := by
  have : kerTheta p = Ideal.span {omega p} := by
    ext a
    rw [← ker_theta, RingHom.mem_ker, theta_eq_zero_iff, Ideal.mem_span_singleton]
  rw [kerThetaP, this, Ideal.map_span, Set.image_singleton, omegaP]

theorem isUnit_toInterval_p : IsUnit (ainfToRobbaInterval p (p : Ainf p)) := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p))]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map _

theorem isUnit_p_ainfInvertP : IsUnit (p : AinfP p) := by
  rw [← map_natCast (algebraMap (Ainf p) (AinfP p))]
  exact IsLocalization.Away.algebraMap_isUnit _

variable (p) in
def fP : AinfP p →+* ExtendedRobbaInterval p := IsLocalization.Away.lift (p : Ainf p) isUnit_toInterval_p

theorem fP_algebraMap (a : Ainf p) : fP p (algebraMap (Ainf p) (AinfP p) a) = ainfToRobbaInterval p a :=
  IsLocalization.Away.lift_eq _ _ _

def gP (g : PadicAbsoluteGaloisGroup₃ p) : AinfP p →+* AinfP p :=
  IsLocalization.Away.lift (p : Ainf p) (g := (algebraMap (Ainf p) (AinfP p)).comp (WittVector.map (flatMap g)))
    (by rw [map_natCast]; exact isUnit_p_ainfInvertP)

theorem gP_algebraMap_eq_wittVector_map (g : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) :
    gP g (algebraMap (Ainf p) (AinfP p) a) = algebraMap (Ainf p) (AinfP p) (WittVector.map (flatMap g) a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem ringHom_ext_ainfInvertP {S : Type} [CommRing S] {f g : AinfP p →+* S}
    (h : ∀ a, f (algebraMap (Ainf p) (AinfP p) a) = g (algebraMap (Ainf p) (AinfP p) a)) (x : AinfP p) :
    f x = g x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p)) (RingHom.ext h)) x

theorem omega_dvd_map (g : PadicAbsoluteGaloisGroup₃ p) : omega p ∣ WittVector.map (flatMap g) (omega p) := by
  rw [← theta_eq_zero_iff, theta_map_gal, theta_eq_zero_iff.2 dvd_rfl, map_zero]

theorem omega_dvd_galois_omega (g : PadicAbsoluteGaloisGroup₃ p) : omegaP p ∣ gP g (omegaP p) := by
  rw [omegaP, gP_algebraMap_eq_wittVector_map]
  exact map_dvd _ (omega_dvd_map g)

theorem lift_algebraMap {g : PadicAbsoluteGaloisGroup₃ p} {φ : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p} (h : IsLift g φ) (x : AinfP p) :
    φ (algebraMap (AinfP p) (DeRhamPeriodRingPlus p) x) = algebraMap (AinfP p) (DeRhamPeriodRingPlus p) (gP g x) :=
  ringHom_ext_ainfInvertP (f := φ.comp (algebraMap (AinfP p) (DeRhamPeriodRingPlus p))) (g := (algebraMap (AinfP p) (DeRhamPeriodRingPlus p)).comp (gP g))
    (fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, gP_algebraMap_eq_wittVector_map]; exact h a) x

theorem smul_fP (g : PadicAbsoluteGaloisGroup₃ p) (x : AinfP p) : g • fP p x = fP p (gP g x) :=
  ringHom_ext_ainfInvertP (f := (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g).comp (fP p)) (g := (fP p).comp (gP g))
    (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, gP_algebraMap_eq_wittVector_map, fP_algebraMap, fP_algebraMap]
      exact robbaIntervalMap_toInterval (.gal g) a) x

theorem fP_omegaP : fP p (omegaP p) = ainfToRobbaInterval p (omega p) := fP_algebraMap _

theorem period_t_mem_nonZeroDivisors : tI p ∈ nonZeroDivisors (ExtendedRobbaInterval p) := by
  obtain ⟨c, -, -, h⟩ := exists_period_bound (p := p)
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  have := h b
  rw [hb, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

theorem fP_omegaP_regular : fP p (omegaP p) ∈ nonZeroDivisors (ExtendedRobbaInterval p) := by
  obtain ⟨u, hu⟩ := associated_period_omega (p := p)
  rw [fP_omegaP, ← hu]
  exact mul_mem period_t_mem_nonZeroDivisors u.isUnit.mem_nonZeroDivisors

theorem omegaP_regular : omegaP p ∈ nonZeroDivisors (AinfP p) := by
  refine IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : Ainf p)) (AinfP p)
    (mem_nonZeroDivisors_of_ne_zero fun h => res_period_ne_zero (p := p) ?_)
  have := associated_period_omega (p := p)
  rw [h, map_zero, associated_zero_iff_eq_zero] at this
  rw [this, map_zero]

theorem thetaI_fP_eq_zero_iff {x : AinfP p} : thetaI p (fP p x) = 0 ↔ omegaP p ∣ x := by
  constructor
  · intro h
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : Ainf p) x
    have h1 : theta p a = 0 := by
      rw [← thetaInterval_toInterval, ← fP_algebraMap, ← ha, map_mul, map_mul, h, zero_mul]
    have h2 : omegaP p ∣ x * algebraMap (Ainf p) (AinfP p) p ^ n := by
      rw [ha]
      exact map_dvd _ (theta_eq_zero_iff.1 h1)
    exact ((IsLocalization.Away.algebraMap_isUnit (p : Ainf p)).pow n).dvd_mul_right.1 h2
  · intro h
    rw [thetaI_eq_zero_iff, ← fP_omegaP]
    exact map_dvd _ h

theorem exists_thetaI_fP (c : ℂ_[p]) : ∃ x, thetaI p (fP p x) = c := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ hp
  have le : ‖(p : ℂ_[p]) ^ n * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_p_C, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hn.le
  obtain ⟨y, hy⟩ := exists_sharp_eq le
  obtain ⟨u, hu⟩ := (isUnit_p_ainfInvertP (p := p)).exists_left_inv
  refine ⟨u ^ n * algebraMap (Ainf p) (AinfP p) (WittVector.teichmuller p y), ?_⟩
  have h1 : thetaI p (fP p u) * p = 1 := by
    have := congrArg (fun z => thetaI p (fP p z)) hu
    simpa only [map_mul, map_natCast, map_one] using this
  rw [map_mul, map_mul, fP_algebraMap, thetaInterval_toInterval, theta_teichmuller, hy, map_pow, map_pow, ← mul_assoc,
    ← mul_pow, h1, one_pow, one_mul]

theorem dense_fP (b : ExtendedRobbaInterval p) (k : ℕ) : ∃ a, fP p (omegaP p) ^ k ∣ b - fP p a := by
  refine dense_of_one (fP p) (fun b => ?_) b k
  obtain ⟨a, ha⟩ := exists_thetaI_fP (thetaI p b)
  exact ⟨a, by rw [fP_omegaP, ← thetaI_eq_zero_iff, map_sub, ha, sub_self]⟩

theorem cont_fP (k : ℕ) (a : AinfP p) (h : fP p (omegaP p) ^ k ∣ fP p a) : omegaP p ^ k ∣ a :=
  cont_of_one (fP p) fP_omegaP_regular
    (fun a h => thetaI_fP_eq_zero_iff.1 (thetaI_eq_zero_iff.2 (by rwa [← fP_omegaP]))) k a h

theorem exists_theta_deRhamPeriodRingPlus : ∃ θ : DeRhamPeriodRingPlus p →+* ℂ_[p],
    ∀ a, θ (algebraMap (AinfP p) (DeRhamPeriodRingPlus p) a) = thetaI p (fP p a) := by
  refine ⟨(Ideal.Quotient.lift (kerThetaP p ^ 1) ((thetaI p).toRingHom.comp (fP p)) fun a ha => ?_).comp
    (AdicCompletion.evalₐ (kerThetaP p) 1).toRingHom, fun a => ?_⟩
  · rw [mem_pow_iff kerThetaP_eq, pow_one] at ha
    exact thetaI_fP_eq_zero_iff.2 ha
  · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe (AdicCompletion.evalₐ (kerThetaP p) 1), RingHom.coe_coe,
      evalₐ_algebraMap, Ideal.Quotient.lift_mk]
    rfl

theorem exists_eq_add (x : DeRhamPeriodRingPlus p) : ∃ a y,
    x = algebraMap (AinfP p) (DeRhamPeriodRingPlus p) a + algebraMap (AinfP p) (DeRhamPeriodRingPlus p) (omegaP p) * y := by
  obtain ⟨a, y, h⟩ := exists_near kerThetaP_eq x 1
  exact ⟨a, y, by linear_combination h⟩

end BdRAux

open BdRAux

theorem existsUnique_lift (g : PadicAbsoluteGaloisGroup₃ p) : ∃! φ, IsLift g φ := by
  obtain ⟨φ, hφ⟩ := exists_hom kerThetaP_eq (algebraMap (AinfP p) (DeRhamPeriodRingPlus p)) (gP g) (exists_near kerThetaP_eq)
    fun k a h => (pow_dvd_pow_of_dvd (omega_dvd_galois_omega g) k).trans
      (by rw [← map_pow]; exact map_dvd _ (dvd_of_dvd kerThetaP_eq h))
  refine ⟨φ, fun a => (hφ _).trans (congrArg _ (gP_algebraMap_eq_wittVector_map g a)), fun ψ hψ => ?_⟩
  refine hom_ext kerThetaP_eq (algebraMap (AinfP p) (DeRhamPeriodRingPlus p)) (exists_near kerThetaP_eq)
    (fun a => by rw [lift_algebraMap hψ, hφ]) ?_
  rw [lift_algebraMap hψ]
  exact map_dvd _ (omega_dvd_galois_omega g)

variable (p) in
theorem exists_hom_to_deRhamPeriodRingPlus : ∃ (j : ExtendedRobbaInterval p →+* DeRhamPeriodRingPlus p) (θ : DeRhamPeriodRingPlus p →+* ℂ_[p]), (∀ a, j (ainfToRobbaInterval p a) = iota p a) ∧
    (∀ b, θ (j b) = thetaI p b) ∧ RingHom.ker θ = filOne p ∧ filOne p = Ideal.span {j (tI p)} ∧
    (∀ g φ, IsLift g φ → (∀ b, φ (j b) = j (g • b)) ∧ ∀ x, θ (φ x) = galoisPadicComplex g (θ x)) ∧
    j (tI p) ∈ nonZeroDivisors (DeRhamPeriodRingPlus p) ∧ IsAdicComplete (filOne p) (DeRhamPeriodRingPlus p) ∧ ∀ x, θ x ≠ 0 → IsUnit x := by
  obtain ⟨j, hj⟩ := exists_hom kerThetaP_eq (fP p) (RingHom.id _) dense_fP cont_fP
  simp only [RingHom.id_apply] at hj
  obtain ⟨θ, hθ⟩ := exists_theta_deRhamPeriodRingPlus (p := p)
  have hω : thetaI p (fP p (omegaP p)) = 0 := thetaI_fP_eq_zero_iff.2 dvd_rfl
  have fil : filOne p = Ideal.span {algebraMap (AinfP p) (DeRhamPeriodRingPlus p) (omegaP p)} := ker_eq kerThetaP_eq
  have ass : Associated (j (tI p)) (algebraMap (AinfP p) (DeRhamPeriodRingPlus p) (omegaP p)) := by
    rw [← hj, fP_omegaP]
    exact associated_period_omega.map j
  have ker : RingHom.ker θ = filOne p := by
    ext x
    obtain ⟨a, y, rfl⟩ := exists_eq_add x
    rw [fil, RingHom.mem_ker, Ideal.mem_span_singleton, map_add, map_mul, hθ, hθ, hω, zero_mul, add_zero,
      thetaI_fP_eq_zero_iff, dvd_add_left (dvd_mul_right _ _)]
    refine ⟨map_dvd _, fun h => ?_⟩
    rw [← pow_one (omegaP p)]
    exact dvd_of_dvd kerThetaP_eq (by rwa [pow_one])
  have complete : IsAdicComplete (filOne p) (DeRhamPeriodRingPlus p) := isAdicComplete_ker kerThetaP_eq
  refine ⟨j, θ, fun a => ?_, fun b => ?_, ker, ?_, fun g φ h => ⟨fun b => ?_, fun x => ?_⟩, ?_, complete,
    fun x hx => ?_⟩
  · rw [← fP_algebraMap, hj]
    rfl
  · obtain ⟨a, c, hc⟩ := dense_fP b 1
    have e : b = fP p a + fP p (omegaP p) * c := by linear_combination hc
    rw [e]
    simp only [map_add, map_mul, hj, hθ, hω, zero_mul]
  · rw [fil]
    ext x
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ass.dvd_iff_dvd_left]
  · refine RingHom.congr_fun (hom_ext kerThetaP_eq (fP p) dense_fP (j := φ.comp j)
      (j' := j.comp (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g)) (fun a => ?_) ?_) b
    · rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, smul_fP, hj, hj,
        lift_algebraMap h]
    · rw [RingHom.comp_apply, hj, lift_algebraMap h]
      exact map_dvd _ (omega_dvd_galois_omega g)
  · obtain ⟨a, y, rfl⟩ := exists_eq_add x
    simp only [map_add, map_mul, lift_algebraMap h, hθ, ← smul_fP, thetaI_smul, hω, map_zero, zero_mul]
  · obtain ⟨u, hu⟩ := ass.symm
    rw [← hu]
    exact mul_mem (mem_nonZeroDivisors kerThetaP_eq omegaP_regular) u.isUnit.mem_nonZeroDivisors
  · obtain ⟨a, ha⟩ := exists_thetaI_fP (θ x)⁻¹
    refine isUnit_of_mul_isUnit_left (y := algebraMap (AinfP p) (DeRhamPeriodRingPlus p) a)
      (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (filOne p) ?_))
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, hθ, ha, mul_inv_cancel₀ hx, map_one, sub_self]

variable (p) in
def intervalRingToDeRham : ExtendedRobbaInterval p →+* DeRhamPeriodRingPlus p := (exists_hom_to_deRhamPeriodRingPlus p).choose

end DeRhamLocal

import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices
import Gln.PadicHodgeTheory.DeRham.PeriodRings.DeRhamPeriodRing
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Statement

set_option maxHeartbeats 200000

noncomputable section

open DeRhamLocal DeRhamLocal.BdRAux

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeRhamPeriods₃

variable {p : ℕ} [Fact p.Prime]

theorem exists_compare {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [IsLocalization.Away (p : A) R] {I : Ideal R} {ξ : A}
    (hI : I = Ideal.span {algebraMap A R ξ}) {u : A →+* Ainf p} (onto : Function.Surjective u) (ker : ∀ a, u a ∈ kerTheta p ↔ ξ ∣ a) :
    ∃ ψ : DeRhamPeriodRingPlus p →+* AdicCompletion I R, (∀ a, ψ (iota p (u a)) = algebraMap R _ (algebraMap A R a)) ∧
      ∀ (g : PadicAbsoluteGaloisGroup₃ p) (σ : A →+* A) (τ : AdicCompletion I R →+* AdicCompletion I R) (φ : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p), IsLift g φ → ξ ∣ σ ξ →
        (∀ a, u (σ a) = WittVector.map (flatMap g) (u a)) →
        (∀ a, τ (algebraMap R _ (algebraMap A R a)) = algebraMap R _ (algebraMap A R (σ a))) → ∀ x, ψ (φ x) = τ (ψ x) := by
  obtain ⟨v, hv⟩ : ∃ v : R →+* AinfP p, ∀ a, v (algebraMap A R a) = algebraMap (Ainf p) (AinfP p) (u a) :=
    ⟨IsLocalization.Away.lift (p : A) (g := (algebraMap (Ainf p) (AinfP p)).comp u) (by rw [map_natCast]; exact isUnit_p_ainfInvertP),
      fun a => IsLocalization.Away.lift_eq _ _ a⟩
  have unit : IsUnit (p : R) := by
    rw [← map_natCast (algebraMap A R)]
    exact IsLocalization.Away.algebraMap_isUnit _
  have surj : Function.Surjective v := fun x => by
    obtain ⟨m, a, e⟩ := IsLocalization.Away.surj (p : Ainf p) x
    obtain ⟨a, rfl⟩ := onto a
    obtain ⟨q, hq⟩ := (unit.pow m).exists_right_inv
    have hq' : (p : AinfP p) ^ m * v q = 1 := by simpa only [map_mul, map_pow, map_natCast, map_one] using congrArg v hq
    refine ⟨algebraMap A R a * q, ?_⟩
    rw [map_mul, hv, ← e, map_natCast, mul_assoc, hq', mul_one]
  have one (a : A) : omegaP p ∣ algebraMap (Ainf p) (AinfP p) (u a) ↔ ξ ∣ a := by
    rw [← thetaI_fP_eq_zero_iff, fP_algebraMap, thetaInterval_toInterval, ← ker, ← ker_theta, RingHom.mem_ker]
  have to_xi : omegaP p ∣ v (algebraMap A R ξ) := by
    rw [hv]
    exact (one ξ).2 dvd_rfl
  have to_omega : v (algebraMap A R ξ) ∣ omegaP p := by
    obtain ⟨w, e⟩ := onto (omega p)
    have e' : omegaP p = v (algebraMap A R w) := by rw [hv, e, omegaP]
    rw [e']
    refine map_dvd v (map_dvd _ ((one w).1 ?_))
    rw [← hv, ← e']
  obtain ⟨f, hf⟩ : ∃ f : R →+* DeRhamPeriodRingPlus p, ∀ x, f x = algebraMap (AinfP p) (DeRhamPeriodRingPlus p) (v x) :=
    ⟨(algebraMap (AinfP p) (DeRhamPeriodRingPlus p)).comp v, fun _ => rfl⟩
  have value (a : A) : f (algebraMap A R a) = iota p (u a) := by
    rw [hf, hv]
    rfl
  have dense (b : DeRhamPeriodRingPlus p) (k : ℕ) : ∃ a, f (algebraMap A R ξ) ^ k ∣ b - f a := by
    obtain ⟨x, near⟩ := exists_near kerThetaP_eq b k
    obtain ⟨x, rfl⟩ := surj x
    rw [hf]
    exact ⟨x, hf x ▸ (pow_dvd_pow_of_dvd (map_dvd _ to_omega) k).trans near⟩
  have reg : f (algebraMap A R ξ) ∈ nonZeroDivisors (DeRhamPeriodRingPlus p) := by
    obtain ⟨c, e⟩ := to_omega
    have := mem_nonZeroDivisors kerThetaP_eq (omegaP_regular (p := p))
    rw [e, map_mul] at this
    rw [hf]
    exact (mul_mem_nonZeroDivisors.1 this).1
  have step (x : R) (h : f (algebraMap A R ξ) ∣ f x) : algebraMap A R ξ ∣ x := by
    rw [hf, hf] at h
    have h1 : omegaP p ^ 1 ∣ v x := dvd_of_dvd kerThetaP_eq (by rw [pow_one]; exact (map_dvd _ to_xi).trans h)
    obtain ⟨m, a, e⟩ := IsLocalization.Away.surj (p : A) x
    have h2 : ξ ∣ a := (one a).1 (by rw [← hv, ← e, map_mul]; exact (pow_one (omegaP p) ▸ h1).mul_right _)
    have h3 := map_dvd (algebraMap A R) h2
    rw [← e, map_natCast] at h3
    exact (unit.pow m).dvd_mul_right.1 h3
  obtain ⟨ψ, hψ⟩ := exists_hom hI f (RingHom.id R) dense (cont_of_one f reg step)
  have first (a : A) : ψ (iota p (u a)) = algebraMap R _ (algebraMap A R a) := by
    rw [← value]
    exact hψ _
  refine ⟨ψ, first, fun g σ τ φ lift dvd natural moves => ?_⟩
  have e (a : A) : ψ (φ (f (algebraMap A R a))) = algebraMap R _ (algebraMap A R (σ a)) := by
    rw [value, lift, ← natural, first]
  refine RingHom.congr_fun (hom_ext hI f dense (j := ψ.comp φ) (j' := τ.comp ψ) ?_ ?_)
  · refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : A)) (j := (ψ.comp φ).comp f) (k := (τ.comp ψ).comp f)
      (RingHom.ext fun a => ?_))
    simp only [RingHom.comp_apply]
    rw [e, value, first, moves]
  · rw [RingHom.comp_apply, e]
    exact map_dvd _ (map_dvd _ dvd)

theorem adm_of_deRham {B : Type} [Field B] [Algebra ℚ_[p] B] {α : PadicAbsoluteGaloisGroup₃ p → B →ₐ[ℚ_[p]] B} (f : DeRhamPeriodRingPlus p →+* B)
    (linear : ∀ c : ℤ_[p], f (iota p (zW p c)) = algebraMap ℚ_[p] B c) (moves : ∀ g φ, IsLift g φ → ∀ x, f (φ x) = α g (f x))
    (ne : ∃ a ∈ kerTheta p, f (iota p a) ≠ 0) {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (h : IsDeRhamRepresentation ρ) :
    Adm α Set.univ fun g => (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨a, w, M, N, t, ht, hMN, inv⟩ := h
  obtain ⟨j, θ, hj, hθ, hker, hfil, hlift, -⟩ := exists_hom_to_deRhamPeriodRingPlus p
  obtain ⟨x, hx, ne⟩ := ne
  have mem : iota p x ∈ filOne p := by
    rw [← hker, RingHom.mem_ker, ← hj, hθ, thetaInterval_toInterval, ← RingHom.mem_ker, ker_theta]
    exact hx
  have hT : f (j (tI p)) ≠ 0 := ne_zero_of_dvd_ne_zero ne (map_dvd f (Ideal.mem_span_singleton.1 (hfil ▸ mem)))
  have ht' : f t ≠ 0 := ne_zero_of_dvd_ne_zero ne (map_dvd f (Ideal.mem_span_singleton.1 (ht ▸ mem)))
  obtain ⟨F, hF⟩ : ∃ F : ℤ_[p] →+* B, ∀ c, F c = algebraMap ℚ_[p] B c := ⟨(algebraMap ℚ_[p] B).comp (algebraMap ℤ_[p] ℚ_[p]), fun _ => rfl⟩
  refine ⟨(f (j (tI p)))⁻¹ ^ a • M.map f, ?_, fun g _ => ?_⟩
  · have e : (M.map f).det * (N.map f).det = (f t ^ w) ^ Fintype.card d := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, ← Matrix.det_mul, hMN,
        Matrix.det_smul, Matrix.det_one, mul_one, map_pow, map_pow]
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hT)))
      (left_ne_zero_of_mul (e ▸ pow_ne_zero _ (pow_ne_zero _ ht')))
  · obtain ⟨φ, hφ⟩ := (existsUnique_lift g).exists
    have e₁ : α g (f (j (tI p))) = F (chi p g : ℤ_[p]) * f (j (tI p)) := by
      rw [← moves g φ hφ, (hlift g φ hφ).1, smul_period, cyclotomicCharSubOne, add_sub_cancel, Algebra.smul_def, ← jI_zW_eq_algebraMap, map_mul, hj, map_mul, linear, hF]
    have e₂ : F ((chi p g)⁻¹ : ℤ_[p]ˣ) = (F (chi p g : ℤ_[p]))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    have e₄ : α g (f (j (tI p)))⁻¹ = F ((chi p g)⁻¹ : ℤ_[p]ˣ) * (f (j (tI p)))⁻¹ := by
      rw [map_inv₀, e₁, e₂, mul_inv]
    ext e e'
    have key := congrArg f (congrFun (congrFun (inv g φ hφ) e) e')
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, e₄, moves g φ hφ] at key ⊢
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e₅ : f (((iota p).comp (zW p)) (twist ρ a g e k)) = F ((chi p g)⁻¹ : ℤ_[p]ˣ) ^ a * F (ρ g e k) := by
      rw [← map_pow, ← map_mul, RingHom.comp_apply, linear, ← hF]
      exact congrArg F (by simp [twist, Units.smul_def])
    have e₆ : algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] (ρ g e k)) = F (ρ g e k) := (hF _).symm
    rw [e₅, e₆]
    ring

theorem isField_away {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing S] [Algebra R S] {π : R}
    (irr : Irreducible π) [IsLocalization.Away π S] : IsField S := by
  have : IsFractionRing R S := IsLocalization.of_le (.powers π) _ (powers_le_nonZeroDivisors_of_noZeroDivisors irr.ne_zero) fun x mem => by
    obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero mem) irr
    rw [map_mul, map_pow]
    exact (w.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit _).pow n)
  exact (FractionRing.algEquiv R S).symm.toMulEquiv.isField (Field.toIsField _)

theorem exists_field {A I : Type} [CommRing A] [Algebra ℤ_[p] A] (field : IsField A) (unit : IsUnit (p : A)) (s : I → A →ₐ[ℤ_[p]] A) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra ℚ_[p] B) (α : I → B →ₐ[ℚ_[p]] B) (f : A ≃+* B),
      (∀ c : ℤ_[p], f (algebraMap ℤ_[p] A c) = algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] c)) ∧ ∀ i x, f (s i x) = α i (f x) := by
  obtain ⟨q, hq⟩ : ∃ q : ℚ_[p] →+* A, ∀ c, q (algebraMap ℤ_[p] ℚ_[p] c) = algebraMap ℤ_[p] A c :=
    ⟨IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := algebraMap ℤ_[p] A) fun c => by
      rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero c.2), map_mul, map_pow, map_natCast]
      exact ((Units.isUnit _).map _).mul (unit.pow _), fun c => IsLocalization.lift_eq _ c⟩
  have fix (i : I) : ∀ c, s i (q c) = q c :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (j := (s i).toRingHom.comp q) (k := q)
      (RingHom.ext fun c => (congrArg (s i) (hq c)).trans (((s i).commutes c).trans (hq c).symm)))
  let _ := field.toField
  let _ : Algebra ℚ_[p] A := q.toAlgebra
  exact ⟨A, inferInstance, inferInstance, fun i => ⟨(s i).toRingHom, fix i⟩, RingEquiv.refl A, fun c => (hq c).symm, fun _ _ => rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeRhamPeriods₃

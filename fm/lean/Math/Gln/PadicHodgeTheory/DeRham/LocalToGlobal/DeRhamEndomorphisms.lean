import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.PadicHodgeTheory.DeRham.PeriodRings.DeRhamPeriodRing
import Gln.PadicHodgeTheory.DeRham.PeriodRings.PrincipalCompletion

noncomputable section

namespace DeRhamLocal.LocMainAux

open DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

theorem exists_sub_mem (x : DeRhamPeriodRingPlus p) : ∃ (a : Ainf p) (k : ℕ) (u y : DeRhamPeriodRingPlus p),
    u * (p : DeRhamPeriodRingPlus p) = 1 ∧ y ∈ filOne p ∧ x = iota p a * u ^ k + y := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaP p) 1 x)
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (p : Ainf p) b
  have hu : IsUnit (iota p (p : Ainf p)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)).map (algebraMap (AinfP p) (DeRhamPeriodRingPlus p))
  rw [map_natCast] at hu
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  refine ⟨a, k, u, x - algebraMap (AinfP p) (DeRhamPeriodRingPlus p) b, hu, ?_, ?_⟩
  · rw [filOne, RingHom.mem_ker, map_sub, BdRAux.evalₐ_algebraMap, hb, sub_self]
  · have e : iota p a = algebraMap (AinfP p) (DeRhamPeriodRingPlus p) b * (p : DeRhamPeriodRingPlus p) ^ k := by
      rw [iota, RingHom.comp_apply, ← ha, map_mul, map_pow, map_natCast, map_natCast]
    rw [e, mul_assoc, ← mul_pow, mul_comm (p : DeRhamPeriodRingPlus p) u, hu]
    ring

theorem exists_restrict {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (inj : Function.Injective f)
    (φ : S →+* S) (h : ∀ x, ∃ y, φ (f x) = f y) : ∃ ψ : R →+* R, ∀ x, φ (f x) = f (ψ x) := by
  choose ψ hψ using h
  exact ⟨⟨⟨⟨ψ, inj (by rw [← hψ, map_one, map_one])⟩,
    fun x y => inj (by simp only [map_mul, ← hψ])⟩,
    inj (by simp only [map_zero, ← hψ]), fun x y => inj (by simp only [map_add, ← hψ])⟩, hψ⟩

theorem exists_isLift (g : PadicAbsoluteGaloisGroup₃ p) (φ : BdR p →+* BdR p)
    (h₁ : ∀ a, φ (algebraMap _ _ (iota p a)) = algebraMap _ _ (iota p (galoisAinf g a)))
    (h₂ : ∀ x ∈ filOne p, ∃ y ∈ filOne p, φ (algebraMap _ _ x) = algebraMap _ _ y) :
    ∃ ψ, IsLift g ψ ∧ ∀ x, φ (algebraMap (DeRhamPeriodRingPlus p) (BdR p) x) = algebraMap (DeRhamPeriodRingPlus p) (BdR p) (ψ x) := by
  have inj := IsFractionRing.injective (DeRhamPeriodRingPlus p) (BdR p)
  obtain ⟨ψ, hψ⟩ := exists_restrict inj φ fun x => by
    obtain ⟨a, k, u, y, hu, hy, rfl⟩ := exists_sub_mem x
    obtain ⟨y', -, hy'⟩ := h₂ y hy
    have e₁ : algebraMap (DeRhamPeriodRingPlus p) (BdR p) u * (p : BdR p) = 1 := by
      simpa using congrArg (algebraMap (DeRhamPeriodRingPlus p) (BdR p)) hu
    have e₂ : φ (algebraMap (DeRhamPeriodRingPlus p) (BdR p) u) * (p : BdR p) = 1 := by
      simpa using congrArg φ e₁
    have e₃ : φ (algebraMap (DeRhamPeriodRingPlus p) (BdR p) u) = algebraMap (DeRhamPeriodRingPlus p) (BdR p) u := by
      linear_combination algebraMap (DeRhamPeriodRingPlus p) (BdR p) u * e₂ - φ (algebraMap (DeRhamPeriodRingPlus p) (BdR p) u) * e₁
    exact ⟨iota p (galoisAinf g a) * u ^ k + y', by
      simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow, h₁, hy', e₃]⟩
  exact ⟨ψ, fun a => inj (by rw [← hψ, h₁]; rfl), hψ⟩

theorem isAdmissible {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}
    (h : IsDeRhamRepresentation ρ) : IsAdmissible ρ := by
  obtain ⟨a, w, M, N, t, ht, hMN, inv⟩ := h
  obtain ⟨j, θ, hj, -, -, hfil, hlift, hreg, -, -⟩ := exists_hom_to_deRhamPeriodRingPlus p
  set f := algebraMap (DeRhamPeriodRingPlus p) (BdR p) with hf
  have hT : IsUnit (f (j (tI p))) := IsLocalization.map_units (BdR p) (⟨_, hreg⟩ : nonZeroDivisors (DeRhamPeriodRingPlus p))
  have dvd : t ∣ j (tI p) := by
    rw [← Ideal.mem_span_singleton, ← ht, hfil]; exact Ideal.mem_span_singleton_self _
  have ht' : IsUnit (f t) := isUnit_of_dvd_unit (map_dvd f dvd) hT
  obtain ⟨T', hT'⟩ := hT.exists_left_inv
  obtain ⟨t', ht''⟩ := ht'.exists_left_inv
  refine ⟨T' ^ a • M.map f, (f (j (tI p)) ^ a * t' ^ w) • N.map f, ?_, fun g φ h₁ h₂ => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hMN, smul_smul]
    ext e e'
    have : T' ^ a * (f (j (tI p)) ^ a * t' ^ w) * f t ^ w = 1 := by
      rw [← mul_assoc, ← mul_pow, hT', mul_assoc, ← mul_pow, ht'']; simp
    by_cases he : e = e'
    · subst he; simpa using this
    · simp [Matrix.one_apply_ne he]
  · obtain ⟨ψ, hψ, hφ⟩ := exists_isLift g φ h₁ h₂
    rw [← hf] at hφ
    set F : ℤ_[p] →+* BdR p := f.comp ((iota p).comp (zW p)) with hF
    have e₁ : φ (f (j (tI p))) = F (chi p g : ℤ_[p]) * f (j (tI p)) := by
      rw [hφ, (hlift g ψ hψ).1, smul_period, cyclotomicCharSubOne, add_sub_cancel, Algebra.smul_def, ← jI_zW_eq_algebraMap, map_mul, hj, map_mul]
      rfl
    have e₂ : F ((chi p g)⁻¹ : ℤ_[p]ˣ) * F (chi p g : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have e₃ : φ T' * (F (chi p g : ℤ_[p]) * f (j (tI p))) = 1 := by
      rw [← e₁, ← map_mul, hT', map_one]
    have e₄ : φ T' = F ((chi p g)⁻¹ : ℤ_[p]ˣ) * T' := by
      linear_combination (F ((chi p g)⁻¹ : ℤ_[p]ˣ) * T') * e₃ - φ T' * e₂ -
        φ T' * F ((chi p g)⁻¹ : ℤ_[p]ˣ) * F (chi p g : ℤ_[p]) * hT'
    ext e e'
    have key := congrArg f (congrFun (congrFun (inv g ψ hψ) e) e')
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow,
      e₄, hφ] at key ⊢
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e₅ : f (((iota p).comp (zW p)) (twist ρ a g e k)) = F ((chi p g)⁻¹ : ℤ_[p]ˣ) ^ a * F (ρ g e k) := by
      rw [← map_pow, ← map_mul]
      exact congrArg F (by simp [twist, Units.smul_def])
    have e₆ : f (iota p (zW p (ρ g e k))) = F (ρ g e k) := rfl
    rw [e₅, e₆]
    ring

theorem isLift_comp {g g' : PadicAbsoluteGaloisGroup₃ p} {φ φ' : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p} (h : IsLift g φ) (h' : IsLift g' φ')
    (e : g * g' = 1) : φ.comp φ' = RingHom.id _ := by
  have one : ∀ a : Ainf p, WittVector.map (flatMap (1 : PadicAbsoluteGaloisGroup₃ p)) a = a := fun a => by
    ext n
    rw [WittVector.map_coeff, ← smul_flat_def, one_smul]
  refine (existsUnique_lift (1 : PadicAbsoluteGaloisGroup₃ p)).unique (fun a => ?_) fun a => by rw [one]; rfl
  rw [RingHom.comp_apply, h', h]
  congr 1
  ext n
  simp only [WittVector.map_coeff, ← smul_flat_def, ← mul_smul, e]

theorem exists_lift (g : PadicAbsoluteGaloisGroup₃ p) : ∃ φ : BdR p →+* BdR p,
    (∀ a, φ (algebraMap _ _ (iota p a)) = algebraMap _ _ (iota p (galoisAinf g a))) ∧
    ∀ x ∈ filOne p, ∃ y ∈ filOne p, φ (algebraMap _ _ x) = algebraMap _ _ y := by
  obtain ⟨ψ, hψ⟩ := (existsUnique_lift g).exists
  obtain ⟨ψ', hψ'⟩ := (existsUnique_lift g⁻¹).exists
  obtain ⟨j, θ, -, -, hker, -, hlift, -⟩ := exists_hom_to_deRhamPeriodRingPlus p
  let E : DeRhamPeriodRingPlus p ≃+* DeRhamPeriodRingPlus p :=
    RingEquiv.ofRingHom ψ ψ' (isLift_comp hψ hψ' (mul_inv_cancel g)) (isLift_comp hψ' hψ (inv_mul_cancel g))
  have key : ∀ x, (IsFractionRing.ringEquivOfRingEquiv (K := BdR p) (L := BdR p) E).toRingHom
      (algebraMap (DeRhamPeriodRingPlus p) (BdR p) x) = algebraMap (DeRhamPeriodRingPlus p) (BdR p) (ψ x) := fun x =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap E x
  refine ⟨_, fun a => (key _).trans (by rw [hψ]; rfl), fun x hx => ⟨ψ x, ?_, key x⟩⟩
  rw [← hker, RingHom.mem_ker] at hx ⊢
  rw [(hlift g ψ hψ).2, hx, map_zero]

end DeRhamLocal.LocMainAux

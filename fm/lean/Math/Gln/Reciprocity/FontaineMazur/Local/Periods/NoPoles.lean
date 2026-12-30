import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.Reciprocity.FontaineMazur.Local.Periods.LatticeNoPoles

open PeriodRingTheory Matrix

namespace FontaineMazurTheory.Local.Periods

theorem isUnit_gram {ℓ : ℕ} [Fact ℓ.Prime] {A n : Type} [Ring A] [Algebra ℤ_[ℓ] A] [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℤ_[ℓ] A) (l : A →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (hl : ∀ Y, (∀ X, l (X * Y) = 0) → Y = 0) :
    IsUnit ((algebraMap ℤ_[ℓ] (Bmax ℓ)).mapMatrix (.of fun a c => l (b a * b c))) := by
  let Γ : Matrix n n ℤ_[ℓ] := .of fun a c => l (b a * b c)
  have det : Γ.det ≠ 0 := fun h => by
    obtain ⟨v, ne, h⟩ := exists_mulVec_eq_zero_iff.2 h
    refine ne (b.equivFun.symm.map_eq_zero_iff.1 (hl _ fun X => ?_))
    refine LinearMap.congr_fun (b.ext (f₁ := l ∘ₗ .mulRight _ _) (f₂ := 0) fun a => ?_) X
    simpa [Γ, mulVec, dotProduct, Finset.mul_sum, mul_comm] using congrFun h a
  rw [isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact (PadicInt.coe_ne_zero.2 det).isUnit.map (algebraMap ℚ_[ℓ] (Bmax ℓ))

theorem exists_isPeriod {ℓ : ℕ} [Fact ℓ.Prime] {A n : Type} [Ring A] [Algebra ℤ_[ℓ] A] [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℤ_[ℓ] A) (l : A →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (hl : ∀ Y, (∀ X, l (X * Y) = 0) → Y = 0) (R : GalK ℚ_[ℓ] → A) {N : ℕ}
    (D : A →ₗ[ℤ_[ℓ]] Bmax ℓ) (hD : ∀ g X, g • D (X * R g) = (cyclo ℓ g : ℤ_[ℓ]) ^ N • D X) :
    ∃ Ψ, IsPeriod (ℓ := ℓ) (fun g => Algebra.leftMulMatrix b (R g)) N Ψ ∧ ∀ X, D X = ∑ a, l (X * b a) • Ψ a := by
  let Γ : Matrix n n ℤ_[ℓ] := .of fun a c => l (b a * b c)
  have unit : IsUnit ((algebraMap ℤ_[ℓ] (Bmax ℓ)).mapMatrix Γ) := isUnit_gram b l hl
  have mul (Ψ : n → Bmax ℓ) (c) : ((algebraMap ℤ_[ℓ] (Bmax ℓ)).mapMatrix Γ *ᵥ Ψ) c = ∑ a, l (b c * b a) • Ψ a := rfl
  obtain ⟨Ψ, hΨ⟩ := mulVec_surjective_iff_isUnit.2 unit fun a => D (b a)
  have eq (X) : D X = ∑ a, l (X * b a) • Ψ a := by
    have : D = ∑ a, (l ∘ₗ .mulRight _ (b a)).smulRight (Ψ a) := b.ext fun c => by rw [← congrFun hΨ c, mul]; simp
    simpa using LinearMap.congr_fun this X
  refine ⟨Ψ, fun g => congrFun (mulVec_injective_of_isUnit unit (funext fun c => ?_)), eq⟩
  rw [mul, mul]
  simp only [smul_comm _ ((cyclo ℓ g : ℤ_[ℓ]) ^ N)]
  rw [← Finset.smul_sum, ← eq, ← hD, eq]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm g, ← Finset.sum_smul, mul_assoc, ← b.sum_repr (R g * b a)]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]

theorem twoPiI_pow_dvd {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (e : Ω →+* PadicAlgCl ℓ) {bad : Finset ℕ} {r w N : ℕ} (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ))
    (hρ : Continuous ρ) (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤)
    (ar : Character.IsArithmetic bad ⊤ w fun g => (ρ g).trace) (D : (Fin r → PadicAlgCl ℓ) →ₗ[ℚ_[ℓ]] Bmax ℓ)
    (hD : ∀ g x, g • D (x ᵥ* ρ (restrict e g)) = (cyclo ℓ g : ℤ_[ℓ]) ^ N • D x) (x : Fin r → PadicAlgCl ℓ) :
    twoPiI ℓ ^ N ∣ D x := by
  classical
  obtain ⟨P, forms⟩ := exists_isIntegralForm ρ hρ span ar
  obtain ⟨c, pos, small⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (show 0 < 1 / (‖x ᵥ* P⁻¹.val‖ + 1) by positivity)
  have le (i) : ‖((c • x) ᵥ* P⁻¹.val) i‖ ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at small
    grw [norm_le_pi_norm _ i, smul_vecMul, norm_smul]
    linarith
  obtain ⟨B, ⟨⟨m, step⟩, -⟩, ⟨R, form, conj⟩, hy⟩ := ((frequently_hasStep (Character.nonempty_complexEmbedding ℓ).some).and_eventually
    (forms.and (Filter.eventually_all.2 fun i => eventually_integer (le i)))).exists
  choose y hy using hy
  rcases isEmpty_or_nonempty (Fin r) with _ | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim x 0, map_zero]; exact dvd_zero _
  let row : Matrix (Fin r) (Fin r) B.Adic →ₗ[ℤ_[ℓ]] Fin r → PadicAlgCl ℓ :=
    { toFun X := (X.map B.toCl * P.val) i
      map_add' _ _ := by ext; simp [mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [mul_apply, Finset.smul_sum] }
  have row_mul (X g) : row (X * R g) = row X ᵥ* ρ g := by
    change ((X * R g).map B.toCl * P.val) i = (X.map B.toCl * P.val * ρ g) i
    simp only [Matrix.map_mul, conj, mul_assoc, Units.inv_mul, mul_one]
  have row_eq : row (.of fun _ => y) = c • x := by
    change (fun j => B.toCl (y j)) ᵥ* P.val = _
    simp only [hy, vecMul_vecMul, Units.inv_mul, vecMul_one]
  obtain ⟨l, hl⟩ := exists_nondegenerate B r
  let b := Module.finBasis ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)
  obtain ⟨Ψ, period, eq⟩ := exists_isPeriod (ℓ := ℓ) (N := N) b l hl (fun g => R (restrict e g)) (D.restrictScalars ℤ_[ℓ] ∘ₗ row)
    fun g X => by simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, row_mul] using hD g (row X)
  have eq := eq (.of fun _ => y)
  rw [LinearMap.comp_apply, row_eq, LinearMap.restrictScalars_apply, map_smul] at eq
  rw [← inv_smul_smul₀ (norm_pos_iff.1 pos) (D x), eq]
  exact dvd_smul_of_dvd _ <| Finset.dvd_sum fun a _ => dvd_smul_of_dvd _ <|
    period.pow_dvd (fun _ _ h => ev_eq_zero form step b e h) a

end FontaineMazurTheory.Local.Periods

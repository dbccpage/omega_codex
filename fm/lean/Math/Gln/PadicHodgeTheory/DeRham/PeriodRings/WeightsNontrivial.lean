import Gln.PadicHodgeTheory.DeRham.PeriodRings.Descent
import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import Gln.PadicHodgeTheory.DeRham.PeriodRings.TateVanishing

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def chiRep (k : ℤ) : PadicAbsoluteGaloisGroup₃ p →* Matrix Unit Unit ℤ_[p] :=
  (algebraMap ℤ_[p] (Matrix Unit Unit ℤ_[p])).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp ((zpowGroupHom k).comp (chi p)))

namespace ControlsAux

theorem coe_chiRep (k : ℤ) (g : PadicAbsoluteGaloisGroup₃ p) : ((chiRep k g () () : ℤ_[p]) : ℚ_[p]) = (1 + cyclotomicCharSubOne g) ^ k := by
  have e : chiRep k g () () = ((chi p g ^ k : ℤ_[p]ˣ) : ℤ_[p]) := by
    simp [chiRep, Matrix.algebraMap_matrix_apply]
  rw [e, cyclotomicCharSubOne, add_sub_cancel]
  have := congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) (chi p g) k)
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this

theorem exists_eq_pow_mul {A F : Type} [CommRing A] [Field F] (θ : A →+* F) {T : A} (reg : T ∈ nonZeroDivisors A)
    (ker : ∀ x, θ x = 0 → T ∣ x) (w : ℕ) : ∀ M : A, M ∣ T ^ w → ∃ i ≤ w, ∃ u, θ u ≠ 0 ∧ M = T ^ i * u := by
  induction w with
  | zero => exact fun M h => ⟨0, le_rfl, M, ((isUnit_of_dvd_one (by simpa using h)).map θ).ne_zero, by simp⟩
  | succ w ih =>
    rintro M ⟨N, e⟩
    by_cases h : θ M = 0
    · obtain ⟨M', rfl⟩ := ker M h
      rw [pow_succ', mul_assoc, mul_cancel_left_mem_nonZeroDivisors reg] at e
      obtain ⟨i, le, u, hu, rfl⟩ := ih M' ⟨N, e⟩
      exact ⟨i + 1, by omega, u, hu, by ring⟩
    · exact ⟨0, by omega, M, h, by simp⟩

end ControlsAux

open ControlsAux

theorem hasWeightsIn_chiRep_iff (k : ℤ) (w : ℕ) : HasWeightsIn (chiRep (p := p) k) w ↔ 0 ≤ -k ∧ -k ≤ w := by
  obtain ⟨j, θ, hj, hθ, ker, fil, lift, reg, -, -⟩ := exists_hom_to_deRhamPeriodRingPlus p
  have entry : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (φ : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p), IsLift g φ → ∀ (M : Matrix Unit Unit (DeRhamPeriodRingPlus p)) (i : ℕ)
      (u : DeRhamPeriodRingPlus p), M () () = j (tI p) ^ i * u → ((chiRep k g).map ((iota p).comp (zW p)) * M.map φ) () () =
        j (tI p) ^ i * (j (algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((1 + cyclotomicCharSubOne g) ^ (k + i))) * φ u) := by
    intro g φ hφ M i u e
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply, Matrix.map_apply, RingHom.comp_apply, ← hj, jI_zW_eq_algebraMap,
      coe_chiRep, e, map_mul, map_pow, (lift g φ hφ).1, smul_period, Algebra.smul_def, zpow_add₀ (chi_ne g),
      zpow_natCast]
    simp only [map_mul, map_pow]
    ring
  constructor
  · rintro ⟨M, N, t, ht, e, inv⟩
    have dvd : M () () ∣ j (tI p) ^ w := by
      have e' := congrFun (congrFun e ()) ()
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e'
      refine (Dvd.intro _ e').trans (pow_dvd_pow_of_dvd ?_ w)
      rw [← Ideal.mem_span_singleton, ← ht, fil]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨i, le, u, hu, eM⟩ := exists_eq_pow_mul θ reg
      (fun x hx => by rwa [← Ideal.mem_span_singleton, ← fil, ← ker]) w _ dvd
    have zero : -(k + i) = 0 := by
      by_contra ne
      refine hu (eq_zero_of_eigen ne fun g => ?_)
      obtain ⟨φ, hφ, -⟩ := existsUnique_lift g
      have e₁ := entry g φ hφ M i u eM
      rw [inv g φ hφ, eM, mul_cancel_left_mem_nonZeroDivisors (pow_mem reg i)] at e₁
      have e₂ := congrArg θ e₁
      rw [map_mul, hθ, AlgHom.commutes, (lift g φ hφ).2, ← Algebra.smul_def] at e₂
      rw [zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (chi_ne g)), ← e₂]
    omega
  · rintro ⟨h₀, h₁⟩
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h₀
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ w by omega)
    refine ⟨j (tI p) ^ i • 1, j (tI p) ^ l • 1, j (tI p), fil, ?_, fun g φ hφ => ?_⟩
    · rw [smul_mul_smul_comm, mul_one, pow_add]
    · ext ⟨⟩ ⟨⟩ : 2
      rw [entry g φ hφ _ i 1 (by simp), show k + i = 0 by omega]
      simp

end DeRhamLocal

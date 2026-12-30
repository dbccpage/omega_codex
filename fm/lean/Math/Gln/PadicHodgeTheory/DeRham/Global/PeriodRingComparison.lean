import Gln.PadicHodgeTheory.DeRham.Global.InvariantSpan
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.Reciprocity.FontaineMazur.DeRham.Statement

noncomputable section

open FontaineMazurTheory

namespace GlobalDeRham

set_option synthInstance.maxHeartbeats 200000

variable {ℓ : ℕ} [Fact ℓ.Prime]

def InducedBy (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (φ : DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ) : Prop :=
  PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom

theorem qp_algebraMap_eq_zp (R : Type) [CommRing R] [Fact (¬ IsUnit (ℓ : R))] (c : ℤ_[ℓ]) :
    PeriodRingTheory.qp ℓ R (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) = PeriodRingTheory.zp ℓ R c := IsLocalization.lift_eq _ c

set_option maxHeartbeats 800000 in
theorem algebraMap_padicInt (c : ℤ_[ℓ]) : algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) =
    PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.zp ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) c) :=
  congrArg (PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) (qp_algebraMap_eq_zp (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) c)

variable {d : Type} [Fintype d] [DecidableEq d]

set_option maxHeartbeats 1600000 in
theorem exists_matrix_of_isAdmissible {ρ : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ →* Matrix d d ℤ_[ℓ]} (h : DeRhamLocal.IsAdmissible ρ) :
    ∃ M N : Matrix d d (DeRhamPeriods ℓ), M * N = 1 ∧
      ∀ (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (φ : DeRhamPeriods ℓ →+* DeRhamPeriods ℓ),
        PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ →
        (ρ g).map (fun c => PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (PeriodRingTheory.zp ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) c)) * M.map φ = M := by
  obtain ⟨M, N, one, h⟩ := h
  refine ⟨M, N, ?_, fun g φ hφ => ?_⟩
  · exact one
  · refine h g φ ?_ ?_
    · exact hφ.1
    · exact hφ.2

set_option maxHeartbeats 800000 in
theorem hasPeriodMatrix_of_isAdmissible {Γ : Type} {ρ : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ →* Matrix d d ℤ_[ℓ]} (h : DeRhamLocal.IsAdmissible ρ)
    {C : Γ → Matrix d d ℤ_[ℓ]} {p : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) → Γ → Prop} (eq : ∀ g σ, p g σ → C σ = ρ g) :
    HasPeriodMatrix (fun σ φ => ∃ g, p g σ ∧ InducedBy g φ) C := by
  obtain ⟨M, N, one, h⟩ := exists_matrix_of_isAdmissible h
  refine ⟨M, N, one, ?_⟩
  rintro σ φ ⟨g, hp, hφ⟩
  rw [eq g σ hp, funext (algebraMap_padicInt (ℓ := ℓ))]
  exact h g φ.toRingHom hφ

end GlobalDeRham

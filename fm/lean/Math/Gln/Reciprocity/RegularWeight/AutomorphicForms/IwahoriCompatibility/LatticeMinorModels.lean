import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeMinorModelWeight

noncomputable section
open Matrix Finset ChangeOfWeight ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.PolynomialMatrixFunction ChangeOfWeight.LoSl NumberField

namespace NonPolarizableAndCovers.ConjugateTensorWeightRep

def conjTensorHom {m d : ℕ} {Ix : Type} [Fintype Ix] [DecidableEq Ix] (lamC : Ix → Fin m → ℤ)
    (C : Matrix (Fin d) (∀ e, Fin (minorSpaceFinrank lamC e)) ℂ) (C' : Matrix (∀ e, Fin (minorSpaceFinrank lamC e)) (Fin d) ℂ)
    (hCC : C * C' = 1) (hC'C : C' * C = 1) : (Ix → GL (Fin m) ℂ) →* Matrix (Fin d) (Fin d) ℂ where
  toFun h := C * tensorMinorMatrix lamC h * C'
  map_one' := by rw [tensorMinorMatrix_one, Matrix.mul_one, hCC]
  map_mul' h h' := by
    rw [tensorMinorMatrix_mul]
    calc C * (tensorMinorMatrix lamC h * tensorMinorMatrix lamC h') * C' = C * tensorMinorMatrix lamC h * (C' * C) * tensorMinorMatrix lamC h' * C' := by
          rw [hC'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem wtRep (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (m N d : ℕ) (hN : m = N) (Ix : Type) [Fintype Ix]
    [DecidableEq Ix] (σ' : Ix ≃ (L →+* ℂ)) (lamC : Ix → Fin m → ℤ) (hlam : ∀ e, Antitone (lamC e))
    (C : Matrix (Fin d) (∀ e, Fin (minorSpaceFinrank lamC e)) ℂ) (C' : Matrix (∀ e, Fin (minorSpaceFinrank lamC e)) (Fin d) ℂ)
    (hCC : C * C' = 1) (hC'C : C' * C = 1) (g : ArithmeticGroupCohomology.GLq L N → Ix → GL (Fin m) ℂ)
    (hg : ∀ γ e a b, (g γ e).val a b = σ' e (γ.val (a.cast hN) (b.cast hN))) :
    ∃ ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L N) (Fin d → ℂ),
      AutomorphicCohomology.IsWt (fun τ i => lamC (σ'.symm τ) (i.cast hN.symm)) ρC ∧
      ∀ γ v, ρC γ v = (C * tensorMinorMatrix lamC (g γ) * C') *ᵥ v := by
  subst hN
  set h : Ix → ArithmeticGroupCohomology.GLq L m →* GL (Fin m) ℂ := fun e => Matrix.GeneralLinearGroup.map (σ' e) with hh
  have hgh : ∀ γ, g γ = fun e => h e γ := fun γ => funext fun e => Units.ext (Matrix.ext fun a b => hg γ e a b)
  obtain ⟨w, eqv, hwa, hent⟩ := weightDatumAssembly_holds L m _ σ' lamC hlam
  set R : ArithmeticGroupCohomology.GLq L m → Matrix (Fin d) (Fin d) ℂ := fun γ => C * tensorMinorMatrix lamC (fun e => h e γ) * C' with hR
  have hR1 : R 1 = 1 := by
    have : (fun e => h e (1 : ArithmeticGroupCohomology.GLq L m)) = 1 := by funext e; simp
    rw [hR]; dsimp only; rw [this, tensorMinorMatrix_one, Matrix.mul_one, hCC]
  have hRm : ∀ γ γ', R (γ * γ') = R γ * R γ' := by
    intro γ γ'
    have : (fun e => h e (γ * γ')) = (fun e => h e γ) * (fun e => h e γ') := by funext e; simp
    rw [hR]; dsimp only; rw [this, tensorMinorMatrix_mul]
    calc C * (tensorMinorMatrix lamC (fun e => h e γ) * tensorMinorMatrix lamC (fun e => h e γ')) * C' =
        C * tensorMinorMatrix lamC (fun e => h e γ) * (C' * C) * tensorMinorMatrix lamC (fun e => h e γ') * C' := by
          rw [hC'C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  let ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L m) (Fin d → ℂ) :=
    { toFun := fun γ => Matrix.toLin' (R γ)
      map_one' := by rw [hR1, Matrix.toLin'_one]; rfl
      map_mul' := fun γ γ' => by rw [hRm, Matrix.toLin'_mul]; rfl }
  refine ⟨ρC, ?_, ?_⟩
  · classical
    let eL : (Fin d → ℂ) ≃ₗ[ℂ] (w.δ → ℂ) :=
      { toFun := fun v p => (C' *ᵥ v) (eqv p)
        invFun := fun u => C *ᵥ (fun P => u (eqv.symm P))
        map_add' := fun v v' => by funext p; simp only [Matrix.mulVec_add, Pi.add_apply]
        map_smul' := fun c v => by funext p; simp only [Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
        left_inv := fun v => by
          simp only [Equiv.apply_symm_apply]
          show C *ᵥ (C' *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, hCC, Matrix.one_mulVec]
        right_inv := fun u => by
          funext p
          show (C' *ᵥ (C *ᵥ (fun P => u (eqv.symm P)))) (eqv p) = u p
          rw [Matrix.mulVec_mulVec, hC'C, Matrix.one_mulVec, Equiv.symm_apply_apply] }
    refine ⟨w, eL, ?_, fun γ v p => ?_⟩
    · rw [hwa]; rfl
    · show (C' *ᵥ ((C * tensorMinorMatrix lamC (fun e => h e γ) * C') *ᵥ v)) (eqv p) =
        ∑ q, w.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * (C' *ᵥ v) (eqv q)
      simp only [hent]
      have e1 : C' * (C * tensorMinorMatrix lamC (fun e => h e γ) * C') = tensorMinorMatrix lamC (fun e => h e γ) * C' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC'C, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp eqv (fun Q => tensorMinorMatrix lamC (fun e => h e γ) (eqv p) Q * (fun i => ∑ x, C' i x * v x) Q)).symm
  · intro γ v
    rw [hgh]
    rfl
end NonPolarizableAndCovers.ConjugateTensorWeightRep
end

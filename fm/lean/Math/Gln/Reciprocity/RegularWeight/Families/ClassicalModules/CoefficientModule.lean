import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.LowerFactorWeight
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths

noncomputable section
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn

namespace ChangeOfWeight

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))

def LoCm.dualAct (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) (S : Finset L.Emb)
    (hU : LowUp L s S) (A : Type) [CommRing A] [Algebra O A] :
    L.IwahoriTorusMonoid →* Module.End A (LoCm.classicalSpace lam s S →ₗ[O] A) where
  toFun γ :=
    { toFun := fun μ => μ.comp (LoCm.clAct hJ hϖ hτ hτu lam hlam s S hU γ)
      map_add' := fun μ ν => LinearMap.add_comp _ _ _
      map_smul' := fun a μ => by ext f; simp }
  map_one' := by
    ext μ f
    simp [LoCm.clAct_one]
  map_mul' γ γ' := by
    ext μ f
    simp [LoCm.clAct_mul]

def ClassMod (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) (S : Finset L.Emb)
    (hU : LowUp L s S) (A : Type) [CommRing A] [Algebra O A] [IsLocalRing A] [IsNoetherianRing A]
    [Finite (IsLocalRing.ResidueField A)] : ProfiniteCoefficientModule A L.IwahoriTorusMonoid where
  X := LoCm.classicalSpace lam s S →ₗ[O] A
  act := LoCm.dualAct hJ hϖ hτ hτu lam hlam s S hU A
  F i := IsLocalRing.maximalIdeal A ^ i • ⊤
  anti i j h := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  stab i δ v hv := by
    refine Submodule.smul_induction_on hv (fun a ha n _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul]; exact Submodule.smul_mem_smul ha trivial
    · rw [map_add]; exact add_mem hx hy
  fin i := by
    have : Module.Finite O (LoCm.classicalSpace lam s S) := Module.Finite.iff_fg.2 (LoCm.classicalSpace_fg lam s S)
    have := LoCm.dual_finite (O := O) (A := A) (LoCm.classicalSpace lam s S)
    exact LoCm.quot_finite _ i

end
end ChangeOfWeight

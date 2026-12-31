import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.KunnethInjective

theorem eq_zero_of_functionals {K V N : Type} [Field K] [AddCommGroup V] [Module K V] (φ : N → V →ₗ[K] K)
    (sep : ∀ v, (∀ y, φ y v = 0) → v = 0) (w : V ⊗[K] V)
    (hw : ∀ y y', TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (φ y) (φ y')) w = 0) : w = 0 := by
  classical
  have left : ∀ (ψ ψ' : V →ₗ[K] K) (u : V ⊗[K] V), ψ (TensorProduct.rid K V (ψ'.lTensor V u)) =
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ ψ ψ') u := fun ψ ψ' u => by
    induction u with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  have right : ∀ (ψ ψ' : V →ₗ[K] K) (u : V ⊗[K] V), ψ' (TensorProduct.lid K V (ψ.rTensor V u)) =
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ ψ ψ') u := fun ψ ψ' u => by
    induction u with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have first : ∀ y', TensorProduct.rid K V ((φ y').lTensor V w) = 0 := fun y' => sep _ fun y => by rw [left, hw]
  apply (TensorProduct.equivFinsuppOfBasisLeft (Module.Basis.ofVectorSpace K V)).injective
  ext i
  rw [map_zero, Finsupp.zero_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact sep _ fun y' => by rw [right, ← left, first, map_zero]

variable {R K M N P : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem injective_baseChange (β : M →ₗ[R] M →ₗ[R] P) (B : M →ₗ[R] N →ₗ[R] R) (B' : K ⊗[R] M →ₗ[K] K ⊗[R] N →ₗ[K] K)
    (hB : ∀ x y, B' (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap R K (B x y)) (nondeg : ∀ x, (∀ y, B' x y = 0) → x = 0)
    (ker : ∀ z, TensorProduct.lift β z = 0 → ∀ y y',
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (B.flip y) (B.flip y')) z = 0) :
    Function.Injective (TensorProduct.lift (LinearMap.BilinMap.baseChange K β)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨u, rfl⟩ := (AlgebraTensorModule.distribBaseChange R K M M).surjective w
  obtain ⟨⟨z, c⟩, hc⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K (M ⊗[R] M) 1) u
  have hc' : algebraMap R K c.1 • u = 1 ⊗ₜ z := by rw [algebraMap_smul]; exact hc
  have image : ∀ z : M ⊗[R] M, TensorProduct.lift (LinearMap.BilinMap.baseChange K β)
      (AlgebraTensorModule.distribBaseChange R K M M (1 ⊗ₜ z)) = 1 ⊗ₜ TensorProduct.lift β z := fun z => by
    induction z with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  have pair : ∀ (y y' : N) (z : M ⊗[R] M),
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (B'.flip (1 ⊗ₜ y)) (B'.flip (1 ⊗ₜ y')))
        (AlgebraTensorModule.distribBaseChange R K M M (1 ⊗ₜ z)) =
      algebraMap R K (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (B.flip y) (B.flip y')) z) := fun y y' z => by
    induction z with
    | zero => simp
    | tmul a b => simp [hB]
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  have zero : TensorProduct.mk R K P 1 (TensorProduct.lift β z) = 0 := by
    rw [TensorProduct.mk_apply, ← image, ← hc', map_smul, map_smul, hw, smul_zero]
  obtain ⟨e, he⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) (TensorProduct.mk R K P 1)).1 zero
  have he' : TensorProduct.lift β (e.1 • z) = 0 := by rw [map_smul]; exact he
  have main : AlgebraTensorModule.distribBaseChange R K M M (1 ⊗ₜ (e.1 • z)) = 0 := by
    refine eq_zero_of_functionals (fun y : N => B'.flip (1 ⊗ₜ y)) (fun v hv => nondeg v fun y => ?_) _ fun y y' => ?_
    · induction y with
      | zero => simp
      | tmul a y =>
        have : (a ⊗ₜ[R] y : K ⊗[R] N) = a • (1 ⊗ₜ y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, map_smul, show B' v (1 ⊗ₜ y) = 0 from hv y, smul_zero]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
    · rw [pair, ker _ he', map_zero]
  rw [TensorProduct.tmul_smul, ← hc', ← algebraMap_smul K e.1, map_smul, map_smul] at main
  exact ((IsLocalization.map_units K c).smul_eq_zero).1 (((IsLocalization.map_units K e).smul_eq_zero).1 main)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.KunnethInjective

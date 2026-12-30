import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group

noncomputable section
namespace Automorphic.Vectors
open NumberField GaussianFoundations.Ideles Topology BoundedContinuousFunction
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero
open Matrix.GeneralLinearGroup (map)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable (F : Type) [Field F] [NumberField F]

abbrev Fn := GA F →ᵇ ℂ

abbrev Mat := Matrix (Fin 2) (Fin 2) (mixedSpace F)

variable {F} {φ φ' : Fn F}

def rightBy (h : GA F) : Fn F →L[ℂ] Fn F := compContinuousCLM ℂ ℂ (.mulRight h)
def leftBy (h : GA F) : Fn F →L[ℂ] Fn F := compContinuousCLM ℂ ℂ (.mulLeft h)

@[simp] theorem rightBy_apply (h g : GA F) : rightBy h φ g = φ (g * h) := rfl
@[simp] theorem leftBy_apply (h g : GA F) : leftBy h φ g = φ (h * g) := rfl
@[simp] theorem rightBy_one : rightBy 1 φ = φ := by ext; simp
@[simp] theorem leftBy_one : leftBy 1 φ = φ := by ext; simp
theorem rightBy_mul (g h : GA F) : rightBy (g * h) φ = rightBy g (rightBy h φ) := by ext; simp [mul_assoc]

@[simp] theorem norm_rightBy (h : GA F) : ‖rightBy h φ‖ = ‖φ‖ :=
  le_antisymm (norm_compContinuous_le ..) ((norm_le (norm_nonneg _)).2 fun g => by simpa using (rightBy h φ).norm_coe_le_norm (g * h⁻¹))

def orbit (φ : Fn F) (A : Mat F) : Fn F := rightBy (archGL (Function.invFun Units.val A)) φ

@[simp] theorem orbit_unit (y : (Mat F)ˣ) : orbit φ y = rightBy (archGL y) φ := by rw [orbit, Function.leftInverse_invFun Units.val_injective]

def Smooth (φ : Fn F) : Prop := ContDiffAt ℝ ∞ (orbit φ) 1

variable (F) in
def smooth : Submodule ℂ (Fn F) where
  carrier := {φ | ContDiffAt ℝ ∞ (orbit φ) 1}
  add_mem' {φ φ'} s t := ContDiffAt.add (𝕜 := ℝ) (n := ∞) (x := 1) (f := orbit φ) (g := orbit φ') s t
  zero_mem' := contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := (1 : Mat F)) (c := (0 : Fn F))
  smul_mem' c φ s := ContDiffAt.const_smul (𝕜 := ℝ) (n := ∞) (x := 1) (f := orbit φ) c s

def Equivariant (T : Fn F → Fn F) : Prop := ∀ y φ, T (rightBy (archGL y) φ) = rightBy (archGL y) (T φ)

theorem orbit_near (y : (Mat F)ˣ) : orbit φ =ᶠ[𝓝 y.1] fun A => rightBy (archGL y) (orbit φ (y⁻¹.1 * A)) := by
  filter_upwards [y.nhds]; rintro _ ⟨z, rfl⟩
  rw [← Units.val_mul, orbit_unit, orbit_unit, ← rightBy_mul, ← map_mul, mul_inv_cancel_left]

theorem Smooth.contDiffAt (s : Smooth φ) (y : (Mat F)ˣ) : ContDiffAt ℝ ∞ (orbit φ) y :=
  (((rightBy (archGL y)).restrictScalars ℝ).contDiff.comp_contDiffAt _
    (ContDiffAt.comp (g := orbit φ) (f := (y⁻¹.1 * ·)) y.1 (by rwa [y.inv_mul]) (by fun_prop))).congr_of_eventuallyEq (orbit_near y)

theorem Smooth.hasFDerivAt (s : Smooth φ) (y : (Mat F)ˣ) :
    HasFDerivAt (orbit φ) ((rightBy (archGL y)).restrictScalars ℝ ∘L fderiv ℝ (orbit φ) 1 ∘L .mul ℝ (Mat F) y⁻¹.1) y :=
  (((rightBy (archGL y)).restrictScalars ℝ).hasFDerivAt.comp y.1 (HasFDerivAt.comp (g := orbit φ) (f := (y⁻¹.1 * ·)) y.1
    (by rw [y.inv_mul]; exact (s.differentiableAt (by simp)).hasFDerivAt)
      (ContinuousLinearMap.mul ℝ (Mat F) y⁻¹.1).hasFDerivAt)).congr_of_eventuallyEq (orbit_near y)

theorem Smooth.orbit_fderiv (s : Smooth φ) (X) : orbit (fderiv ℝ (orbit φ) 1 X) =ᶠ[𝓝 1] fun A => fderiv ℝ (orbit φ) A (A * X) := by
  filter_upwards [Units.nhds (1 : (Mat F)ˣ)]; rintro _ ⟨y, rfl⟩
  rw [(s.hasFDerivAt y).fderiv, orbit_unit]; exact congr(rightBy _ (fderiv ℝ (orbit φ) 1 $((y.inv_mul_cancel_left X).symm)))

variable (F) in
theorem exists_der : ∃ D : Mat F →ₗ[ℝ] Module.End ℂ (Fn F), (∀ X φ, Smooth (D X φ)) ∧ (∀ X φ, Smooth φ → D X φ = fderiv ℝ (orbit φ) 1 X) ∧
    ∀ φ, ∃ φ', Smooth φ' ∧ ∀ X, D X φ' = D X φ := by
  obtain ⟨p, e⟩ := (smooth F).subtype.exists_leftInverse_of_injective (by simp)
  have s (φ) : Smooth (p φ).1 := (p φ).2
  have d (φ) := (s φ).differentiableAt (by simp)
  refine ⟨.mk₂' ℝ ℂ (fun X φ => fderiv ℝ (orbit (p φ).1) 1 X) (by simp) (by simp) (fun X φ φ' => ?_) fun c X φ => ?_, fun X φ => ?_, fun X φ s => ?_,
    fun φ => ⟨_, s φ, fun X => congr(fderiv ℝ (orbit ($e (p φ)).1) 1 X)⟩⟩
  · rw [map_add]; exact congr($(fderiv_add (d φ) (d φ')) X)
  · rw [map_smul]; exact congr($(fderiv_const_smul (d φ) c) X)
  · exact (((s φ).fderiv_right (m := ∞) le_rfl).clm_apply (by fun_prop)).congr_of_eventuallyEq ((s φ).orbit_fderiv X)
  · exact congr(fderiv ℝ (orbit ($e ⟨φ, s⟩).1) 1 X)

def der : Mat F →ₗ[ℝ] Module.End ℂ (Fn F) := (exists_der F).choose

theorem smooth_der (X) (φ : Fn F) : Smooth (der X φ) := (exists_der F).choose_spec.1 X φ
theorem Smooth.der_eq (s : Smooth φ) (X) : der X φ = fderiv ℝ (orbit φ) 1 X := (exists_der F).choose_spec.2.1 X φ s

end Automorphic.Vectors

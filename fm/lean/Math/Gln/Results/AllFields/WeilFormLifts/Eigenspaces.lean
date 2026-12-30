import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex
open scoped ComplexOrder

noncomputable section
namespace SectionsAndComplements.Close.Gr.Lin
variable {G ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : G → Matrix ι ι ℂ} {B : G → Matrix κ κ ℂ} {ν : G → ℂ}

variable (A ν) in
def eig : Submodule ℂ (ι → ℂ) := ⨅ g, LinearMap.ker (A g - ν g • 1).mulVecLin

theorem mem_eig {v} : v ∈ eig A ν ↔ ∀ g, A g *ᵥ v = ν g • v := by
  simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem finrank_le {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} (b : Y * X = 1) (c : ∀ g, A g * X = X * B g) : Module.finrank ℂ (eig B ν) ≤ Module.finrank ℂ (eig A ν) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := X.mulVecLin.restrict fun v m => mem_eig.2 fun g => ?_) fun v w e => Subtype.ext ?_
  · rw [mulVecLin_apply, mulVec_mulVec, c, ← mulVec_mulVec, mem_eig.1 m, mulVec_smul]
  · have := congrArg (fun u : eig A ν => Y *ᵥ u.1) e
    simpa only [LinearMap.coe_restrict_apply, mulVecLin_apply, mulVec_mulVec, b, one_mulVec] using this

theorem finrank_iso {X : Matrix ι κ ℂ} {Y : Matrix κ ι ℂ} (a : X * Y = 1) (b : Y * X = 1) (c : ∀ g, A g * X = X * B g) : Module.finrank ℂ (eig A ν) = Module.finrank ℂ (eig B ν) :=
  (finrank_le a fun g => by rw [← Matrix.mul_one (Y * A g), ← a, Matrix.mul_assoc, ← Matrix.mul_assoc (A g), c, Matrix.mul_assoc X, ← Matrix.mul_assoc Y, b, Matrix.one_mul]).antisymm (finrank_le b c)

theorem block_mulVec {d : ι → ℕ} (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (v : (Σ i, Fin (d i)) → ℂ) (i a) : (blockDiagonal' M *ᵥ v) ⟨i, a⟩ = (M i *ᵥ fun b => v ⟨i, b⟩) a := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i (fun l _ ne => Finset.sum_eq_zero fun y _ => by rw [blockDiagonal'_apply_ne _ _ _ ne.symm, zero_mul]) (by simp)]
  exact Finset.sum_congr rfl fun y _ => by rw [blockDiagonal'_apply_eq]

theorem finrank_blocks {d : ι → ℕ} (M : ∀ i, G → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Module.finrank ℂ (eig (fun g => blockDiagonal' fun i => M i g) ν) = ∑ i, Module.finrank ℂ (eig (M i) ν) := by
  rw [← Module.finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { toFun v i := ⟨fun b => v.1 ⟨i, b⟩, mem_eig.2 fun g => funext fun a => (block_mulVec (fun i => M i g) v.1 i a).symm.trans (congrFun (mem_eig.1 v.2 g) ⟨i, a⟩)⟩
      invFun w := ⟨fun p => (w p.1).1 p.2, mem_eig.2 fun g => funext fun p => (block_mulVec (fun i => M i g) _ p.1 p.2).trans (congrFun (mem_eig.1 (w p.1).2 g) p.2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

theorem eig_smul (c l : G → ℂ) : eig (fun g => exp (c g) • A g) (fun g => exp (l g)) = eig A fun g => exp (l g - c g) := Submodule.ext fun v => by
  rw [mem_eig, mem_eig]
  refine forall_congr' fun g => ?_
  rw [smul_mulVec, ← add_sub_cancel (c g) (l g), exp_add, mul_smul, add_sub_cancel_left]
  exact (smul_right_injective _ (exp_ne_zero _)).eq_iff

theorem eig_bot {g} (u : A g ∈ unitaryGroup ι ℂ) (h : ‖ν g‖ ≠ 1) : eig A ν = ⊥ := (Submodule.eq_bot_iff _).2 fun v m => by
  have e : star (A g *ᵥ v) ⬝ᵥ (A g *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show (A g)ᴴ * A g = 1 from u.1, vecMul_one]
  rw [mem_eig.1 m, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', smul_eq_mul] at e
  by_contra ne
  have := (mul_eq_right₀ (mt dotProduct_star_self_eq_zero.1 ne)).1 e
  exact h ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast this))

omit [DecidableEq κ] in
theorem normal_blocks {d : ι → ℕ} (e : (Σ i, Fin (d i)) ≃ κ) (c : ι → ℂ) (U : ∀ i, unitaryGroup (Fin (d i)) ℂ) {M} (h : M = reindex e e (blockDiagonal' fun i => c i • (U i).val)) :
    M * Mᴴ = Mᴴ * M := by
  rw [h, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  refine congrArg (fun Z => (blockDiagonal' Z).submatrix _ _) (funext fun i => ?_)
  rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c i), show (U i).val * (U i).valᴴ = 1 from (U i).2.2, show (U i).valᴴ * (U i).val = 1 from (U i).2.1]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem continuous_blocks {X : Type} [TopologicalSpace X] {d : ι → ℕ} (e : (Σ i, Fin (d i)) ≃ κ) {p : X → ℝ} (c : Continuous p) (x : ι → ℝ) {U : ∀ i, X → unitaryGroup (Fin (d i)) ℂ}
    (h : ∀ i, Continuous (U i)) : Continuous fun z => reindex e e (blockDiagonal' fun i => exp (p z * x i) • (U i z).val) :=
  (Continuous.matrix_blockDiagonal' (continuous_pi fun i => ((continuous_ofReal.comp c).mul continuous_const).cexp.smul (continuous_subtype_val.comp (h i)))).matrix_reindex e e

theorem continuous_exp_mul {X : Type} [TopologicalSpace X] (c : ℂ) {p : X → ℝ} (h : Continuous p) : Continuous fun x => exp (c * p x) :=
  (continuous_const.mul (continuous_ofReal.comp h)).cexp

theorem continuous_scalar {X : Type} [TopologicalSpace X] {ν : X → ℂ} (h : Continuous ν) : Continuous fun x => scalar (Fin 1) (ν x) :=
  (continuous_pi fun _ => h).matrix_diagonal

end SectionsAndComplements.Close.Gr.Lin

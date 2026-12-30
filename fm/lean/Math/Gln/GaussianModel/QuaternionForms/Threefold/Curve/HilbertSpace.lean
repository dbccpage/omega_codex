import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Defs

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions

variable {α β γ : Vec} {c : ℍ} {r : ℝ}

namespace Grad

theorem summable_herm (α β : Vec) : Summable fun n => star (α.coord n) * β.coord n := .of_norm <| by
  simpa [Vec.coord] using lp.summable_mul (E := fun _ : ℕ => ℍ) (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two) α β

theorem coord_add (n) : (α + β).coord n = α.coord n + β.coord n := rfl
theorem coord_smul (n) : (r • α).coord n = r • α.coord n := rfl
theorem coord_op_smul (n) : (α <• c).coord n = α.coord n * c := rfl

def single (n : ℕ) : ℍ →L[ℝ] Vec := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℍ) 2 n

theorem coord_single (n m) : (single n c).coord m = (Pi.single n c : ℕ → ℍ) m := rfl

theorem herm_single (n) : herm (single n c) α = star c * α.coord n := by
  rw [herm, tsum_eq_single n] <;> simp +contextual [coord_single]

end Grad
open Grad

instance Vec.secondCountable : SecondCountableTopology Vec := by
  have s := (TopologicalSpace.IsSeparable.iUnion fun n => TopologicalSpace.isSeparable_range (single n).continuous).span (R := ℝ) |>.closure
  have : TopologicalSpace.SeparableSpace Vec := TopologicalSpace.isSeparable_univ_iff.1 <| s.mono fun α _ => by
    have : HasSum (fun n => single n (α.coord n)) α := lp.hasSum_single (E := fun _ : ℕ => ℍ) (p := 2) (by simp) α
    exact mem_closure_of_tendsto this (.of_forall fun _ => Submodule.sum_mem _ fun n _ => Submodule.subset_span (mem_iUnion.2 ⟨n, _, rfl⟩))
  infer_instance

instance Vec.isScalarTower : IsScalarTower ℝ ℍᵐᵒᵖ Vec := inferInstanceAs (IsScalarTower ℝ ℍᵐᵒᵖ (lp (fun _ : ℕ => ℍ) 2))

@[simp] theorem Vec.norm_op_smul : ‖α <• c‖ = ‖α‖ * ‖c‖ := by
  have h (α : Vec) (c : ℍ) : ‖α <• c‖ ≤ ‖α‖ * ‖c‖ := (norm_smul_le _ α).trans_eq (mul_comm _ _)
  obtain rfl | n := eq_or_ne c 0
  · simp
  exact (h α c).antisymm ((le_mul_inv_iff₀ (norm_pos_iff.2 n)).1 (by simpa [n] using h (α <• c) c⁻¹))

@[simp] theorem Vec.op_smul_coe : α <• (r : ℍ) = r • α :=
  lp.ext (E := fun _ : ℕ => ℍ) (p := 2) (funext fun n => Quaternion.mul_coe_eq_smul r (α.coord n))

@[simp] theorem star_herm : star (herm α β) = herm β α := by simp [herm, tsum_star]

@[simp] theorem re_herm : (herm α β).re = inner ℝ α β := by
  refine ((summable_herm α β).hasSum.map (QuaternionAlgebra.reₗ _ _ _ : ℍ →ₗ[ℝ] ℝ) Quaternion.continuous_re).unique ?_
  refine (lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ => ℍ) α β).congr_fun fun n => ?_
  change (star (α.coord n) * β.coord n).re = inner ℝ (α.coord n) (β.coord n)
  simp [Quaternion.inner_def]

theorem herm_self : herm α α = (‖α‖ ^ 2 : ℝ) := by
  rw [Quaternion.star_eq_self.1 (star_herm (α := α) (β := α)), re_herm, real_inner_self_eq_norm_sq]

@[simp] theorem herm_op_smul : herm α (β <• c) = herm α β * c := by simp [herm, coord_op_smul, ← mul_assoc, tsum_mul_right]
@[simp] theorem op_smul_herm : herm (α <• c) β = star c * herm α β := star_injective (by simp)

@[simp] theorem herm_add : herm α (β + γ) = herm α β + herm α γ := by
  simp only [herm, coord_add, mul_add, (summable_herm α β).tsum_add (summable_herm α γ)]

@[simp] theorem add_herm : herm (α + β) γ = herm α γ + herm β γ := star_injective (by simp)
@[simp] theorem herm_smul : herm α (r • β) = r • herm α β := by rw [← Vec.op_smul_coe, herm_op_smul, Quaternion.mul_coe_eq_smul]
@[simp] theorem smul_herm : herm (r • α) β = r • herm α β := star_injective (by simp)
@[simp] theorem herm_zero : herm α 0 = 0 := by simpa only [zero_smul] using herm_smul (α := α) (β := 0) (r := 0)
@[simp] theorem zero_herm : herm 0 α = 0 := star_injective (by simp)
@[simp] theorem herm_neg : herm α (-β) = -herm α β := by simpa only [neg_smul, one_smul] using herm_smul (α := α) (β := β) (r := -1)
@[simp] theorem neg_herm : herm (-α) β = -herm α β := star_injective (by simp)
@[simp] theorem sub_herm : herm (α - β) γ = herm α γ - herm β γ := by simp [sub_eq_add_neg]
@[simp] theorem herm_sub : herm α (β - γ) = herm α β - herm α γ := by simp [sub_eq_add_neg]

theorem norm_herm_le : ‖herm α β‖ ≤ ‖α‖ * ‖β‖ := by
  have := real_inner_le_norm (α <• herm α β) β
  rw [← re_herm, op_smul_herm, Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, Vec.norm_op_smul] at this
  nlinarith [mul_nonneg (norm_nonneg α) (norm_nonneg β), norm_nonneg (herm α β)]

def Grad.hermitianFormBilin : Vec →L[ℝ] Vec →L[ℝ] ℍ :=
  (LinearMap.mk₂ ℝ herm (by simp) (by simp) (by simp) (by simp)).mkContinuous₂ 1 fun _ _ => by simpa using norm_herm_le

theorem sum_herm {κ : Type*} {s : Finset κ} {α : κ → Vec} : herm (∑ i ∈ s, α i) β = ∑ i ∈ s, herm (α i) β := map_sum (hermitianFormBilin.flip β) α s
theorem herm_sum {κ : Type*} {s : Finset κ} {β : κ → Vec} : herm α (∑ i ∈ s, β i) = ∑ i ∈ s, herm α (β i) := map_sum (hermitianFormBilin α) β s
@[fun_prop] theorem continuous_herm : Continuous fun p : Vec × Vec => herm p.1 p.2 := hermitianFormBilin.continuous₂

theorem herm_eq_ratio : herm α β = ‖α‖ ^ 2 • ratio α β := by by_cases h : α = 0 <;> simp [ratio, h]

theorem herm_sub_ratio : herm α (β - α <• ratio α β) = 0 := by
  rw [herm_sub, herm_op_smul, herm_self, Quaternion.coe_mul_eq_smul, ← herm_eq_ratio, sub_self]

theorem norm_sub_op_smul : ‖β - α <• c‖ ^ 2 = ‖β - α <• ratio α β‖ ^ 2 + ‖α‖ ^ 2 * ‖ratio α β - c‖ ^ 2 := by
  rw [show β - α <• c = α <• (ratio α β - c) + (β - α <• ratio α β) by simp [sub_smul], norm_add_sq_real, ← re_herm, op_smul_herm, herm_sub_ratio,
    Vec.norm_op_smul]
  simp [mul_pow, add_comm]

theorem sum_starForm {J : Type} [Fintype J] [DecidableEq J] (o : J) (η η' θ : J → Vec) : ∑ j, ∑ k, starForm (fun _ => herm) o η η' θ θ j k =
    ((∏ s ∈ {o}ᶜ, ‖η' s‖ ^ 2) * ‖θ o + ∑ s ∈ {o}ᶜ, η s <• ratio (η' s) (θ s)‖ ^ 2 +
      ∑ j ∈ {o}ᶜ, (∏ s ∈ {o, j}ᶜ, ‖η' s‖ ^ 2) * ‖η j‖ ^ 2 * ‖θ j - η' j <• ratio (η' j) (θ j)‖ ^ 2 : ℝ) := by
  let ζ (s) := if s = o then θ o else η s <• ratio (η' s) (θ s)
  have P (S : Finset J) (j) (h : j ∉ S) : ∏ s ∈ Sᶜ, ‖η' s‖ ^ 2 = (∏ s ∈ (S ∪ {j})ᶜ, ‖η' s‖ ^ 2) * ‖η' j‖ ^ 2 := by
    rw [Finset.union_singleton, Finset.compl_insert, Finset.prod_erase_mul _ _ (by simpa)]
  have a (s) := herm_eq_ratio (α := η' s) (β := θ s)
  have b (s) : herm (θ s) (η' s) = ‖η' s‖ ^ 2 • star (ratio (η' s) (θ s)) := by rw [← star_herm, a]; simp
  have key (j k) : starForm (fun _ => herm) o η η' θ θ j k = (∏ s ∈ {o}ᶜ, ‖η' s‖ ^ 2) • herm (ζ j) (ζ k) + if j = k then if j ∈ ({o}ᶜ : Finset J) then
      (((∏ s ∈ {o, j}ᶜ, ‖η' s‖ ^ 2) * ‖η j‖ ^ 2 * ‖θ j - η' j <• ratio (η' j) (θ j)‖ ^ 2 : ℝ) : ℍ) else 0 else 0 := by
    simp only [starForm, re_herm, real_inner_self_eq_norm_sq, ζ]
    by_cases hj : j = o <;> by_cases hk : k = o
    · simp [hj, hk]
    · simp [hj, hk, P {o} k (by simpa), a, mul_smul]
    · simp [hj, hk, P {o} j (by simpa), b, mul_smul, Finset.pair_comm]
    by_cases e : j = k
    · subst e
      have := norm_sub_op_smul (α := η' j) (β := θ j) (c := 0)
      simp only [MulOpposite.op_zero, zero_smul, sub_zero] at this
      simp only [hj, ite_true, ite_false, herm_self, Quaternion.smul_coe, Finset.mem_compl, Finset.mem_singleton, not_false_eq_true, ← Quaternion.coe_add]
      congr 1
      simp [P {o} j (by simpa), this]
      ring
    · rw [P {o} j (by simpa), P ({o} ∪ {j}) k (by simp [hk, Ne.symm e]), Finset.union_assoc, ← Finset.insert_eq, ← Finset.insert_eq]
      simp [hj, hk, e, a, b, mul_smul, mul_assoc]
  have s : ∑ s, ζ s = θ o + ∑ s ∈ {o}ᶜ, η s <• ratio (η' s) (θ s) := by
    rw [Fintype.sum_eq_add_sum_compl o]
    exact congrArg₂ _ (ite_eq_left rfl) (Finset.sum_congr rfl fun s h => ite_eq_right (by simpa using h))
  simp only [key, Finset.sum_add_distrib, ← Finset.smul_sum, ← herm_sum, ← sum_herm, s, herm_self, Quaternion.smul_coe, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_mem, Finset.univ_inter, Quaternion.coe_add]
  exact congrArg _ (map_sum (algebraMap ℝ ℍ) _ _).symm

end QuaternionForms.Walls

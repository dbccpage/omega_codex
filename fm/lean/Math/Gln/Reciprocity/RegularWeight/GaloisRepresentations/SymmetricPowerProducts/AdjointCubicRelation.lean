import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.AdjointCubicRelation
variable {F : Type} [Field F]

def adjointCubic (M Mi : Matrix (Fin 2) (Fin 2) F) (c : F) (Y : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  M * (M * (M * Y * Mi) * Mi) * Mi - (c - 1) • (M * (M * Y * Mi) * Mi) + (c - 1) • (M * Y * Mi) - Y

theorem adjointCubic_explicit_inv_eq_zero (a b c d D : F) (hD : D ≠ 0) (hDd : a * d - b * c = D) (Y : Matrix (Fin 2) (Fin 2) F) :
    adjointCubic !![a, b; c, d] !![d / D, -b / D; -c / D, a / D] ((a + d) * ((d + a) / D)) Y = 0 := by
  rw [Matrix.eta_fin_two Y]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [adjointCubic, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    subst hDd
    ring

theorem det_ne_zero_and_inv_eq_fin_two {M Mi : Matrix (Fin 2) (Fin 2) F} (h : M * Mi = 1) :
    M.det ≠ 0 ∧ Mi = !![M 1 1 / M.det, -M 0 1 / M.det; -M 1 0 / M.det, M 0 0 / M.det] := by
  have hMi : Mi = M⁻¹ := (Matrix.inv_eq_right_inv h).symm
  have hdet : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    simp [Matrix.det_mul, h0] at this
  refine ⟨hdet, ?_⟩
  rw [hMi, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]

theorem adjointCubic_trace_mul_trace_eq_zero {M Mi : Matrix (Fin 2) (Fin 2) F} (h : M * Mi = 1) (Y : Matrix (Fin 2) (Fin 2) F) :
    adjointCubic M Mi (M.trace * Mi.trace) Y = 0 := by
  obtain ⟨hdet, hMi⟩ := det_ne_zero_and_inv_eq_fin_two h
  have ht : M.trace * Mi.trace = (M 0 0 + M 1 1) * ((M 1 1 + M 0 0) / M.det) := by
    rw [hMi]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    ring
  have key := adjointCubic_explicit_inv_eq_zero (M 0 0) (M 0 1) (M 1 0) (M 1 1) M.det hdet (by rw [Matrix.det_fin_two]) Y
  rw [← Matrix.eta_fin_two M, ← hMi] at key
  rw [ht]
  exact key

theorem comm_of_adjointCubic_eq_zero {M Mi : Matrix (Fin 2) (Fin 2) F} (h : M * Mi = 1) (h' : Mi * M = 1) {c : F}
    (hc : c ≠ M.trace * Mi.trace) {Y : Matrix (Fin 2) (Fin 2) F} (hY : adjointCubic M Mi c Y = 0) : M * Y = Y * M := by
  set τ := M.trace * Mi.trace
  have h1 := adjointCubic_trace_mul_trace_eq_zero h Y
  have key : (c - τ) • (M * (M * Y * Mi) * Mi - M * Y * Mi) = 0 := by
    rw [show (c - τ) • (M * (M * Y * Mi) * Mi - M * Y * Mi) = adjointCubic M Mi τ Y - adjointCubic M Mi c Y by
      simp only [adjointCubic]; module, h1, hY, sub_zero]
  rcases smul_eq_zero.mp key with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hc
  have hU : M * (M * Y * Mi - Y) * Mi = 0 := by rw [mul_sub, sub_mul]; exact h0
  have hU' : M * Y * Mi - Y = 0 := by
    have : Mi * (M * (M * Y * Mi - Y) * Mi) * M = M * Y * Mi - Y := by
      simp only [← mul_assoc, h', one_mul]
      rw [mul_assoc _ Mi M, h', mul_one]
    rw [← this, hU, mul_zero, zero_mul]
  have hY' : M * Y * Mi = Y := sub_eq_zero.mp hU'
  calc M * Y = M * Y * Mi * M := by rw [mul_assoc (M * Y), h', mul_one]
    _ = Y * M := by rw [hY']

theorem not_forall_adjointCubic_eq_zero {M Mi : Matrix (Fin 2) (Fin 2) F} (h : M * Mi = 1) (h' : Mi * M = 1) {c : F}
    (hc : c ≠ M.trace * Mi.trace) (h4 : M.trace * Mi.trace ≠ 4)
    (hY : ∀ Y : Matrix (Fin 2) (Fin 2) F, Y.trace = 0 → adjointCubic M Mi c Y = 0) : False := by
  have e1 := comm_of_adjointCubic_eq_zero h h' hc (hY !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two]))
  have e2 := comm_of_adjointCubic_eq_zero h h' hc (hY !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]))
  have a1 := congrFun (congrFun e1 1) 1
  have a2 := congrFun (congrFun e1 0) 1
  have a3 := congrFun (congrFun e2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  obtain ⟨hdet, hMi⟩ := det_ne_zero_and_inv_eq_fin_two h
  apply h4
  rw [hMi, Matrix.det_fin_two] at *
  simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  rw [a1, a3] at hdet ⊢
  rw [← a2] at hdet ⊢
  have h0 : M 0 0 ≠ 0 := by intro hz; simp [hz] at hdet
  simp only [mul_zero, sub_zero]
  field_simp
  ring

end DeRhamReciprocity.F.AdjointCubicRelation
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace GeneralizedEigenspaceMul
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pow_add_apply_zero {X Y : End K V} (hc : Commute X Y) {v : V} {k m : ℕ}
    (hx : (X ^ k) v = 0) (hy : (Y ^ m) v = 0) : ((X + Y) ^ (k + m)) v = 0 := by
  rw [hc.add_pow']
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [LinearMap.smul_apply]
  by_cases hi : k ≤ ij.1
  · have e : X ^ ij.1 * Y ^ ij.2 = Y ^ ij.2 * X ^ (ij.1 - k) * X ^ k := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]; exact ((hc.pow_pow _ _).eq)
    rw [e, Module.End.mul_apply, hx, map_zero, smul_zero]
  · have hj : m ≤ ij.2 := by omega
    have e : X ^ ij.1 * Y ^ ij.2 = X ^ ij.1 * Y ^ (ij.2 - m) * Y ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    rw [e, Module.End.mul_apply, hy, map_zero, smul_zero]

theorem mem_mul {f g : End K V} (hc : Commute f g) {α β : K} {v : V}
    (hf : v ∈ f.maxGenEigenspace α) (hg : v ∈ g.maxGenEigenspace β) :
    v ∈ (f * g).maxGenEigenspace (α * β) := by
  rw [End.mem_maxGenEigenspace] at hf hg ⊢
  obtain ⟨k, hk⟩ := hf
  obtain ⟨m, hm⟩ := hg
  have e : f * g - (α * β) • (1 : End K V) = (f - α • 1) * g + α • (g - β • 1) := by
    ext x; simp [smul_sub, mul_smul]
  have h1 : Commute (f - α • (1 : End K V)) g := hc.sub_left ((Commute.one_left g).smul_left α)
  have h2 : Commute (f - α • (1 : End K V)) (g - β • 1) := h1.sub_right ((Commute.one_right _).smul_right β)
  have h3 : Commute g (g - β • (1 : End K V)) := (Commute.refl g).sub_right ((Commute.one_right g).smul_right β)
  have hX : Commute ((f - α • (1 : End K V)) * g) (α • (g - β • 1)) := (h2.mul_left h3).smul_right α
  refine ⟨k + m, ?_⟩
  rw [e]
  refine pow_add_apply_zero hX ?_ ?_
  · rw [h1.mul_pow, (h1.pow_pow k k).eq, Module.End.mul_apply, hk, map_zero]
  · rw [smul_pow, LinearMap.smul_apply, hm, smul_zero]

theorem eq_bot_of_not {f : End K V} {μ : K} (h : ¬ f.HasEigenvalue μ) : f.maxGenEigenspace μ = ⊥ := by
  have h' : ¬ f.HasUnifEigenvalue μ ⊤ := by
    rwa [End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)]
  exact not_not.mp h'

variable [FiniteDimensional K V] [IsAlgClosed K]

theorem le_mul {f g : End K V} (hc : Commute f g) (α : K) :
    f.maxGenEigenspace α ≤ ⨆ (β : K) (_ : g.HasEigenvalue β), (f * g).maxGenEigenspace (α * β) := by
  have e : f.maxGenEigenspace α = ⨆ β, f.maxGenEigenspace α ⊓ g.genEigenspace β ⊤ := by
    rw [← Submodule.inf_iSup_genEigenspace (fun x hx => End.mapsTo_maxGenEigenspace_of_comm hc α hx)]
    rw [End.iSup_maxGenEigenspace_eq_top, inf_top_eq]
  rw [e]
  refine iSup_le fun β => ?_
  by_cases hβ : g.HasEigenvalue β
  · exact le_iSup₂_of_le β hβ fun v hv => mem_mul hc hv.1 hv.2
  · have : g.genEigenspace β ⊤ = ⊥ := eq_bot_of_not hβ
    rw [this, inf_bot_eq]; exact bot_le

end GeneralizedEigenspaceMul
end DeRhamReciprocity.F
end
end
section

noncomputable section
namespace DeRhamReciprocity.F
namespace PureGradingMul
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [IsAlgClosed K]

theorem grade_mul {f g : End K V} (hc : Commute f g) (N : K → ℝ) (hN : ∀ x y, N (x * y) = N x * N y)
    {q a : ℝ} (hq : 0 < q) (hg : ∀ β, g.HasEigenvalue β → N β = q ^ a) (r : ℝ) :
    (⨆ (γ : K) (_ : N γ = q ^ (r + a)), (f * g).maxGenEigenspace γ) =
      ⨆ (α : K) (_ : N α = q ^ r), f.maxGenEigenspace α := by
  set A := ⨆ (α : K) (_ : N α = q ^ r), f.maxGenEigenspace α
  set B := ⨆ (γ : K) (_ : N γ = q ^ (r + a)), (f * g).maxGenEigenspace γ
  set D := ⨆ (γ : K) (_ : N γ ≠ q ^ (r + a)), (f * g).maxGenEigenspace γ
  have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq a
  have hAB : A ≤ B := iSup₂_le fun α hα => (GeneralizedEigenspaceMul.le_mul hc α).trans
    (iSup₂_le fun β hβ => le_iSup₂_of_le (α * β) (by rw [hN, hα, hg β hβ, ← Real.rpow_add hq]) le_rfl)
  have hCD : ∀ α, N α ≠ q ^ r → f.maxGenEigenspace α ≤ D := fun α hα => (GeneralizedEigenspaceMul.le_mul hc α).trans
    (iSup₂_le fun β hβ => le_iSup₂_of_le (α * β) (by
      intro h; apply hα
      rw [hN, hg β hβ, Real.rpow_add hq] at h
      exact mul_right_cancel₀ hqa.ne' h) le_rfl)
  have htop : ⊤ ≤ A ⊔ D := by
    rw [← End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun α => ?_
    by_cases h : N α = q ^ r
    · exact le_sup_of_le_left (le_iSup₂_of_le α h le_rfl)
    · exact le_sup_of_le_right (hCD α h)
  have hind := End.independent_maxGenEigenspace (f * g)
  have hdisj : Disjoint B D := by
    exact hind.disjoint_biSup_biSup (s := {γ' | N γ' = q ^ (r + a)}) (t := {γ' | N γ' ≠ q ^ (r + a)})
      (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1)
  calc B = (A ⊔ D) ⊓ B := (inf_eq_right.mpr (le_top.trans htop)).symm
    _ = A ⊔ D ⊓ B := sup_inf_assoc_of_le D hAB
    _ = A := by rw [disjoint_iff.mp hdisj.symm, sup_bot_eq]

theorem pure_mul {f g : End K V} (hc : Commute f g) (N : K → ℝ) (hN : ∀ x y, N (x * y) = N x * N y)
    {q a b : ℝ} (hq : 0 < q) (hf : ∀ α, f.HasEigenvalue α → N α = q ^ a)
    (hg : ∀ β, g.HasEigenvalue β → N β = q ^ b) (γ : K) (h : (f * g).HasEigenvalue γ) :
    N γ = q ^ (a + b) := by
  by_contra hγ
  have hE : (f * g).maxGenEigenspace γ ≠ ⊥ :=
    (End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).mpr h
  apply hE
  have hle : (f * g).maxGenEigenspace γ ≤ ⨆ (γ' : K) (_ : γ' ∈ {x | x ≠ γ}), (f * g).maxGenEigenspace γ' := by
    refine le_top.trans ?_
    rw [← End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun α => ?_
    by_cases hα : f.HasEigenvalue α
    · refine (GeneralizedEigenspaceMul.le_mul hc α).trans (iSup₂_le fun β hβ => le_iSup₂_of_le (α * β) ?_ le_rfl)
      intro e; apply hγ
      rw [← e, hN, hf α hα, hg β hβ, Real.rpow_add hq]
    · rw [GeneralizedEigenspaceMul.eq_bot_of_not hα]; exact bot_le
  exact ((End.independent_maxGenEigenspace (f * g)).disjoint_biSup (by simp)).eq_bot_of_le hle

end PureGradingMul
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Classical

noncomputable section
namespace DeRhamReciprocity.F
namespace BlockPermutationMatrix

variable {F : Type} [Field F] {I : Type} [Fintype I] {D : ℕ}

def Blk (π : I → I) (X : I → Matrix (Fin D) (Fin D) F) : Matrix (I × Fin D) (I × Fin D) F :=
  fun s t => if t.1 = π s.1 then X s.1 s.2 t.2 else 0

theorem blk_mul (π ρ : I → I) (X Y : I → Matrix (Fin D) (Fin D) F) :
    Blk π X * Blk ρ Y = Blk (ρ ∘ π) (fun i => X i * Y (π i)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Blk, Matrix.mul_apply, Fintype.sum_prod_type, Function.comp]
  rw [Finset.sum_eq_single (π i)]
  · by_cases h : j = ρ (π i) <;> simp [h]
  · intro k _ hk
    simp [hk]
  · simp

theorem blk_one : Blk (fun i : I => i) (fun _ => (1 : Matrix (Fin D) (Fin D) F)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : j = i
  · subst h
    simp [Blk, Matrix.one_apply]
  · have h' : (i, a) ≠ (j, b) := fun e => h (congrArg Prod.fst e).symm
    simp [Blk, h, Matrix.one_apply_ne h']

theorem blk_tr (π ρ : I → I) (h1 : ∀ i, ρ (π i) = i) (h2 : ∀ j, π (ρ j) = j) (X : I → Matrix (Fin D) (Fin D) F) :
    (Blk π X)ᵀ = Blk ρ (fun j => (X (ρ j))ᵀ) := by
  ext ⟨j, b⟩ ⟨i, a⟩
  simp only [Blk, Matrix.transpose_apply]
  by_cases h : i = ρ j
  · subst h
    simp [h2]
  · have h' : j ≠ π i := fun e => h (by rw [e, h1])
    simp [h, h']

theorem blk_smul (r : F) (π : I → I) (X : I → Matrix (Fin D) (Fin D) F) :
    r • Blk π X = Blk π (fun i => r • X i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Blk, Matrix.smul_apply]
  split_ifs <;> simp

theorem blk_congr {π π' : I → I} {X X' : I → Matrix (Fin D) (Fin D) F} (hπ : ∀ i, π i = π' i)
    (hX : ∀ i, X i = X' i) : Blk π X = Blk π' X' := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Blk, hπ, hX]

end BlockPermutationMatrix
end DeRhamReciprocity.F
end
end

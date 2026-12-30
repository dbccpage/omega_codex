import Mathlib

noncomputable section
namespace Automorphic.Shimura
open ComplexConjugate Finsupp InnerProductSpace
variable {ι H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem exists_contraction [CompleteSpace H] [CompleteSpace E] (a : ι → H) (b : ι → E) (h : ∀ c, ‖linearCombination ℂ b c‖ ≤ ‖linearCombination ℂ a c‖) :
    ∃ V : H →L[ℂ] E, ‖V‖ ≤ 1 ∧ ∀ i, V (a i) = b i := by
  let K := (linearCombination ℂ a).range.topologicalClosure
  let e := (linearCombination ℂ a).codRestrict K fun c => subset_closure ⟨c, rfl⟩
  have d : DenseRange e := Subtype.dense_iff.2 (by rw [← Set.range_comp]; exact le_rfl)
  have l (c) : ‖linearCombination ℂ b c‖ ≤ 1 * ‖e c‖ := (h c).trans_eq (one_mul _).symm
  refine ⟨(linearCombination ℂ b).extendOfNorm e ∘L K.orthogonalProjectionOnto, ?_, fun i => ?_⟩
  · grw [ContinuousLinearMap.opNorm_comp_le, LinearMap.opNorm_extendOfNorm_le d zero_le_one l, K.orthogonalProjectionOnto_norm_le, one_mul]
  · rw [show a i = e (single i 1) from show _ = linearCombination ℂ a _ by simp, ContinuousLinearMap.comp_apply, K.orthogonalProjectionOnto_mem_subspace_eq_self, LinearMap.extendOfNorm_eq d ⟨1, l⟩]
    simp

def quad (G : ι → ι → ℂ) (c : ι →₀ ℂ) : ℂ := ∑ n ∈ c.support, ∑ m ∈ c.support, c n * conj (c m) * G n m

theorem quad_add (G K : ι → ι → ℂ) (c) : quad (G + K) c = quad G c + quad K c := by simp [quad, mul_add, Finset.sum_add_distrib]

theorem norm_combination (u : ι → H) (c) : ‖linearCombination ℂ u c‖ = √(quad (fun n m => ⟪u m, u n⟫_ℂ) c).re := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), linearCombination_apply, Finsupp.sum, _root_.inner_sum]
  simp only [inner_smul_right, _root_.sum_inner, inner_smul_left, quad, Finset.mul_sum, mul_assoc]; rfl

structure SatisfiesWaveEquation (M : ℝ) (G : ℕ → ℕ → ℂ) : Prop where
  symm (n m) : conj (G n m) = G m n
  nonneg (c) : 0 ≤ (quad G c).re
  wave (n m) : G (n + 2) (m + 1) + G n (m + 1) = G (n + 1) (m + 2) + G (n + 1) m
  growth : ∃ C, ∀ n, ‖G n n‖ ≤ C * (M ^ n) ^ 2

variable {M : ℝ} {G K : ℕ → ℕ → ℂ}

theorem SatisfiesWaveEquation.zero : SatisfiesWaveEquation M 0 := ⟨by simp, by simp [quad], by simp, 0, by simp⟩

theorem SatisfiesWaveEquation.add (h : SatisfiesWaveEquation M G) (k : SatisfiesWaveEquation M K) : SatisfiesWaveEquation M (G + K) where
  symm := by simp [h.symm, k.symm]
  nonneg c := by rw [quad_add]; exact add_nonneg (h.nonneg c) (k.nonneg c)
  wave n m := by simp only [Pi.add_apply]; linear_combination h.wave n m + k.wave n m
  growth := have ⟨A, a⟩ := h.growth; have ⟨B, b⟩ := k.growth; ⟨A + B, fun n => (norm_add_le_of_le (a n) (b n)).trans_eq (add_mul ..).symm⟩

theorem SatisfiesWaveEquation.exists_vectors (h : SatisfiesWaveEquation M G) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (u : ℕ → H),
    G = fun n m => ⟪u m, u n⟫_ℂ := by
  let c : PreInnerProductSpace.Core ℂ (ℕ →₀ ℂ) := {
    inner a b := b.sum fun n x => a.sum fun m y => x * conj y * G n m
    conj_inner_symm a b := by rw [Finsupp.sum_comm]; simp [Finsupp.sum, h.symm, mul_comm]
    re_inner_nonneg := h.nonneg
    add_left a b c := by simp [sum_add_index', mul_add, add_mul]
    smul_left a b r := by simp [sum_smul_index', Finsupp.mul_sum, mul_assoc, mul_left_comm] }
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let := InnerProductSpace.ofCore c
  refine ⟨UniformSpace.Completion (ℕ →₀ ℂ), inferInstance, inferInstance, inferInstance, fun n => (single n (1 : ℂ) : ℕ →₀ ℂ), funext₂ fun n m => ?_⟩
  rw [UniformSpace.Completion.inner_coe]
  change _ = (single n (1 : ℂ)).sum fun n x => (single m (1 : ℂ)).sum fun m y => x * conj y * G n m
  simp

end Automorphic.Shimura

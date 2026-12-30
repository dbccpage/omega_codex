import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finiteness

namespace SteinbergRankThree.Analysis.Standard.Euler

open Matrix Module Finset

variable {k : Type} [Field k]

theorem exists_row {x : Fin 3 → k} (h : x ≠ 0) (j) : ∃ A : Matrix (Fin 3) (Fin 3) k, A.det ≠ 0 ∧ A j = x := by
  obtain ⟨i, z : x i ≠ 0⟩ := Function.ne_iff.1 h
  refine ⟨(updateRow 1 i x).submatrix (Equiv.swap j i) id, ?_, by ext; simp⟩
  rw [det_permute, ← cramer_transpose_apply, transpose_one, cramer_one]
  exact mul_ne_zero ((Units.isUnit _).map (Int.castRingHom k)).ne_zero z

theorem exists_smul_row {A B : Matrix (Fin 3) (Fin 3) k} (e : A * B = 1) (x j) : (∃ c : k, c • A j = x) ↔ ∀ l ≠ j, (x ᵥ* B) l = 0 := by
  refine ⟨fun ⟨c, h⟩ l n => ?_, fun h => ⟨(x ᵥ* B) j, ?_⟩⟩
  · rw [← h, smul_vecMul, ← mul_apply_eq_vecMul, e]; simp [n.symm]
  · conv_rhs => rw [← vecMul_one x, ← mul_eq_one_comm.1 e, ← vecMul_vecMul, vecMul_eq_sum]
    exact (Fintype.sum_eq_single (f := fun l => (x ᵥ* B) l • A l) j fun l n => by simp [h l n]).symm

variable [Fintype k]

theorem card_range_eq {X Y : Type} {f : X → Y} (ρ : X → Fin 3 → k) (z : ∀ a, ρ a ≠ 0) (s : ∀ x ≠ 0, ∃ a, ρ a = x)
    (h : ∀ a b, f a = f b ↔ ∃ c : k, c • ρ b = ρ a) : (Set.range f).ncard = 1 + Fintype.card k + Fintype.card k ^ 2 := by
  let g (a) := Projectivization.mk k _ (z a)
  have e : Setoid.ker f = .ker g := Setoid.ext fun a b => (h a b).trans (Projectivization.mk_eq_mk_iff' ..).symm
  have o : g.Surjective := Projectivization.ind fun x n => (s x n).imp fun a e => by simp [g, e]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Setoid.quotientKerEquivRange f), e, Nat.card_congr (Setoid.quotientKerEquivOfSurjective g o),
    Projectivization.card_of_finrank k _ (finrank_fin_fun k)]
  simp [sum_range_succ]

open Classical in
theorem moebius (A : Matrix (Fin 3) (Fin 3) k) {q : ℂ} (c : Fintype.card k = q) : (q - 1) * (if A.det ≠ 0 then 1 else 0) =
    q - 1 - (∑ x ∈ {0}ᶜ, if A *ᵥ x = 0 then 1 else 0) + q * (∑ y ∈ {0}ᶜ, if ∀ i, ∃ c : k, c • y = A i then 1 else 0) -
      (q - 1) * q ^ 3 * if A = 0 then 1 else 0 := by
  have count (V : Submodule k (Fin 3 → k)) {P : _ → Prop} [DecidablePred P] (h : ∀ x ≠ 0, P x ↔ x ∈ V) :
      (∑ x ∈ {0}ᶜ, if P x then 1 else 0) = q ^ finrank k V - 1 := by
    rw [sum_congr rfl fun x m => if_congr (h x (by simpa using m)) rfl rfl, eq_sub_of_add_eq (sum_compl_add_sum (M := ℂ) _ _), sum_boole,
      ← Fintype.card_subtype, card_eq_pow_finrank (K := k) (V := V)]
    simp [c, filter_singleton]
  let W := Submodule.span k (.range A.row)
  have r : finrank k W + finrank k (LinearMap.ker A.mulVecLin) = 3 := by
    rw [← rank_eq_finrank_span_row]; exact A.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)
  have d : A.det ≠ 0 ↔ finrank k (LinearMap.ker A.mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]; exact mulVec_injective_iff_isUnit.symm
  have z : A = 0 ↔ finrank k W = 0 := by rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot, Set.forall_mem_range]; exact funext_iff
  have l (y) : (∀ i, ∃ c : k, c • y = A i) ↔ W ≤ k ∙ y := by
    rw [Submodule.span_le, Set.range_subset_iff]; exact forall_congr' fun _ => Submodule.mem_span_singleton.symm
  rw [count (LinearMap.ker A.mulVecLin) (P := fun x => A *ᵥ x = 0) fun _ _ => .rfl]
  simp only [d, z, l, Nat.eq_sub_of_add_eq' r]
  obtain e | e | e : finrank k W = 0 ∨ finrank k W = 1 ∨ finrank k W = 2 ∨ finrank k W = 3 := by omega
  · rw [count ⊤ (by simp [Submodule.finrank_eq_zero.1 e]), e]; simp; ring
  · rw [count W fun y n => ?_, e]
    · simp; ring
    have s := (finrank_span_singleton (K := k) n).trans e.symm
    rw [← Submodule.span_singleton_le_iff_mem]
    exact ⟨fun h => (Submodule.eq_of_le_of_finrank_eq h s.symm).ge, fun h => (Submodule.eq_of_le_of_finrank_eq h s).ge⟩
  · rw [count ⊥ fun y n => iff_of_false (fun h => by have := (Submodule.finrank_mono h).trans_eq (finrank_span_singleton n); omega) n]
    obtain e | e := e <;> rw [e] <;> simp

end SteinbergRankThree.Analysis.Standard.Euler

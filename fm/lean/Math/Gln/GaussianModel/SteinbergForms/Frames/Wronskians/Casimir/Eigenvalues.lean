import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open Finset Matrix Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α] {E : Fin (𝔪 + 1) → Fin (𝔪 + 1) → Matrix α α K} {w : α → Fin (𝔪 + 1) → ℕ}

structure IsRep (E : Fin (𝔪 + 1) → Fin (𝔪 + 1) → Matrix α α K) (w : α → Fin (𝔪 + 1) → ℕ) : Prop where
  rel (a b c d) : E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - if a = d then E c b else 0
  diag (a) : E a a = diagonal fun e => (w e a : K)

def cas (E : Fin (𝔪 + 1) → Fin (𝔪 + 1) → Matrix α α K) := ∑ a, ∑ b, E a b * E b a

omit [DecidableEq α] in
theorem casimir_transpose : cas (fun a b => (E b a)ᵀ) = (cas E)ᵀ := by simp [cas, transpose_sum]

namespace IsRep
variable (h : IsRep E w)
include h

theorem transpose : IsRep (fun a b => (E b a)ᵀ) w where
  rel a b c d := by simpa [apply_ite Matrix.transpose, eq_comm (a := c), eq_comm (a := d)] using congrArg Matrix.transpose (h.rel d c b a)
  diag a := by simp [h.diag]

theorem map {L : Type} [Field L] (f : K →+* L) : IsRep (fun a b => f.mapMatrix (E a b)) w where
  rel a b c d := by simpa only [map_sub, map_mul, apply_ite f.mapMatrix, map_zero] using congrArg f.mapMatrix (h.rel a b c d)
  diag a := by simp [h.diag]

theorem commute (c d) : Commute (cas E) (E c d) := by
  have k (x y z : Matrix α α K) : x * y * z - z * (x * y) = x * (y * z - z * y) + (x * z - z * x) * y := by noncomm_ring
  refine sub_eq_zero.1 ?_
  simp only [cas, sum_mul, mul_sum, ← sum_sub_distrib, k, h.rel]
  simp [mul_sub, sub_mul, sum_add_distrib]

theorem diag_apply (a v e) : (E a a *ᵥ v) e = w e a * v e := by rw [h.diag, mulVec_diagonal]

variable [CharZero K]

theorem weight_eq {a b e f} (n : E a b e f ≠ 0) (c) : w e c + (if b = c then 1 else 0) = w f c + if a = c then 1 else 0 := by
  have k := congrFun₂ (h.rel a b c c) e f
  rw [h.diag, Matrix.sub_apply, mul_diagonal, diagonal_mul] at k
  refine Nat.cast_injective (R := K) (mul_right_cancel₀ n ?_)
  split_ifs at k ⊢ <;> subst_vars <;> simp only [Matrix.sub_apply, Matrix.zero_apply] at k <;> push_cast <;> linear_combination -k

variable {U : Submodule K (α → K)} (s : ∀ a b, ∀ v ∈ U, E a b *ᵥ v ∈ U)
include s

theorem exists_pure {v e} (m : v ∈ U) (n : v e ≠ 0) (S : Finset α) : ∃ u ∈ U, u e ≠ 0 ∧ ∀ f ∈ S, u f ≠ 0 → w f = w e := by
  induction S using Finset.induction with
  | empty => exact ⟨v, m, n, by simp⟩
  | insert f S _ i =>
    obtain ⟨u, m, n, i⟩ := i
    by_cases k : w f = w e
    · exact ⟨u, m, n, by simpa [k] using i⟩
    obtain ⟨a, k⟩ := Function.ne_iff.1 k
    refine ⟨E a a *ᵥ u - (w f a : K) • u, sub_mem (s _ _ _ m) (U.smul_mem _ m), ?_⟩
    simp +contextual [h.diag_apply, ← sub_mul, sub_eq_zero, n, k.symm, i]

theorem exists_eigen {v e} (m : v ∈ U) (n : v e ≠ 0) : ∃ k : ℕ, ∑ a, w e a ^ 2 ≤ k ∧ ∃ u ∈ U, u ≠ 0 ∧ cas E *ᵥ u = (k : K) • u := by
  obtain ⟨f, ⟨x, m', n'⟩, top⟩ := Set.exists_max_image {e | ∃ v ∈ U, v e ≠ 0} (fun e => ∑ a, w e a ^ 2) (Set.toFinite _) ⟨e, v, m, n⟩
  obtain ⟨u, mu, nu, pure⟩ := h.exists_pure s m' n' univ
  have dia (a) : E a a *ᵥ u = (w f a : K) • u := funext fun g => by
    by_cases z : u g = 0
    exacts [by simp [h.diag_apply, z], by simp [h.diag_apply, pure g (mem_univ _) z]]
  have up {a b} (ne : a ≠ b) (le : w f b ≤ w f a) : E a b *ᵥ u = 0 := funext fun g => by_contra fun z => by
    obtain ⟨g', -, k⟩ := exists_ne_zero_of_sum_ne_zero z
    have q := h.weight_eq (left_ne_zero_of_mul k)
    rw [pure g' (mem_univ _) (right_ne_zero_of_mul k)] at q
    have r := congrArg (fun x : Fin (𝔪 + 1) → ℕ => ∑ c, x c ^ 2) (funext q)
    have t := top g ⟨_, s a b u mu, z⟩
    specialize q b
    simp [add_sq, sum_add_distrib, ne] at r q; omega
  refine ⟨∑ a, ∑ b, if a = b then w f a ^ 2 else w f a - w f b, (top e ⟨v, m, n⟩).trans (sum_le_sum fun a _ => ?_), u, mu, fun z => nu (congrFun z f), ?_⟩
  · exact le_trans (by simp) (single_le_sum (by simp) (mem_univ a))
  simp only [cas, sum_mulVec, Nat.cast_sum, sum_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with ne
  · simp [← ne, ← mulVec_mulVec, dia, mulVec_smul, sq, mul_smul]
  obtain le | le := le_total (w f a) (w f b)
  · simp [← mulVec_mulVec, up (Ne.symm ne) le, le]
  · simpa [sub_mulVec, ← mulVec_mulVec, up ne le, dia, le, sub_smul] using congrArg (· *ᵥ u) (h.rel a b b a)

omit s

theorem mem_eigen {c : K} {v e} (m : v ∈ End.maxGenEigenspace (cas E).toLin' c) (n : v e ≠ 0) : ∃ k : ℕ, ∑ a, w e a ^ 2 ≤ k ∧ k = c := by
  obtain ⟨k, le, u, m, n, q⟩ := h.exists_eigen (fun a b => End.mapsTo_maxGenEigenspace_of_comm ((h.commute a b).map toLinAlgEquiv') c) m n
  refine ⟨k, le, by_contra fun ne => n ?_⟩
  exact Submodule.disjoint_def.1 (End.disjoint_genEigenspace (cas E).toLin' ne 1 ⊤) u (End.mem_eigenspace_iff.2 q) m

theorem root_eq {c : K} (r : c ∈ (cas E).charpoly.roots) : ∃ (e : α) (k : ℕ), ∑ a, w e a ^ 2 ≤ k ∧ k = c := by
  obtain ⟨v, m, n⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly (cas E).toLin' c).2 (by simpa using Polynomial.isRoot_of_mem_roots r)).exists_hasEigenvector
  exact (Function.ne_iff.1 n).imp fun e => h.mem_eigen (End.eigenspace_le_maxGenEigenspace m)

theorem splits : (cas E).charpoly.Splits := by
  let f := algebraMap K (AlgebraicClosure K)
  refine .of_splits_map f (IsAlgClosed.splits _) fun c r => ?_
  rw [← charpoly_map, ← RingHom.mapMatrix_apply] at r
  obtain ⟨-, k, -, rfl⟩ := (h.map f).root_eq (c := c) (by simpa only [cas, map_sum, map_mul] using r)
  exact natCast_mem _ k

theorem exists_short {c t : ℝ} {T : ℕ} (low : ∀ e, c ≤ (∑ a, w e a ^ 2 : ℕ)) (tr : (cas E).trace = T) : ∃ R : Submodule K (α → K),
    (Fintype.card α - finrank K R) * t ≤ T - Fintype.card α * c ∧
      ∀ M, Commute (cas E) M → ∀ v ∈ R, ∀ e, (M *ᵥ v) e ≠ 0 → (∑ a, w e a ^ 2 : ℕ) ≤ c + t := by
  classical
  have j := Nat.cast_injective (R := K)
  have : CanLift K ℕ (↑) fun x => ∃ k : ℕ, k = x := ⟨fun _ => id⟩
  obtain ⟨s, r⟩ := CanLift.prf (β := Multiset ℕ) (cas E).charpoly.roots fun x m => let ⟨_, k, _, e⟩ := h.root_eq m; ⟨k, e⟩
  have card : Fintype.card α = s.card := by simpa [← r] using h.splits.natDegree_eq_card_roots
  obtain rfl : T = s.sum := j (by rw [← tr, trace_eq_sum_roots_charpoly_of_splits h.splits, ← r, Nat.cast_multiset_sum])
  let V (k : ℕ) := End.maxGenEigenspace (cas E).toLin' (k : K)
  have rank (S : Finset ℕ) : finrank K ↥(⨆ k ∈ S, V k) = ∑ k ∈ S, s.count k := by
    induction S using Finset.induction with
    | empty => simp
    | insert k S n i =>
      have d : Disjoint (V k) (⨆ k ∈ S, V k) := ((End.independent_maxGenEigenspace _).comp j).disjoint_biSup (y := S) n
      have q := Submodule.finrank_sup_add_finrank_inf_eq (V k) (⨆ k ∈ S, V k)
      rw [d.eq_bot, finrank_bot, add_zero] at q
      rw [Finset.iSup_insert, q, i, sum_insert n, LinearMap.finrank_maxGenEigenspace_eq, charpoly_toLin', ← Polynomial.count_roots, ← r,
        Multiset.count_map_eq_count' _ _ j]
  refine ⟨⨆ k ∈ s.toFinset.filter fun k : ℕ => k ≤ c + t, V k, ?_, fun M o v m e n => by_contra fun big => n ?_⟩
  · rw [rank, card, ← s.toFinset_sum_count_eq, sum_multiset_count, sum_filter]; push_cast
    simp only [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun k m => ?_
    obtain ⟨e, k', le, q⟩ := h.root_eq (r ▸ Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 m))
    have : c ≤ k := (low e).trans (Nat.cast_le.2 (j q ▸ le))
    have : (0 : ℝ) ≤ s.count k := by positivity
    simp only [smul_eq_mul, Nat.cast_mul]; split_ifs <;> nlinarith
  · refine (iSup₂_le fun k m v hv => by_contra fun n => big ?_ : _ ≤ LinearMap.ker (LinearMap.proj e ∘ₗ M.toLin')) m
    obtain ⟨k', le, q⟩ := h.mem_eigen (End.mapsTo_maxGenEigenspace_of_comm (o.map toLinAlgEquiv') _ hv) (e := e) n
    exact (Nat.cast_le.2 (j q ▸ le)).trans (mem_filter.1 m).2

end IsRep
end SteinbergForms.Lam.Casimir

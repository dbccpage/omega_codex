import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace FormsAsCovers.Graph.Horoball
open Matrix Finset Module

structure Blocks (n k : ℕ) where
  blk : Fin n → Fin k
  M : Matrix (Fin n) (Fin n) ℤ
  block {a b} : blk a ≠ blk b → M a b = 0
  turn (i) : M = 0 ∧ #{a | blk a = i} = 1 ∨ M * M = -1 ∧ #{a | blk a = i} = 2

namespace Blocks
variable {n k : ℕ} (B : Blocks n k) (i : Fin k) (R : Type*) [CommRing R] {K : Type*} [Field K]

@[simps] def dual : Blocks n k := ⟨B.blk, B.Mᵀ, fun h => B.block h.symm, fun i => (B.turn i).imp (.imp_left fun h => by simp [h])
  (.imp_left fun h => by simp [← transpose_mul, h])⟩

@[simp] theorem dual_dual : B.dual.dual = B := rfl

def mat : Matrix (Fin n) (Fin n) R := (Int.castRingHom R).mapMatrix B.M

theorem mat_dual : B.dual.mat R = (B.mat R)ᵀ := rfl

theorem mat_block {a b} (h : B.blk a ≠ B.blk b) : B.mat R a b = 0 := by simp [mat, B.block h]

theorem mat_zero (h : B.M = 0) : B.mat R = 0 := by rw [mat, h, map_zero]

theorem mat_sq (h : B.M * B.M = -1) : B.mat R * B.mat R = -1 := by rw [mat, ← map_mul, h, map_neg, map_one]

variable {R}

theorem map_mulVec {S : Type*} [CommRing S] (f : R →+* S) (y : Fin n → R) : (fun a => f ((B.mat R *ᵥ y) a)) = B.mat S *ᵥ fun a => f (y a) := by
  ext; simp [mat, mulVec, dotProduct]

theorem exists_mem : ∃ a, B.blk a = i := by
  have : 0 < #{a | B.blk a = i} := by obtain h | h := B.turn i <;> omega
  simpa [Finset.Nonempty] using card_pos.1 this

theorem mulVec_eq_zero {y : Fin n → R} {a} (h : ∀ b, B.blk b = B.blk a → y b = 0) : (B.mat R *ᵥ y) a = 0 :=
  Finset.sum_eq_zero (s := univ) (f := fun b => B.mat R a b * y b) fun b _ => by
    by_cases e : B.blk b = B.blk a
    · simp [h b e]
    · simp [B.mat_block R (Ne.symm e)]

def IsDual (x ξ : Fin n → Fin n → R) : Prop := ∀ a b, B.blk a ≠ i → B.blk b ≠ i → ξ a ⬝ᵥ x b = if a = b then 1 else 0

def Kills (ξ : Fin n → Fin n → R) (y : Fin n → R) : Prop := ∀ a, B.blk a ≠ i → ξ a ⬝ᵥ y = 0

variable {B i} {x ξ : Fin n → Fin n → K} {y w η : Fin n → K}

theorem IsDual.sum (d : B.IsDual i x ξ) (f : Fin n → K) {a} (h : B.blk a ≠ i) : ξ a ⬝ᵥ ∑ b with B.blk b ≠ i, f b • x b = f a := by
  rw [dotProduct_sum, sum_congr rfl fun b m => by rw [dotProduct_smul, d a b h (mem_filter.1 m).2]]
  simp [h]

theorem IsDual.spans (d : B.IsDual i x ξ) (sq : ∀ s : K, s * s ≠ -1) (z : y ≠ 0) (h : B.Kills i ξ y) (h' : B.Kills i ξ (B.mat K *ᵥ y))
    (m : B.Kills i ξ w) : ∃ s t : K, s • y + t • B.mat K *ᵥ y = w := by
  let f : (Fin n → K) →ₗ[K] {a // B.blk a ≠ i} → K := mulVecLin (.of fun a => ξ a)
  have mem {y} (h : B.Kills i ξ y) : y ∈ f.ker := LinearMap.mem_ker.2 (funext fun a => h a a.2)
  have onto : f.range = ⊤ := LinearMap.range_eq_top.2 fun g =>
    ⟨_, funext fun a => (d.sum (fun b => if h : B.blk b ≠ i then g ⟨b, h⟩ else 0) a.2).trans (dite_eq_left a.2)⟩
  have dim : finrank K f.ker = #{a | B.blk a = i} := by
    have a := f.finrank_range_add_finrank_ker
    have b := card_filter_add_card_filter_not (s := univ) (B.blk · = i)
    rw [onto, finrank_top, finrank_pi, finrank_pi, Fintype.card_subtype] at a
    simp only [ne_eq, card_univ] at a b
    omega
  refine Submodule.mem_span_pair.1 ((Submodule.eq_of_le_of_finrank_le (S₂ := f.ker) (Submodule.span_le.2 (Set.pair_subset (mem h) (mem h'))) ?_).ge (mem m))
  obtain ⟨-, c⟩ | ⟨e, c⟩ := B.turn i
  · rw [dim, c, ← finrank_span_singleton (K := K) z]
    exact Submodule.finrank_mono (Submodule.span_mono (by simp))
  have : LinearIndependent K ![y, B.mat K *ᵥ y] := (LinearIndependent.pair_iff' z).2 fun s q => sq s <| smul_left_injective K z <| by
    have := congrArg (B.mat K *ᵥ ·) q
    simp only [mulVec_mulVec, B.mat_sq K e, mulVec_smul, neg_mulVec, one_mulVec] at this
    simpa [mul_smul, q] using this
  have := finrank_span_eq_card this
  rw [range_cons_cons_empty] at this
  simp [this, dim, c]

theorem IsDual.eq_zero (d : B.IsDual i x ξ) (sq : ∀ s : K, s * s ≠ -1) (z : y ≠ 0) (h : B.Kills i ξ y) (h' : B.Kills i ξ (B.mat K *ᵥ y))
    (m : B.Kills i x η) (a : η ⬝ᵥ y = 0) (b : η ⬝ᵥ B.mat K *ᵥ y = 0) : η = 0 := by
  refine dotProduct_eq_zero _ fun w => ?_
  obtain ⟨s, t, e⟩ := d.spans sq z h h' (w := w - ∑ b with B.blk b ≠ i, (ξ b ⬝ᵥ w) • x b) fun a h => by rw [dotProduct_sub, d.sum _ h, sub_self]
  have := congrArg (η ⬝ᵥ ·) e
  simp only [dotProduct_add, dotProduct_smul, a, b, dotProduct_sub, dotProduct_sum] at this
  rw [sum_eq_zero fun b q => by rw [dotProduct_comm η, m b (mem_filter.1 q).2, smul_zero]] at this
  simpa using this.symm

theorem spans [LinearOrder K] [IsStrictOrderedRing K] (z : y ≠ 0) (h : ∀ a, B.blk a ≠ i → y a = 0) (m : ∀ a, B.blk a ≠ i → w a = 0) :
    ∃ s t : K, s • y + t • B.mat K *ᵥ y = w :=
  IsDual.spans (i := i) (x := (Pi.single · 1)) (ξ := (Pi.single · 1)) (fun a b _ _ => by simp [Pi.single_apply, eq_comm]) (fun s => by nlinarith) z
    (by simpa [Kills] using h) (fun a q => by simpa using B.mulVec_eq_zero fun b e => h b (e ▸ q)) (by simpa [Kills] using m)

end Blocks
end FormsAsCovers.Graph.Horoball

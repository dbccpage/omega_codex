import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SemistableCompatibility
namespace VanishingMinorsRank

open Module

variable {F : Type} [Field F]

theorem exists_linearIndependent_cols_of_le_rank {a b : Type} [Fintype a] [Fintype b] (s : ℕ) (A : Matrix a b F)
    (h : s ≤ A.rank) : ∃ c : Fin s → b, Function.Injective c ∧ LinearIndependent F (fun k => A.col (c k)) := by
  obtain ⟨κ, f, hf, hsp, hli⟩ := exists_linearIndependent' F A.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hr : finrank F (Submodule.span F (Set.range (A.col ∘ f))) = Fintype.card κ := finrank_span_eq_card hli
  rw [hsp, ← Matrix.rank_eq_finrank_span_cols] at hr
  have hs : s ≤ Fintype.card κ := hr ▸ h
  let e : Fin s ↪ κ := (Fin.castLEEmb hs).trans (Fintype.equivFin κ).symm.toEmbedding
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  exact hli.comp e e.injective

theorem det_ne_of_rank {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (s : ℕ)
    (A : Matrix a b F) (h : s ≤ A.rank) : ∃ (r : Fin s → a) (c : Fin s → b), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, -, hc⟩ := exists_linearIndependent_cols_of_le_rank s A h
  set B : Matrix a (Fin s) F := A.submatrix id c
  have hB : B.rank = s := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have := finrank_span_eq_card hc
    rw [Fintype.card_fin] at this
    exact this
  have hBt : s ≤ B.transpose.rank := by rw [Matrix.rank_transpose, hB]
  obtain ⟨r, -, hr⟩ := exists_linearIndependent_cols_of_le_rank s B.transpose hBt
  refine ⟨r, c, ?_⟩
  have hu : IsUnit (A.submatrix r c) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    convert hr using 1
    funext k j
    rfl
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero

theorem rank_lt {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (s : ℕ)
    (A : Matrix a b F) (h : ∀ (r : Fin s → a) (c : Fin s → b), (A.submatrix r c).det = 0) : A.rank < s := by
  by_contra hc
  obtain ⟨r, c, hrc⟩ := det_ne_of_rank s A (not_lt.mp hc)
  exact hrc (h r c)

theorem ker_add {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b F) :
    A.rank + finrank F (LinearMap.ker A.mulVecLin) = Fintype.card b := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

theorem ker_ge {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (s : ℕ)
    (A : Matrix a b F) (h : ∀ (r : Fin s → a) (c : Fin s → b), (A.submatrix r c).det = 0) :
    Fintype.card b + 1 ≤ s + finrank F (LinearMap.ker A.mulVecLin) := by
  have h1 := rank_lt s A h
  have h2 := ker_add A
  omega

end VanishingMinorsRank
end SemistableCompatibility

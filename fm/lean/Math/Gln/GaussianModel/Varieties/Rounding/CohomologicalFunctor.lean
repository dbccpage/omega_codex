import Gln.GaussianModel.Varieties.Rounding.Ranks
import Gln.GaussianModel.Ramanujan.Stability.Triangle

noncomputable section
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Finset
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {C : Type*} [Category C] [Abelian C] [SemiLength C] {H : D ⥤ C} {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}

variable (H) in
def Exact : Prop := ∀ ⦃X Y Z : D⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, IsTri f g → rank (H.map f) + rank (H.map g) = len (H.obj Y)

namespace Exact
variable (h : Exact H)
include h

theorem le (t : IsExt X Y Z) : len (H.obj Y) ≤ len (H.obj X) + len (H.obj Z) := let ⟨_, _, t⟩ := t; h t ▸ add_le_add (rank_le_src _) (rank_le_tgt _)

theorem left (t : IsTri f g) : len (H.obj X) ≤ len (H.obj (Z⟦(-1 : ℤ)⟧)) + rank (H.map f) := let ⟨_, t⟩ := t.inv; h t ▸ add_le_add (rank_le_src _) le_rfl

theorem right (t : IsTri f g) : len (H.obj Z) ≤ rank (H.map g) + len (H.obj (X⟦(1 : ℤ)⟧)) := let ⟨_, t⟩ := t.rot; h t ▸ add_le_add le_rfl (rank_le_tgt _)

theorem gap_le (t : IsTri f g) : gap (H.map f) (H.map g) ≤ len (H.obj (Z⟦(-1 : ℤ)⟧)) + len (H.obj (X⟦(1 : ℤ)⟧)) := by
  unfold gap; linarith [h t, h.left t, h.right t]

omit h in
theorem ranks_eq {P C : Type*} [Category P] [Category C] [Abelian C] [Length C] {H : D ⥤ C} (h : Exact H) {X Y : P ⥤ D} (f : X ⟶ Y)
    (t : ∀ p, ∃ (Z : D) (g : _ ⟶ Z), IsTri (f.app p) g ∧ len (H.obj Z) = 0 ∧ len (H.obj (Z⟦(-1 : ℤ)⟧)) = 0) : ranks (X ⋙ H) = ranks (Y ⋙ H) := by
  have iso (p) : IsIso (H.map (f.app p)) := let ⟨_, g, t, _, _⟩ := t p
    (isIso_iff_rank _).2 ⟨by linarith [h.left t, rank_le_src (H.map (f.app p))], by linarith [h t, rank_le_tgt (H.map g), rank_nonneg (H.map g)]⟩
  exact ranks_congr (NatIso.ofComponents (fun p => asIso (H.map (f.app p))) fun _ => (Functor.whiskerRight f H).naturality _)

theorem tower [H.Additive] {K Z : ℕ → D} {i : ∀ p, Z p ⟶ K p} {q : ∀ p, K p ⟶ Z (p + 1)} (t : ∀ p, IsTri (i p) (q p)) {N : ℕ} (z : ∀ p, p = 0 ∨ N ≤ p → IsZero (Z p))
    {e : ℝ} (e0 : 0 ≤ e) (small : ∀ p (j : ℤ), j ≠ 0 → |j| ≤ N → len (H.obj ((K p)⟦j⟧)) ≤ e) :
    ∑ p ∈ range N, (len (H.obj (K p)) - 2 * rank (H.map (q p ≫ i (p + 1)))) ≤ N * (2 * N * e) := by
  have null (p) (l) (j : ℤ) := len_of_isZero (H.map_isZero ((shiftFunctor D j).map_isZero (z p l)))
  have add (X) (j k : ℤ) : len (H.obj (X⟦j⟧⟦k⟧)) = len (H.obj (X⟦j + k⟧)) := len_congr (H.mapIso (shiftAdd X j k).symm)
  have up (p : ℕ) (j : ℤ) (l : 0 < j ∧ j + p ≤ N) : len (H.obj ((Z p)⟦j⟧)) ≤ p * e := by
    induction p generalizing j with
    | zero => simp [null]
    | succ p ih => grw [h.le ((t p).isExt.shift j).rot, add, ih _ (by omega), small _ _ (by omega) (by grind)]; push_cast; linarith
  have down (n p : ℕ) (j : ℤ) (l : j < 0 ∧ n - j ≤ N ∧ N ≤ p + n) : len (H.obj ((Z p)⟦j⟧)) ≤ n * e := by
    induction n generalizing p j with
    | zero => simp [null p (.inr l.2.2)]
    | succ n ih => grw [h.le ((t p).isExt.shift j).inv, add, ih _ _ (by omega), small _ _ (by omega) (by grind)]; push_cast; linarith
  have ends (p) (l : p = 0 ∨ N ≤ p) : rank (H.map (i p)) = 0 := by simp [(z p l).eq_of_src (i p) 0]
  refine (sum_le_sum (g := fun p => 2 * N * e + (rank (H.map (i p)) - rank (H.map (i (p + 1))))) fun p m => ?_).trans ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 m)
    push_cast; rw [H.map_comp]
    linarith [h (t p), h.right (t p), h.left (t (p + 1)), rank_sylvester (H.map (q p)) (H.map (i (p + 1))), up p 1 (by omega), down n (p + 1 + 1) (-1) (by omega),
      mul_nonneg p.cast_nonneg e0, mul_nonneg n.cast_nonneg e0]
  · rw [sum_add_distrib, sum_range_sub' fun p => rank (H.map (i p))]; simp [ends]

end Exact
end GaussianVarieties.Round

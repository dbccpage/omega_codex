import Gln.GaussianModel.Foundations.Cube.Volumes.LatticeSquare
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Defs

noncomputable section
namespace Maass.HardSubspace₂.Volume
open Filter Matrix MeasureTheory Set Equiv GaussianFoundations GaussianFoundations.Cost GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
variable {A ι X : Type} [Ring A] [Fintype ι] [DecidableEq ι] [DecidableEq X] {O O' : Subring (Entry A ι)} {r : MatFun (Entry A ι)}

variable (A) in
def perm (g : Perm (X × ι)) (a : ℝ) : Matrix X X (Entry A ι) :=
  .of fun x y => term (.of fun i j => if (x, i) = g (y, j) then 1 else 0) 1 a

omit [Fintype ι] in
theorem perm_int (g : Perm (X × ι)) (x y) : (.of fun i j => if (x, i) = g (y, j) then 1 else 0 : Matrix ι ι A) =
    (Matrix.of fun i j => if (x, i) = g (y, j) then 1 else 0).map Int.cast := by ext; simp

theorem perm_one (a : ℝ) : perm A (1 : Perm (X × ι)) a = Matrix.diagonal fun _ => shift _ _ a := Matrix.ext fun x y => by
  by_cases h : x = y
  · simp [perm, h]; rfl
  · simp [perm, h, term]; rfl

theorem shift_perm (g : Perm (X × ι)) (a b : ℝ) (x y) : shift _ _ a * perm A g b x y = perm A g (a + b) x y := by simp [perm]

variable [Fintype X]

@[simp] theorem perm_mul (g h : Perm (X × ι)) (a b : ℝ) : perm A g a * perm A h b = perm A (g * h) (a + b) := Matrix.ext fun x z => by
  simp only [perm, Matrix.mul_apply, of_apply, term_mul, mul_one]
  refine (map_sum (MonoidAlgebra.singleAddHom _) _ _).symm.trans (congrArg (term · 1 (a + b)) ?_)
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, of_apply, ← Fintype.sum_prod_type']
  simp; rfl

variable (r) in
def gap (g : Perm (X × ι)) (a : ℝ) : ℝ := r (fromCols (1 : Matrix X X _) (perm A g a)) / Fintype.card X - 1

variable (r) in
def len (g : Perm (X × ι)) : ℝ := √(∫ a in Ioi 0, (gap r g a + gap r g⁻¹ a) / 2)

variable (O O' r) in
structure Rank : Prop extends IsRank O O' r where
  int (g : Matrix ι ι ℤ) {a : ℝ} : 0 ≤ a → term (g.map Int.cast) 1 a ∈ O

namespace Rank
variable (h : Rank O O' r) (g k : Perm (X × ι)) {a b : ℝ}
include h

omit [Fintype X] in
theorem perm_mem (ha : 0 ≤ a) (x y) : perm A g a x y ∈ O := by rw [perm, of_apply, perm_int]; exact h.int _ ha

theorem rank_one : r (1 : Matrix X X (Entry A ι)) = Fintype.card X := by simpa using h.diagonal fun _ : X => 0

theorem antitone_gap : Antitone (gap r g) := fun a b l => by
  unfold gap; gcongr ?_ / _ - _
  exact h.le_of_cols <| Sum.forall.2 ⟨fun x => ⟨.inl x, 1, one_mem _, by simp⟩,
    fun x => ⟨.inr x, _, h.orders.shift (sub_nonneg.2 l), by simp [perm, shift]⟩⟩

variable [Nonempty X]

theorem gap_nonneg (a) : 0 ≤ gap r g a := by
  rw [gap, sub_nonneg, one_le_div (by positivity), ← h.rank_one]
  exact h.le id .inl fun _ _ => rfl

theorem gap_eq_zero {g : Perm (X × ι)} (m : ∀ x y, perm A g a x y ∈ O') : gap r g a = 0 := by
  refine le_antisymm ?_ (h.gap_nonneg ..)
  rw [gap, sub_nonpos, div_le_one (by positivity), ← h.rank_one]
  simpa using h.right (1 : Matrix X X _) (fromCols (1 : Matrix X X _) (perm A g a)) (by simp [m])

theorem gap_one (ha : 0 ≤ a) : gap r (1 : Perm (X × ι)) a = 0 :=
  h.gap_eq_zero fun x y => by simp [perm_one, diagonal_apply, ite_mem, h.orders.shift ha]

theorem pair (a b) : r (fromCols (perm A k b) (perm A g a)) / Fintype.card X = Real.exp (-b) * (gap r (k⁻¹ * g) (a - b) + 1) := by
  rw [gap, sub_add_cancel, ← mul_div_assoc, ← h.smul, show shift (Matrix ι ι A) Empty b • fromCols (1 : Matrix X X _) (perm A (k⁻¹ * g) (a - b)) =
    fromCols (perm A (1 : Perm (X × ι)) b) (perm A (k⁻¹ * g) a) from Matrix.ext (by simp [shift_perm, perm_one, Matrix.one_apply, diagonal_apply])]
  congr 1; apply le_antisymm
  · exact le_trans (by simp [mul_fromCols]) (h.left (perm A k 0) _ (h.perm_mem _ le_rfl))
  · exact le_trans (by simp [mul_fromCols]) (h.left (perm A k⁻¹ 0) _ (h.perm_mem _ le_rfl))

theorem le_gap (ha : 0 ≤ a) : Real.exp (-a) * (gap r g 0 + 1) ≤ gap r g a + 1 := by
  refine le_of_eq_of_le (by simp) ((h.pair g 1 a a).ge.trans ?_)
  rw [gap, sub_add_cancel]; gcongr ?_ / _
  exact h.le_of_cols <| Sum.forall.2 ⟨fun x => ⟨.inl x, _, h.orders.shift ha, by simp [perm_one, Matrix.one_apply, diagonal_apply]⟩,
    fun x => ⟨.inr x, 1, one_mem _, by simp⟩⟩

variable (X) in
theorem exists_lattices : ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (L : Perm (X × ι) → ℝ → α),
    ∀ g k a b, 0 ≤ a → 0 ≤ b → rk (L g a ⊔ L k b) = Real.exp (-b) * (gap r (k⁻¹ * g) (a - b) + 1) := by
  let Λ : Subring (Matrix X X (Entry A ι)) := O.matrix
  let f {α β : Type} (m : Matrix α β Λ) : Matrix (α × X) (β × X) (Entry A ι) := .of fun p q => (m p.1 q.1).1 p.2 q.2
  have mul {α β γ : Type} [Fintype β] (m : Matrix α β Λ) (n : Matrix β γ Λ) : f (m * n) = f m * f n :=
    Matrix.ext (by simp [f, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply])
  have blocks {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] (a : Matrix α β Λ) x (b : Matrix α' β' Λ) :
      r (f (fromBlocks a x 0 b)) = r (fromBlocks (f a) (f x) 0 (f b)) := h.eq (.sumProdDistrib ..) (.sumProdDistrib ..) (by simp [f])
  let x (g : Perm (X × ι)) (a : ℝ) : Λ := ⟨perm A g |a|, h.perm_mem g (abs_nonneg a)⟩
  obtain ⟨α, _, _, _, φ, H⟩ := Space.exists_rankLattice (O'.matrix.comap Λ.subtype) (fun _ _ _ _ m => r (f m) / Fintype.card X)
    (fun a m => by rw [mul]; gcongr ?_ / _; exact h.left _ _ fun i j => (a i.1 j.1).2 _ _)
    (fun m a ha => by rw [mul]; gcongr ?_ / _; exact h.right _ _ fun i j => ha i.1 j.1 _ _)
    (fun a x b => by grw [blocks, ← h.tri, add_div])
    (fun a b => by rw [blocks, ← add_div, ← h.add]; rfl) (x · 0)
  refine ⟨α, _, _, ‹_›, fun g a => φ (x g a), fun g k a b ha hb => ?_⟩
  have ok (g a) : ∃ j, ∃ c ∈ O'.matrix.comap Λ.subtype, x g a = x j 0 * c :=
    ⟨g, x 1 a, fun _ _ => by simp [x, perm_one, diagonal_apply, ite_mem, h.orders.shift], Subtype.ext (by simp [x])⟩
  refine Eq.trans (by simp) ((H Bool (fun t => if t then x g a else x k b) (Bool.forall_bool.2 ⟨ok .., ok ..⟩)).trans ?_)
  rw [← h.pair]; congr 1
  exact h.eq (.punitProd _) (.boolProdEquivSum _) (by simp [f, x, abs_of_nonneg, ha, hb])

variable (X) in
theorem exists_flags : ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (y : Perm (X × ι) → GaussianFoundations.Flag α),
    ∀ g k, (y g).d2 (y k) = 2 * len r (g⁻¹ * k) := by
  obtain ⟨α, _, _, _, L, H⟩ := h.exists_lattices X
  have rank (g a) (ha : 0 ≤ a) : rk (L g a) = Real.exp (-a) := by simpa [h.gap_one] using H g g a a ha ha
  have ex (g k a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : exc (L g a) (L k b) = Real.exp (-b) * gap r (k⁻¹ * g) (a - b) := by
    rw [exc, H _ _ _ _ ha hb, rank _ _ hb]; ring
  choose y hy using fun g => exists_flag (X := L g) (fun a ha b hb l => excess_eq_zero₂.1 <| by
    rw [ex _ _ _ _ (le_of_lt hb) (le_of_lt ha)]; simp [h.gap_one, l]) (rank g)
  have one (g k) {a : ℝ} (ha : 0 < a) : ∫ p, max (p.1 - p.2 - a) 0 ∂(y g).joint (y k) = gap r (k⁻¹ * g) a := by
    rw [← (Flag.integrates_excess_shift ..).eq, ← one_mul (gap ..), ← integral_exp_neg_Ioi_zero, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · simp [hy, ht, add_pos ht ha, ex _ _ _ _ (add_pos ht ha).le ht.le]
    · simp [hy, ht, exc]
  refine ⟨α, _, _, ‹_›, y, fun g k => ?_⟩
  rw [mul_comm (2 : ℝ), ← div_eq_iff two_ne_zero, ← Real.sqrt_sq (div_nonneg ((y g).d2_nonneg (y k)) two_pos.le), len,
    div_pow, Flag.d2_sq_eq_integral, (Flag.integral_sq_eq (by fun_prop) (Flag.memLp_sub ..)).2,
    setIntegral_congr_fun (g := fun a => gap r (g⁻¹ * k) a + gap r (g⁻¹ * k)⁻¹ a) measurableSet_Ioi, integral_div]
  · congr 1; ring
  intro a ha
  have := one k g ha
  rw [Flag.integral_swap] at this
  simp only [neg_sub, this, one g k ha]; simp [add_comm]

theorem len_mul : len r (g * k) ≤ len r g + len r k := by
  obtain ⟨α, _, _, _, y, d⟩ := h.exists_flags X
  have := Flag.d2_triangle (y 1) (y g) (y (g * k))
  simp [d] at this; linarith

theorem len_sq {g k : Perm (X × ι)} (c : Commute g k) (i : g⁻¹ = g) : len r (g * k) ^ 2 ≤ len r g ^ 2 + len r k ^ 2 := by
  obtain ⟨α, _, _, _, y, d⟩ := h.exists_flags X
  have := Flag.quadrilateral (y 1) (y g) (y (g * k)) (y k)
  have e : (g * k)⁻¹ * k = g := by rw [c.eq]; simp [i]
  have : len r k⁻¹ = len r k := by simp [len, add_comm]
  simp only [d, e, inv_mul_cancel_left, inv_one, one_mul, mul_one] at *
  grind

end Rank
end Maass.HardSubspace₂.Volume

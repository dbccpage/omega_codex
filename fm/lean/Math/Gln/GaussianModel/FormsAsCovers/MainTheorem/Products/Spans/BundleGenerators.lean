import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace FormsAsCovers.Summit.Products.Spans
open MvPolynomial Matrix Fintype

abbrev Pol (r : ℕ) := MvPolynomial (Fin (r + 1)) ℤ

variable {r t D E m n : ℕ} {α β μ α' β' : Type}

def Forms (n : ℕ) (x : Matrix β α (Pol r)) : Prop := ∀ b a, (x b a).IsHomogeneous n

namespace Forms
variable {x y : Matrix β α (Pol r)}
theorem zero : Forms n (0 : Matrix β α (Pol r)) := fun _ _ => isHomogeneous_zero ..
theorem sub (h : Forms n x) (k : Forms n y) : Forms n (x - y) := fun _ _ => (h _ _).sub (k _ _)
theorem transpose (h : Forms n x) : Forms n xᵀ := fun _ _ => h _ _
theorem cast (h : Forms m x) (e : m = n := by omega) : Forms n x := e ▸ h
theorem mul [Fintype α] {y : Matrix α μ (Pol r)} (h : Forms m x) (k : Forms n y) : Forms (m + n) (x * y) :=
  fun _ _ => .sum _ _ _ fun _ _ => (h _ _).mul (k _ _)
theorem smul (h : Forms n x) (i m) : Forms (m + n) ((X i ^ m : Pol r) • x) := fun _ _ => (isHomogeneous_X_pow ..).mul (h _ _)
theorem one [DecidableEq α] : Forms 0 (1 : Matrix α α (Pol r)) := fun _ _ => by rw [one_apply]; split; exacts [isHomogeneous_one .., isHomogeneous_zero ..]
theorem scalar [DecidableEq α] (i m) : Forms m ((X i ^ m : Pol r) • (1 : Matrix α α (Pol r))) := one.smul i m
theorem rows {y : Matrix β' α (Pol r)} (h : Forms n x) (k : Forms n y) : Forms n (fromRows x y) := Sum.rec h k
theorem cols {y : Matrix β α' (Pol r)} (h : Forms n x) (k : Forms n y) : Forms n (fromCols x y) := fun b => Sum.rec (h b) (k b)
theorem split {v : Matrix (β ⊕ β') α (Pol r)} (h : Forms n v) : ∃ a b, Forms n a ∧ Forms n b ∧ v = fromRows a b :=
  ⟨v.toRows₁, v.toRows₂, fun _ => h _, fun _ => h _, by simp⟩
end Forms

variable [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

structure IsBundle (t D E : ℕ) (x : Matrix β α (Pol r)) : Prop where
  forms : Forms t x
  onto {κ : Type} {u : Matrix β κ (Pol r)} : Forms (t + D) u → ∃ v : Matrix α κ (Pol r), Forms D v ∧ x * v = u
  gen : ∃ (μ : Type) (_ : Fintype μ) (s : Matrix α μ (Pol r)), card μ + (r + 1) * card β = (r + 1) * card α ∧ Forms D s ∧ x * s = 0 ∧
    ∀ {κ : Type} {v : Matrix α κ (Pol r)}, Forms (D + E) v → x * v = 0 → ∃ g : Matrix μ κ (Pol r), Forms E g ∧ s * g = v

namespace IsBundle
variable {x : Matrix β α (Pol r)} {x' : Matrix β' α' (Pol r)}

theorem empty [IsEmpty α] [IsEmpty β] : IsBundle t D E x :=
  ⟨isEmptyElim, fun _ => ⟨0, .zero, Subsingleton.elim ..⟩, Empty, inferInstance, 0, by simp, .zero, Subsingleton.elim .., fun _ _ => ⟨0, .zero, Subsingleton.elim ..⟩⟩

theorem reindex (h : IsBundle t D E x) (e : β' ≃ β) (f : α' ≃ α) : IsBundle t D E (x.submatrix e f) := by
  obtain ⟨μ, _, s, l, hs, z, gen⟩ := h.gen
  refine ⟨fun _ _ => h.forms _ _, fun {_ u} k => ?_, μ, inferInstance, s.submatrix f id, by rwa [card_congr e, card_congr f], fun _ => hs _, by simp [z], fun {_ v} k z => ?_⟩
  · obtain ⟨v, a, b⟩ := h.onto (u := u.submatrix e.symm id) fun _ => k _
    exact ⟨v.submatrix f id, fun _ => a _, by simp [b]⟩
  · obtain ⟨v, rfl⟩ : ∃ w : Matrix α _ _, w.submatrix f id = v := ⟨v.submatrix f.symm id, by simp⟩
    obtain ⟨g, a, rfl⟩ := gen (v := v) (f.surjective.forall.2 k) (by simpa using congrArg (submatrix · e.symm id) z)
    exact ⟨g, a, rfl⟩

theorem lower (h : IsBundle t D E x) (h' : IsBundle t D E x') {y} (hy : Forms t y) : IsBundle t D E (fromBlocks x 0 y x') := by
  obtain ⟨μ, _, s, l, hs, z, gen⟩ := h.gen
  obtain ⟨μ', _, s', l', hs', z', gen'⟩ := h'.gen
  obtain ⟨w, hw, e⟩ := h'.onto (Forms.zero.sub (hy.mul hs))
  refine ⟨fromRows_fromCols_eq_fromBlocks x 0 y x' ▸ (h.forms.cols .zero).rows (hy.cols h'.forms), fun k => ?_, μ ⊕ μ', inferInstance, fromBlocks s 0 w s',
    by simp only [card_sum]; linarith, fromRows_fromCols_eq_fromBlocks s 0 w s' ▸ (hs.cols .zero).rows (hw.cols hs'), by simp [fromBlocks_multiply, z, z', e], fun k o => ?_⟩
  · obtain ⟨_, b, ha, hb, rfl⟩ := k.split
    obtain ⟨v, hv, rfl⟩ := h.onto ha
    obtain ⟨v', hv', e⟩ := h'.onto (hb.sub (hy.mul hv))
    exact ⟨_, hv.rows hv', by simp [fromBlocks_mul_fromRows, e]⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := k.split
    rw [fromBlocks_mul_fromRows, ← fromRows_zero, fromRows_ext_iff] at o
    obtain ⟨g, hg, rfl⟩ := gen ha (by simpa using o.1)
    obtain ⟨g', hg', e'⟩ := gen' (hb.sub (hw.mul hg)) (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, e, ← o.2]; simp [Matrix.mul_assoc, add_comm])
    exact ⟨_, hg.rows hg', by simp [fromBlocks_mul_fromRows, e']⟩

theorem upper (h : IsBundle t D E x) (h' : IsBundle t D E x') {y} (hy : Forms t y) : IsBundle t D E (fromBlocks x y 0 x') := by
  simpa using (h'.lower h hy).reindex (.sumComm ..) (.sumComm ..)

theorem splits [DecidableEq α] [DecidableEq β] (h : IsBundle t D E x) (le : t ≤ E) :
    ∃ (μ : Type) (_ : Fintype μ) (s : Matrix α μ (Pol r)), card μ + (r + 1) * card β = (r + 1) * card α ∧ Forms D s ∧ x * s = 0 ∧ ∀ i,
      ∃ (γ : Matrix α β (Pol r)) (b : Matrix μ α (Pol r)), Forms (D + E - t) γ ∧ Forms E b ∧ x * γ = (X i ^ (D + E) : Pol r) • 1 ∧ γ * x + s * b = (X i ^ (D + E) : Pol r) • 1 := by
  obtain ⟨μ, _, s, l, hs, z, gen⟩ := h.gen
  refine ⟨μ, _, s, l, hs, z, fun i => ?_⟩
  obtain ⟨γ, hγ, e⟩ : ∃ γ : Matrix α β (Pol r), Forms (D + E - t) γ ∧ x * γ = (X i ^ (D + E) : Pol r) • 1 := by
    obtain ⟨v, hv, e⟩ := h.onto (.scalar i _)
    exact ⟨_, (hv.smul i (E - t)).cast, by rw [Matrix.mul_smul, e, smul_smul, ← pow_add]; congr 2; omega⟩
  obtain ⟨b, hb, e'⟩ := gen ((Forms.scalar i _).sub (hγ.mul h.forms).cast) (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e])
  exact ⟨γ, b, hγ, hb, e, by simp [e']⟩

end IsBundle
end FormsAsCovers.Summit.Products.Spans

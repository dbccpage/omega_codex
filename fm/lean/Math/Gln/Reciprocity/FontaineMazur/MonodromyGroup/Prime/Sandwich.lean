import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Basic

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S T T' N : ℝ → G.Sub} {d : ℝ}

variable (P) in
def Sandwich (S T : ℝ → G.Sub) : Prop :=
  ∀ ε > (0 : ℝ), ∃ B : ℝ → G.Sub, Rational P atTop B ∧ ∀ᶠ u in atTop, relVal (S u) (B u) ≤ ε ∧ relVal (B u) (T u) ≤ ε

namespace Sandwich

theorem map (h : Sandwich P S T) (e : Embedding G.toBundle G.toBundle) :
    Sandwich P (fun u => e.sub (S u)) fun u => e.sub (T u) := fun ε hε =>
  have ⟨_, hB, h⟩ := h ε hε
  ⟨_, hB.map e, by simpa only [e.relVal_sub] using h⟩

theorem inf (h : Sandwich P S T) (h' : Sandwich P S T') : Sandwich P S fun u => T u ⊓ T' u := fun ε hε => by
  obtain ⟨B, hB, h⟩ := h _ (half_pos hε)
  obtain ⟨B', hB', h'⟩ := h' _ (half_pos hε)
  refine ⟨_, hB.inf hB', ?_⟩
  filter_upwards [h, h'] with u h h'
  exact ⟨by linarith [relVal_inf_le (S u) (B u) (B' u)],
    by linarith [relVal_inf_add_relVal_sup_le (B u) (T u) (B' u) (T' u), relVal_nonneg (B u ⊔ B' u) (T u ⊔ T' u)]⟩

theorem cancel (h : Sandwich P (fun u => G.tensor.left (S u)) fun u => G.tensor.left (T u) ⊔ G.tensor.right (N u))
    (dim : ∀ u, val (N u) = d) (lt : d < 1) : Sandwich P (fun u => G.tensor.left (S u)) fun u => G.tensor.left (T u) := by
  have power (k : ℕ) : ∃ M : ℝ → G.Sub, (∀ u, val (M u) ≤ d ^ k) ∧
      Sandwich P (fun u => G.tensor.left (S u)) fun u => G.tensor.left (T u) ⊔ G.tensor.right (M u) := by
    induction k with
    | zero => exact ⟨N, fun u => by simpa using Sample.val_le_one (N u), h⟩
    | succ k ih =>
      obtain ⟨M, le, h'⟩ := ih
      refine ⟨fun u => G.tensor.left (M u) ⊓ G.tensor.right (N u), fun u => ?_, ?_⟩
      · rw [Tensor.val_inf, pow_succ, dim]
        exact mul_le_mul_of_nonneg_right (le u) (dim u ▸ CompleteMetricLattice.val_nonneg _)
      have h₁ := h'.map (G.rename (Move.both (.refl ℕ) IndexRelabelling.even))
      have h₂ := h.map (G.rename (Move.both (.refl ℕ) IndexRelabelling.odd))
      simp only [SupHomClass.map_sup, Sample.both_left, Sample.both_right, G.rename_refl, Embedding.refl_sub,
        ← G.left_eq, ← G.right_eq] at h₁ h₂
      simpa only [Tensor.left_sup_right_inf] using h₁.inf h₂
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) lt
  obtain ⟨M, le, h⟩ := power k
  obtain ⟨B, hB, h⟩ := h _ (half_pos hε)
  refine ⟨B, hB, h.mono fun u h => ⟨by linarith, ?_⟩⟩
  have small := CompleteMetricLattice.val_sup_le (G.tensor.left (T u)) (G.tensor.right (M u))
  have tri := relVal_triangle (B u) (G.tensor.left (T u) ⊔ G.tensor.right (M u)) (G.tensor.left (T u))
  rw [relVal_of_ge le_sup_left] at tri
  rw [Tensor.val_right, G.dim_eq] at small
  linarith [le u]

theorem cancel_inside (h : Sandwich P (fun u => G.tensor.left (G.tensor.left (S u)))
      fun u => G.tensor.left (G.tensor.left (T u) ⊔ G.tensor.right (N u)))
    (dim : ∀ u, val (N u) = d) (lt : d < 1) : Sandwich P (fun u => G.tensor.left (S u)) fun u => G.tensor.left (T u) := by
  have ne : ∀ m n, IndexRelabelling.even m ≠ IndexRelabelling.even.trans IndexRelabelling.odd n := fun m n => by simp; omega
  have ne' : ∀ m n, IndexRelabelling.join _ _ ne m ≠ IndexRelabelling.odd.trans IndexRelabelling.odd n := fun m n => by
    rw [IndexRelabelling.join_apply]; split_ifs <;> simp <;> omega
  have outer (X) : (G.rename (IndexRelabelling.join _ _ ne')).sub (G.tensor.left X) = _ := G.tensorOn_left _ _ ne' X
  have left (X) : (G.rename (IndexRelabelling.join _ _ ne)).sub (G.tensor.left X) = _ := G.tensorOn_left _ _ ne X
  have right (X) : (G.rename (IndexRelabelling.join _ _ ne)).sub (G.tensor.right X) = _ := G.tensorOn_right _ _ ne X
  refine cancel (N := fun u => G.tensor.left (N u)) ?_ (by simpa using dim) lt
  simpa only [outer, SupHomClass.map_sup, left, right, ← G.rename_rename_sub, ← G.left_eq, ← G.right_eq] using
    h.map (G.rename (IndexRelabelling.join _ _ ne'))

end Sandwich

end FontaineMazurTheory.Monodromy

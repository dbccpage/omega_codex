import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.IntermediateLattices
import Gln.GaussianModel.Ramanujan.Primitive.GaussianBinomial

namespace RamanujanBound.Lat

open Finset

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {n : ℕ} {A B C : Lat O K n} {d j : ℕ} {l : ℤ}

theorem scale_one_le_self (A : Lat O K n) : A.scale 1 ≤ A := by simpa using scale_anti (A := A) zero_le_one

theorem le_scale_neg_one (A : Lat O K n) : A ≤ A.scale (-1) := scale_le_iff.1 A.scale_one_le_self

theorem scale_le_of_level (h : B ≤ A) (e : A.level ≤ B.level + l) : A.scale l ≤ B := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted A B
  rw [level_smul g (diag O K μ), level_diag] at e
  rw [smul_le_smul, ← diag_zero, diag_le_diag] at h
  rw [← smul_scale, smul_le_smul, ← diag_zero, scale_diag, diag_le_diag]
  intro i
  have := single_le_sum (f := μ) (fun i _ => h i) (mem_univ i)
  simp only [Pi.zero_apply]; omega

theorem le_of_le_sup_scale_one (h : A ≤ B ⊔ A.scale 1) : A ≤ B := by
  have (a : ℕ) : A ≤ B ⊔ A.scale a := by
    induction a with
    | zero => simp
    | succ a ih =>
      have := (scale_le_scale (a := 1)).2 ih
      rw [scale_sup, scale_scale] at this
      exact h.trans (sup_le le_sup_left (this.trans (sup_le_sup_right B.scale_one_le_self _)))
  obtain ⟨a, l⟩ := exists_scale_le A B
  simpa [l] using this a

variable [Finite (IsLocalRing.ResidueField O)]

theorem between_eq_empty (h : l < A.level ∨ B.level < l) : between A B l = ∅ := eq_empty_of_forall_notMem fun C m => by
  obtain ⟨a, b, e⟩ := mem_between.1 m
  have := level_mono a
  have := level_mono b
  omega

theorem card_between_eq_qBinom (h : A ≤ B) (s : B.scale 1 ≤ A) (e : B.level = A.level + d) (e' : l = A.level + j) :
    #(between A B l) = qBinom (residues O) d j := by
  classical
  induction j generalizing A d with
  | zero =>
    rw [qBinom_zero, card_eq_one]
    refine ⟨A, eq_singleton_iff_unique_mem.2 ⟨by simp [mem_between, *], fun C m => ?_⟩⟩
    obtain ⟨a, -, b⟩ := mem_between.1 m
    exact (eq_of_level_le a (by omega)).symm
  | succ j ih =>
    cases d with
    | zero => rw [between_eq_empty (by omega)]; rfl
    | succ d =>
      refine Nat.eq_of_mul_eq_mul_left (qBinom_pos (residues O) (Nat.le_add_left 1 j)) ?_
      rw [qBinom_absorb, qBinom_one, qBinom_one, ← card_lines h s e rfl, mul_comm]
      refine card_mul_eq_card_mul (· ≥ ·) (fun C m => ?_) fun C m => ?_ <;> obtain ⟨a, b, c⟩ := mem_between.1 m
      · rw [← card_lines a ((scale_le_scale.2 b).trans s) (c.trans e') rfl]
        congr 1; ext; simp only [mem_bipartiteAbove, mem_between]; grind
      · rw [← ih b (s.trans a) (d := d) (by omega) (by omega)]
        congr 1; ext; simp only [mem_bipartiteBelow, mem_between]; grind

theorem card_up_eq_qBinom : #(up j A) = qBinom (residues O) n j := card_between_eq_qBinom A.le_scale_neg_one (by simp) (by simp) rfl

theorem card_down_eq_qBinom : #(down j A) = qBinom (residues O) n j := by
  rcases lt_or_ge n j with h | h
  · simp [down_of_lt h, qBinom_of_lt _ h]
  · obtain ⟨k, e⟩ := Nat.le.dest h
    rw [down_eq_up e, card_up_eq_qBinom, qBinom_symm _ e]

end RamanujanBound.Lat

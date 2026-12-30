import Mathlib

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem.CoreAux
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def toRat : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix

theorem cast_injective : Function.Injective (toRat : Matrix ι ι ℤ → _) := Matrix.map_injective Int.cast_injective

theorem cast_single (i j : ι) : toRat (single i j 1) = single i j 1 := by
  ext a b
  simp [toRat, single_apply]

theorem eq_sum (x : Matrix ι ι ℚ) : x = ∑ p : ι × ι, x p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
  rw [Fintype.sum_prod_type]
  simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single x

theorem exists_trace (l : Matrix ι ι ℚ →ₗ[ℚ] ℚ) : ∃ B : Matrix ι ι ℚ, ∀ y, l y = (B * y).trace := by
  refine ⟨of fun i j => l (single j i 1), fun y => ?_⟩
  conv_lhs => rw [eq_sum y]
  simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type, trace, diag, mul_apply, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem bidual (L : AddSubgroup (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (hL : ∀ z, N • z ∈ L) (x : Matrix ι ι ℚ)
    (h : ∀ B : Matrix ι ι ℚ, (∀ a ∈ L, ∃ z : ℤ, (B * toRat a).trace = z) → ∃ z : ℤ, (B * x).trace = z) : ∃ a ∈ L, toRat a = x := by
  let M : Submodule ℤ (Matrix ι ι ℚ) := L.toIntSubmodule.map (toRat (ι := ι)).toAddMonoidHom.toIntLinearMap
  have : M.IsLattice ℚ := by
    refine ⟨(IsNoetherian.noetherian _).map _, eq_top_iff.2 fun y _ => ?_⟩
    rw [eq_sum y]
    refine sum_mem fun p _ => Submodule.smul_mem _ _ ?_
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hN.ne' : (N : ℚ) ≠ 0)).1 (Submodule.subset_span ⟨_, hL (single p.1 p.2 1), ?_⟩)
    change toRat _ = _
    rw [map_nsmul, cast_single, Nat.cast_smul_eq_nsmul]
  let b₀ := Module.Free.chooseBasis ℤ M
  let b := b₀.extendOfIsLattice ℚ
  have e : Submodule.span ℤ (Set.range b) = M := by
    have : Set.range b = M.subtype '' Set.range b₀ := by
      rw [← Set.range_comp]
      exact congrArg _ (funext fun i => b₀.extendOfIsLattice_apply ℚ i)
    rw [this, ← Submodule.map_span, b₀.span_eq, Submodule.map_subtype_top]
  change x ∈ M
  rw [← e, b.mem_span_iff_repr_mem ℤ]
  intro i
  obtain ⟨B, hB⟩ := exists_trace (b.coord i)
  obtain ⟨z, hz⟩ := h B fun a ha => by
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ (toRat a)).1 (e.ge ⟨a, ha, rfl⟩) i
    exact ⟨z, (hB _).symm.trans hz.symm⟩
  exact ⟨z, ((hB x).trans hz).symm⟩

theorem exists_forall {Q : ℕ → ℕ → Prop} {Y : ℝ} (h : ∀ N, 0 < N → ∃ δ : ℕ, (δ : ℝ) ≤ Y ∧ Q δ N)
    (d : ∀ δ N N', 0 < N' → N ∣ N' → Q δ N' → Q δ N) : ∃ δ : ℕ, (δ : ℝ) ≤ Y ∧ ∀ N, 0 < N → Q δ N := by
  by_contra! c
  choose! n pos hn using c
  have le {δ} (m : δ ∈ (Finset.range (⌈Y⌉₊ + 1)).filter fun δ : ℕ => (δ : ℝ) ≤ Y) : (δ : ℝ) ≤ Y := (Finset.mem_filter.1 m).2
  have p := Finset.prod_pos fun δ m => pos δ (le m)
  obtain ⟨δ, b, q⟩ := h _ p
  refine hn δ b (d _ _ _ p (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), b⟩)) q)
  exact_mod_cast b.trans (Nat.le_ceil Y)

end AbelianMotives.ClassicalResults₂.PeriodTheorem.CoreAux

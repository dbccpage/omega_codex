import Gln.GaussianModel.Ramanujan.Primitive.TamagawaSeries
import Gln.GaussianModel.Ramanujan.Primitive.Radon
import Gln.GaussianModel.Ramanujan.Primitive.OrbitSums

noncomputable section

namespace RamanujanBound.Primitive

open Finset RamanujanBound.Lat
open scoped Classical MatrixGroups

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {n : ℕ} {M V T : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]

structure Sections (D : Lat O K n → Lat O K n → M) (y : Lat O K n → M) : Prop where
  first (A : Lat O K n) : A.level = 1 → ∀ B ∈ down 1 A, D B A = 0
  last (A : Lat O K n) : A.level = n → ∀ A' ∈ up 1 A, D A A' = 0
  equivalent (i : ℕ) : i < n → ∃ j a b, j + 1 < n ∧ a ≠ 0 ∧ b ≠ 0 ∧
    ∀ A : Lat O K n, A.level = i + 1 → ∃ z, ∀ W ∈ down (j + 1) A, boundary D a b W A = z
  combination (i : ℕ) : i < n → ∃ a b : ℂ,
    ∀ A : Lat O K n, A.level = i + 1 → y A = a • ∑ B ∈ down 1 A, D B A + b • ∑ A' ∈ up 1 A, D A A'

variable {Γ : Subgroup SL(n, K)} {R : ℤ → Finset (Lat O K n)} (hR : ∀ i, IsReps Γ (fun A : Lat O K n => A.level = i) (R i))
  {α : Fin n → ℂ} {f : Lat O K n → V} (hf : IsEigen α f) {D : Lat O K n → Lat O K n → V →ₗ[ℂ] T} {s y : Lat O K n → V →ₗ[ℂ] T}

include hR hf

theorem sum_cyclic (inv : ∀ (γ : Γ) A C, s (γ • A) (f (γ • C)) = s A (f C)) {a : ℕ} (ne : a ≠ 0) {l i : ℤ} (e : l + a = i) :
    ∑ B ∈ R l, ∑ A ∈ cyclicAbove a B, s A (f B) = cyclicValue (residues O) α⁻¹ a • ∑ A ∈ R i, s A (f A) := by
  rw [(hR l).transport (hR i) (s := cyclicAbove a) (t := cyclicBelow a) ?_ (fun γ B A _ => (smul_mem_cyclicAbove (g := γ.1.toGL)).2)
    (fun B A => s A (f B)) fun γ B A _ _ => inv γ A B]
  · simp only [← map_sum, hf.cyclicBelow ne, map_smul, smul_sum]
  · intro B A; simp only [mem_cyclicAbove, mem_cyclicBelow]; grind

theorem recurrence (gen : IsGeneric (residues O) α) (inv : ∀ (γ : Γ) A C, s (γ • A) (f (γ • C)) = s A (f C)) (h : Sections D y)
    {c : ℕ → ℂ} (ne : ∀ i < n, c i ≠ 0)
    (rel : ∀ i < n, ∀ A : Lat O K n, A.level = i + 1 → ∀ B ∈ down 1 A, D B A = s A + c i • outside (D A) B A) {i : ℕ} (hi : i < n) :
    ∑ A ∈ R (i + 1), s A (f A) = 0 ∧ ∑ A ∈ R (i + 1), ∑ A' ∈ up 1 A, D A A' (f A) = 0 := by
  let E (l : ℤ) (a : ℕ) := ∑ B ∈ R l, ∑ A ∈ cyclicAbove (a + 1) B, D (B ⊔ A.scale 1) A (f B)
  have lev {l a B A} (b : B ∈ R l) (m : A ∈ cyclicAbove a B) : A.level = l + a := (hR l).mem b ▸ (mem_cyclicAbove.1 m).2.1
  have step {l : ℤ} {a i : ℕ} (hi : i < n) (e : l + a = i) :
      E l a = cyclicValue (residues O) α⁻¹ (a + 1) • ∑ A ∈ R (i + 1), s A (f A) + c i • E l (a + 1) := by
    rw [← sum_cyclic hR hf inv a.succ_ne_zero (l := l) (by omega), smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun B b => ?_
    rw [← sum_cyclicAbove (fun A A' => D A A' (f B)) a, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A m => ?_
    simp [rel i hi A (by have := lev b m; omega) _ (mem_down.2 (sup_scale_mem m).2), outside]
  have ends {l : ℤ} {a : ℕ} (e : l + a = 0 ∨ l + a = n) : E l a = 0 := sum_eq_zero fun B b => sum_eq_zero fun A m => by
    have := lev b m
    have u := (sup_scale_mem m).2
    have := (mem_up_one.1 u).2
    rcases e with e | e
    · simp [h.first A (by omega) _ (mem_down.2 u)]
    · simp [h.last _ (by omega) _ u]
  have partial_sum (l k : ℕ) (hk : k ≤ n) : ∑ j ∈ range k, cyclicValue (residues O) α⁻¹ (j + 1 + l) •
      (∏ i ∈ range j, c i) • ∑ A ∈ R (j + 1), s A (f A) + (∏ i ∈ range k, c i) • E (-l) (k + l) = 0 := by
    induction k with
    | zero => simp [ends (l := -l) (a := l) (by omega)]
    | succ k ih => rw [← ih (by omega), step (a := k + l) hk (by omega), sum_range_succ, prod_range_succ, add_right_comm k 1]; module
  have zero {i} (hi : i < n) : ∑ A ∈ R (i + 1), s A (f A) = 0 := by
    refine (smul_eq_zero.1 (gen.inv.eq_zero_of_recurrence (one_lt_residues O)
      (c := fun j => (∏ i ∈ range j, c i) • ∑ A ∈ R (j + 1), s A (f A)) (fun l => ?_) hi)).resolve_left
      (prod_ne_zero_iff.2 fun j m => ne j (by grind))
    simpa only [ends (l := -l) (a := n + l) (by omega), smul_zero, add_zero] using partial_sum l n le_rfl
  have rest (k a : ℕ) (e : i + 1 + a + k = n) : E (i + 1) a = 0 := by
    induction k generalizing a with
    | zero => exact ends (by omega)
    | succ k ih => rw [step (i := i + 1 + a) (by omega) (by omega), zero (by omega), ih _ (by omega)]; simp
  refine ⟨zero hi, .trans (sum_congr rfl fun B _ => ?_) (rest (n - (i + 1)) 0 (by omega))⟩
  exact sum_congr cyclicAbove_one.symm fun A m => by rw [zero_add, cyclicAbove_one] at m; rw [sup_eq_left.2 (mem_up.1 m).2.1]

theorem Sections.sum_eq_zero (h : Sections D y) (gen : IsGeneric (residues O) α)
    (inv : ∀ (γ : Γ) B A C, D (γ • B) (γ • A) (f (γ • C)) = D B A (f C)) {i : ℕ} (hi : i < n) : ∑ A ∈ R (i + 1), y A (f A) = 0 := by
  have q := Nat.ne_zero_of_lt (one_lt_residues O)
  have (i) (hi : i < n) : ∃ c ≠ (0 : ℂ), ∀ A : Lat O K n, A.level = i + 1 → ∃ s, ∀ B ∈ down 1 A, D B A = s + c • outside (D A) B A := by
    obtain ⟨j, a, b, hj, ha, hb, e⟩ := h.equivalent i hi
    exact ⟨b / (a * residues O ^ j), by simp [*], fun A l => let ⟨z, e⟩ := e A l; exists_eq_add_outside hj ha e⟩
  choose! c ne hc using this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hi)
  obtain ⟨N, pos, hN⟩ : ∃ N : ℕ, (N : ℂ) ≠ 0 ∧ ∀ A : Lat O K (m + 1), #(down 1 A) = N :=
    ⟨_, Nat.cast_ne_zero.2 (qBinom_pos _ (by omega)).ne', fun _ => card_down_eq_qBinom⟩
  let s (A : Lat O K (m + 1)) := (N : ℂ)⁻¹ • (∑ B ∈ down 1 A, D B A - c (A.level - 1).toNat • residues O ^ m • ∑ A' ∈ up 1 A, D A A')
  have rel (i) (hi : i < m + 1) (A : Lat O K (m + 1)) (l : A.level = i + 1) : ∀ B ∈ down 1 A, D B A = s A + c i • outside (D A) B A := by
    obtain ⟨t, e⟩ := hc i hi A l
    have out (B) (m : B ∈ up 1 A) : ¬B.scale 1 ≤ A.scale 1 := fun l => (level_mono (scale_le_scale.1 l)).not_gt (by simp [(mem_up_one.1 m).2])
    have := sum_outside (D A) (W := A.scale 1) (A := A) (j := m) (by simp)
    rw [outside, filter_true_of_mem fun B m => (mem_down_iff.1 m).1, filter_true_of_mem out] at this
    suffices s A = t by rwa [this]
    simp only [s, sum_congr rfl e, sum_add_distrib, ← smul_sum, this, l, add_sub_cancel_right, Int.toNat_natCast, sum_const, hN]
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ pos]
  have inv' (γ : Γ) (A C) : s (γ • A) (f (γ • C)) = s A (f C) := by
    have l : (γ • A).level = A.level := level_sl_smul γ.1
    simp only [s, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply, l]
    rw [sum_equiv (s := down 1 A) (t := down 1 (γ • A)) (g := fun B => D B (γ • A) (f (γ • C))) (MulAction.toPerm γ)
        (fun B => by simp only [mem_down]; exact smul_mem_up.symm) fun B _ => (inv γ B A C).symm,
      sum_equiv (s := up 1 A) (t := up 1 (γ • A)) (g := fun B => D (γ • A) B (f (γ • C))) (MulAction.toPerm γ)
        (fun B => smul_mem_up.symm) fun B _ => (inv γ A B C).symm]
  obtain ⟨e, above⟩ := recurrence hR hf gen inv' h ne rel hi
  have below : ∑ A ∈ R (i + 1), ∑ B ∈ down 1 A, D B A (f A) = 0 := by
    simp only [s] at e
    rw [sum_congr rfl fun A m => by rw [(hR _).mem m]] at e
    simpa [← smul_sum, above, pos] using e
  obtain ⟨a, b, e⟩ := h.combination i hi
  rw [sum_congr rfl fun A m => by rw [e A ((hR _).mem m)]]
  simp [sum_add_distrib, ← smul_sum, above, below]

end RamanujanBound.Primitive

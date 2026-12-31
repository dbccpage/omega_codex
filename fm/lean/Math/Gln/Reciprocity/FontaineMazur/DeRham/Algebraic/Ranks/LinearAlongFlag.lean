import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.TestSubgroups

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Algebraic.Grading

variable {P : Points} {A B C : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] [AddCommGroup C] [Finite C]

def Sorts (x y x' y' : P.Point A) : Prop :=
  P.relabel (shearBy fun a => a) (P.sum x y) ∔ P.sum 0 (P.whole A) = P.sum x' (y' ∔ P.whole A)

theorem Sorts.sum {x y x' y' : P.Point A} {u v u' v' : P.Point B} (h : Sorts x y x' y') (k : Sorts u v u' v') :
    Sorts (P.sum x u) (P.sum y v) (P.sum x' u') (P.sum y' v') := by
  have key := congrArg (P.relabel (.prodProdProdComm A A B B)) (congrArg₂ P.sum h k)
  rw [← P.sum_coneAdd_sum, P.relabel_coneAdd, ← P.relabel_prodCongr,
    Boxes.relabel_comm (e' := .prodProdProdComm A A B B) (f' := shearBy fun a => a) (by intro; rfl)] at key
  simpa only [Sorts, P.relabel_prodProdProdComm, ← P.sum_whole, P.sum_coneAdd_sum, P.sum_zero] using key

theorem sum_smul_fst (a b : ℝ≥0) :
    P.sum ((a + b) • P.whole A) (b • P.whole B) = a • P.info Prod.fst ∔ b • P.whole _ := by
  simp [P.info_fst, ← P.sum_whole, P.smul_sum, P.sum_coneAdd_sum, smul_coneAdd_smul]

theorem sum_smul_snd (a b : ℝ≥0) :
    P.sum (b • P.whole A) ((a + b) • P.whole B) = a • P.info Prod.snd ∔ b • P.whole _ := by
  simp [P.info_snd, ← P.sum_whole, P.smul_sum, P.sum_coneAdd_sum, smul_coneAdd_smul]

theorem sorts_of_ge {b c : ℝ≥0} (le : b ≤ c) : Sorts (c • P.whole A) (b • P.whole A) (c • P.whole A) (b • P.whole A) := by
  obtain ⟨a, rfl⟩ := le_iff_exists_add'.1 le
  rw [Sorts, sum_smul_fst, P.relabel_coneAdd, P.relabel_smul, P.relabel_smul, P.relabel_whole,
    P.relabel_info_eq (W := Prod.fst) _ (by simp), ← sum_smul_fst, P.sum_coneAdd_sum, coneAdd_zero]

theorem sorts_one {a c : ℝ≥0} (h : a + c = 1) : Sorts (c • P.whole A) (P.whole A) (P.whole A) (c • P.whole A) := by
  let τ : Equiv.Perm (A × A) := Function.Involutive.toPerm (fun x => (x.2 - x.1, x.2)) fun x => by simp
  have fixed : P.relabel τ (P.info Prod.snd) = P.info Prod.snd := P.relabel_info_eq _ fun _ _ => .rfl
  have first := sum_smul_fst (P := P) (A := A) (B := A) a c
  have second := sum_smul_snd (P := P) (A := A) (B := A) a c
  have third := sum_smul_snd (P := P) (A := A) (B := A) c 1
  rw [h, one_smul] at first second
  simp only [← smul_coneAdd_smul, one_smul] at third
  have : P.relabel (shearBy fun a => a) (P.sum (c • P.whole A) (P.whole A)) =
      P.relabel τ (P.sum (P.whole A) (c • P.whole A)) := by
    simp only [first, second, P.relabel_coneAdd, P.relabel_smul, P.relabel_whole, P.relabel_info]; rfl
  rw [Sorts, this, ← P.info_snd, ← fixed, ← P.relabel_coneAdd, P.info_snd, P.sum_coneAdd_sum, coneAdd_zero, third,
    P.relabel_coneAdd, P.relabel_smul, fixed, P.relabel_whole]

theorem Sorts.inner_le {x y x' y' : P.Point A} (h : Sorts x y x' y') (Z : P.Point A) :
    ⟪Z, x⟫ + ⟪Z, y⟫ ≤ ⟪Z, x'⟫ + ⟪Z, y'⟫ + P.shearDist (fun a => a) Z Z * ‖P.sum x y‖ := by
  have shear := P.innerPairing.pair_le_shearBy_pair (fun a => a) (P.sum x y) Z Z
  have add := inner_add_inner_le (P.sum Z Z) (P.relabel (shearBy fun a => a) (P.sum x y)) (P.sum 0 (P.whole A))
  rw [h] at add
  rw [Points.innerPairing_pair, Points.innerPairing_pair, EuclideanCone.inner_comm,
    EuclideanCone.inner_comm _ (P.sum Z Z), P.inner_sum] at shear
  simp at add
  linarith

theorem inner_flag_le {c : ℝ≥0} (le : c ≤ 1) (Z : P.Point (A × B × C)) :
    ⟪Z, P.sum (P.whole A) (P.sum (c • P.whole B) 0)⟫ ≤ (1 - c) * ⟪Z, P.sum (P.whole A) 0⟫ +
      c * ⟪Z, P.sum (P.whole A) (P.sum (P.whole B) 0)⟫ +
      P.shearDist (fun a => a) Z Z * √(2 * log (Nat.card (A × B × C))) := by
  obtain ⟨a, h⟩ := le_iff_exists_add'.1 le
  have key := ((sorts_one h.symm).sum ((sorts_of_ge (le_refl c)).sum (sorts_of_ge (b := 0) (c := c) bot_le))).inner_le Z
  have first := sum_smul_fst (P := P) (A := A) (B := B × C) a c
  have second : P.sum (c • P.whole A) (P.sum (c • P.whole B) (0 : P.Point C)) =
    c • P.sum (P.whole A) (P.sum (P.whole B) 0) := by simp [P.smul_sum]
  rw [← h, one_smul, P.info_fst] at first
  simp only [EuclideanCone.zero_smul, ← P.smul_sum, P.sum_whole, first, second, P.inner_coneAdd_smul_whole,
    EuclideanCone.inner_smul_right, P.inner_whole] at key
  have short : ‖P.sum (c • P.whole (A × B × C)) (P.sum (P.whole A) (P.sum (c • P.whole B) (0 : P.Point C)))‖ ≤
      √(2 * log (Nat.card (A × B × C))) := by
    refine le_sqrt_of_sq_le ?_
    simp only [P.norm_sum_sq, P.norm_sum_zero, EuclideanCone.norm_smul, mul_pow, P.norm_whole_sq, log_card_prod]
    have : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ c.2 le
    nlinarith [log_natCast_nonneg (Nat.card A), log_natCast_nonneg (Nat.card B), log_natCast_nonneg (Nat.card C)]
  rw [show (1 - c : ℝ) = a from sub_eq_of_eq_add (mod_cast h)]
  linarith [mul_le_mul_of_nonneg_left short (P.shearDist_nonneg (fun a => a) Z Z)]

end FontaineMazurTheory.DeRham.Algebraic.Grading

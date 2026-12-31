import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open Matrix

namespace DpExtInverse

theorem bordered {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (v : Matrix (Fin r) (Fin 1) ℤ) (w : Matrix (Fin 1) (Fin r) ℤ)
    (a : Matrix (Fin 1) (Fin 1) ℤ) (hM : M.det ≠ 0) (h : (fromBlocks M v w a).det = 0) :
    (w * M.adjugate * v) 0 0 = M.det * a 0 0 := by
  have e : fromBlocks M v w a * fromBlocks 1 (-(M.adjugate * v)) 0 (M.det • 1) =
      fromBlocks M 0 w (M.det • a - w * M.adjugate * v) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        neg_add_cancel]
    · simp
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one, neg_add_eq_sub]
  have d := congrArg det e
  rw [det_mul, h, zero_mul, det_fromBlocks_zero₁₂, det_fin_one] at d
  have := (mul_eq_zero.1 d.symm).resolve_left hM
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  omega

theorem exists_minor {α β : Type} [Fintype α] (A : Matrix α β ℤ) : ∃ (r : ℕ) (f : Fin r → α) (g : Fin r → β),
    r ≤ Fintype.card α ∧ (A.submatrix f g).det ≠ 0 ∧
      ∀ (f' : Fin (r + 1) → α) (g' : Fin (r + 1) → β), (A.submatrix f' g').det = 0 := by
  have le : ∀ (r : ℕ) (f : Fin r → α) (g : Fin r → β), (A.submatrix f g).det ≠ 0 → r ≤ Fintype.card α := by
    intro r f g h
    have : Function.Injective f := fun i j e => by
      by_contra n
      exact h (det_zero_of_row_eq n (funext fun k => by simp [e]))
    simpa using Fintype.card_le_of_injective f this
  by_contra n
  have all : ∀ r : ℕ, ∃ (f : Fin r → α) (g : Fin r → β), (A.submatrix f g).det ≠ 0 := by
    intro r
    induction r with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ r ih =>
      obtain ⟨f, g, h⟩ := ih
      by_contra m
      exact n ⟨r, f, g, le r f g h, h, fun f' g' => by_contra fun z => m ⟨f', g', z⟩⟩
  obtain ⟨f, g, h⟩ := all (Fintype.card α + 1)
  have := le _ f g h
  omega

end DpExtInverse

theorem inverse : LInverse := by
  intro α β _ _
  classical
  refine ⟨(Fintype.card α).factorial + Fintype.card α, fun A Y hY hA => ?_⟩
  obtain ⟨r, f, g, hr, hM, hz⟩ := DpExtInverse.exists_minor A
  set M := A.submatrix f g with hMd
  have key : A.submatrix id g * M.adjugate * A.submatrix f id = M.det • A := by
    ext i j
    have := DpExtInverse.bordered M (A.submatrix f fun _ => j) (A.submatrix (fun _ => i) g)
      (A.submatrix (fun _ => i) fun _ => j) hM (by
        rw [← hz (Sum.elim f (fun _ => i) ∘ finSumFinEquiv.symm) (Sum.elim g (fun _ => j) ∘ finSumFinEquiv.symm),
          ← det_submatrix_equiv_self finSumFinEquiv.symm, ← submatrix_submatrix]
        congr 2
        ext (p | p) (q | q) <;> rfl)
    exact this
  refine ⟨M.det.natAbs, M.det.sign • ((1 : Matrix β β ℤ).submatrix id g * M.adjugate * (1 : Matrix α α ℤ).submatrix f id),
    Int.natAbs_pos.2 hM, ?_, ?_⟩
  · have h1 := det_le (A := (Int.castRingHom ℝ).mapMatrix M) (abv := AbsoluteValue.abs) (x := Y) fun i j => hA (f i) (g j)
    rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (M.det.natAbs : ℝ) ≤ r.factorial * Y ^ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h1
    have o : (1 : ℝ) ≤ Y + 2 := by linarith
    rw [pow_add]
    refine h2.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · calc (r.factorial : ℝ) ≤ 2 ^ (Fintype.card α).factorial := by
            exact_mod_cast (Nat.factorial_le hr).trans Nat.lt_two_pow_self.le
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    · exact (pow_le_pow_left₀ hY (by linarith) _).trans (pow_le_pow_right₀ o hr)
  · have e1 : A * (1 : Matrix β β ℤ).submatrix id g = A.submatrix id g := by
      ext i j; simp [mul_apply, one_apply]
    have e2 : (1 : Matrix α α ℤ).submatrix f id * A = A.submatrix f id := by
      ext i j; simp [mul_apply, one_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, key, smul_smul,
      Int.sign_mul_self_eq_natAbs, natCast_zsmul]

end AbelianMotives.ClassicalResults₂.PeriodTheorem

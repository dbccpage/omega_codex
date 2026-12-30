import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Defs
noncomputable section
namespace SteinbergForms.Sections
open Filling Matrix Finsupp
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ}

theorem exists_permute (σ : Equiv.Perm (Fin n)) (k) : ∃ b : SL(n, ℚ_[ℓ]), ∀ s, ∀ i ≠ k, b • Wall.coord s i = .coord s (σ i) := by
  let d : Fin n → ℚ_[ℓ] := Pi.mulSingle k σ.sign
  have sq : (σ.sign * σ.sign : ℚ_[ℓ]) = 1 := by norm_cast; simp
  let b : SL(n, ℚ_[ℓ]) := ⟨(diagonal d).submatrix σ.symm id, by rw [det_permute]; simpa [d]⟩
  have inv : (b⁻¹).1ᵀ = b.1 := by
    have : b.1ᵀ * b.1 = 1 := by
      simp only [b, transpose_submatrix, submatrix_mul_equiv, diagonal_transpose, diagonal_mul_diagonal, submatrix_id_id, ← Pi.mul_def, d, ← Pi.mulSingle_mul, sq]
      simp
    rw [← left_inv_eq_right_inv (c := (b⁻¹).1) this congr(($(mul_inv_cancel b)).1), transpose_transpose]
  refine ⟨b, fun s i ne => Wall.ext rfl (funext fun j => ?_)⟩
  rw [Wall.form_smul, Wall.coord_side, show Wall.mat s b = b.1 from ite_eq_left_iff.2 fun _ => inv]
  simp +contextual [Wall.coord_form, -Wall.coord_side, mulVec, dotProduct, b, diagonal_apply, Pi.single_apply, Equiv.symm_apply_eq, d, ne]

theorem exists_shear {i j : Fin n} (ne : i ≠ j) :
    ∃ b : SL(n, ℚ_[ℓ]), (∀ k ≠ j, b • Wall.coord 0 k = .coord 0 k) ∧ (b • Wall.coord 0 j).form = Pi.single j 1 + Pi.single i 1 := by
  obtain ⟨b, e⟩ : ∃ b : SL(n, ℚ_[ℓ]), b.1 = transvection i j 1 := ⟨⟨_, det_transvection_of_ne i j ne 1⟩, rfl⟩
  refine ⟨b, fun k h => Wall.ext rfl ?_, ?_⟩ <;> ext r
  · simp [Wall.form_smul, mulVec, dotProduct, Wall.mat, e, transvection, one_apply, Pi.single_apply, h.symm]
  · simp [Wall.form_smul, mulVec, dotProduct, Wall.mat, e, transvection, one_apply, Pi.single_apply, Matrix.single_apply, eq_comm]

theorem corner_of_flag [NeZero n] {P : Divisor n → Prop} {m : Fin 2 → ℝ} (three : 2 < n) (pos : 0 ≤ m) (mono : Monotone P)
    (move : ∀ (b : SL(n, ℚ_[ℓ])) {D}, P D → P (D.mapDomain (b • ·)))
    (basis : ∀ (b : SL(n, ℚ_[ℓ])) {D} (w : Wall n), (∀ i, P (D + .single (b • .coord w.side i) (m w.side))) → P (D + .single w (n * m w.side)))
    (flag : P (.poles n m)) (i) : P (.corner ((n + 1) • m) i) := by
  have pair {i j} (ne : i ≠ j) : P (.single (.coord 0 i) (m 0) + .single (.coord 1 j) (m 1)) := by
    obtain ⟨k, p, q⟩ := Fin.exists_ne_and_ne_of_two_lt 0 ⊤ three
    have z : (⊤ : Fin n) ≠ 0 := by simp [Fin.ext_iff]; omega
    obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), σ 0 = i ∧ σ ⊤ = j :=
      ⟨.swap (Equiv.swap 0 i ⊤) j * .swap 0 i, by simp only [Equiv.Perm.mul_apply]; grind, by simp⟩
    obtain ⟨b, e⟩ := exists_permute σ k
    simpa [Divisor.poles_apply, mapDomain_add, Wall.pole, pole, e _ _ p.symm, e _ _ q.symm] using move b flag
  have two {i j} (ne : i ≠ j) (w : Wall n) (e : w.side = 1) : P (.single (.coord 0 i) (m 0) + .single (.coord 0 j) (m 0) + .single w (n * m 1)) := by
    refine e ▸ basis 1 w fun k => ?_
    rw [one_smul, e]
    obtain rfl | h := eq_or_ne i k
    exacts [mono (by simpa using pos 0) (pair ne.symm), mono (by simpa using pos 0) (pair h)]
  obtain ⟨j, ne, -⟩ := Fin.exists_ne_and_ne_of_two_lt (i 0) 0 three
  obtain ⟨b, fix, e⟩ := exists_shear ne
  obtain ⟨c, fix', e'⟩ := exists_shear ne.symm
  refine mono ?_ (basis b (D := .single (.coord 0 (i 0)) (m 0) + .single (.coord 1 (i 1)) (n * m 1)) (.coord 0 (i 0)) fun k => ?_)
  · rw [add_right_comm, ← Finsupp.single_add, Divisor.corner, Fin.sum_univ_two]
    gcongr <;> simp <;> linarith [show 0 ≤ m 1 from pos 1]
  rw [add_right_comm, Wall.coord_side]
  obtain rfl | h := eq_or_ne k (i 0)
  · rw [show b • Wall.coord 0 (i 0) = c • .coord 0 j from Wall.ext rfl (by rw [e, e', add_comm])]
    simpa only [mapDomain_add, mapDomain_single, fix' _ ne.symm, smul_inv_smul] using move c (two ne.symm (c⁻¹ • .coord 1 (i 1)) rfl)
  · rw [fix k h]; exact two h.symm _ rfl

end SteinbergForms.Sections

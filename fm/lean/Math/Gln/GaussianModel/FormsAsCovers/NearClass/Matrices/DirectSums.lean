import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.SmallErrors

namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent Finset

variable {R : Type} [OpField R] {n : ℕ} {P P' P'' x y : R} {W : Set Site}

structure Copies (n : ℕ) (P : R) where
  a : Fin n → R
  b : Fin n → R
  mul (k l) : b k * a l = if k = l then P else 0

theorem exists_copies (i : P * P = P) (l : n * ‖P‖ ≤ 1) (c : W.Countable) (o : Lies Wᶜ P) : ∃ A : Copies n P, Lies Wᶜ (A.a, A.b) := by
  obtain ⟨e, orth, r, -⟩ := exists_orthogonal R n (norm_nonneg P) l
  choose b a ba _ _ be ea _ using fun k => exists_equivalent i (orth.idem k) (r k).symm
  have h k l : b k * a l = if k = l then P else 0 := by
    split_ifs with h
    · rw [h, ba]
    · rw [← be, ← ea, mul_assoc, ← mul_assoc (e k), orth.ortho h]; simp
  obtain ⟨g, f, o⟩ := o.exists_copy c (Nominal.lies (a, b))
  exact ⟨⟨g • a, g • b, fun k l => by rw [Pi.smul_apply, Pi.smul_apply, ← smul_mul', h]; simp [f]⟩, o⟩

namespace Copies
variable (A : Copies n P) (B : Copies n P') (C : Copies n P'')

def sum : R →+ R := .mk' (fun x => ∑ l, A.a l * x * B.b l) (by simp [mul_add, add_mul, sum_add_distrib])

theorem sum_apply : A.sum B x = ∑ l, A.a l * x * B.b l := rfl

theorem mul' (k l) (x : R) : A.b k * (A.a l * x) = if k = l then P * x else 0 := by simp [← mul_assoc, A.mul]

theorem sum_mul_sum (h : P' * y = y) : A.sum B x * B.sum C y = A.sum C (x * y) := by
  simp [sum_apply, sum_mul, mul_sum, mul_assoc, B.mul', show ∀ z, P' * (y * z) = y * z by simp [← mul_assoc, h]]

theorem mul_sum (h : y ⫫ A.a) : y * A.sum B x = A.sum B (y * x) := by
  simp only [sum_apply, Finset.mul_sum, ← mul_assoc, fun l => (h.symm.apply l).commute.eq]

theorem sum_mul (h : y ⫫ B.b) : A.sum B x * y = A.sum B (x * y) := by
  simp only [sum_apply, Finset.sum_mul, mul_assoc, fun l => (h.symm.apply l).commute.eq]

theorem rank_sum (h : P * x = x) (k : x * P' = x) : ‖A.sum B x‖ = n * ‖x‖ := by
  have h' y : P * (x * y) = x * y := by rw [← mul_assoc, h]
  have k' y : x * (P' * y) = x * y := by rw [← mul_assoc, k]
  suffices ∀ s : Finset (Fin n), ‖∑ l ∈ s, A.a l * x * B.b l‖ = #s * ‖x‖ by simpa [sum_apply] using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert l s new ih =>
    have r : ‖A.a l * x * B.b l‖ = ‖x‖ := (rank_mul_le_mid ..).antisymm (by
      simpa [mul_assoc, A.mul', B.mul, h, k] using rank_mul_le_mid (A.b l) (A.a l * x * B.b l) (B.a l))
    rw [sum_insert new, rank_add_of_blocks (e := A.a l * A.b l) (f := B.a l * B.b l), ih, r, card_insert_of_notMem new]
    · push_cast; ring
    all_goals simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, A.mul', B.mul', h', k', new]

theorem le_of_dvd (h : P * x = x) (i : P * P = P) (d : ∀ l, y ∣ A.a l * x) : n * ‖x‖ ≤ ‖y‖ := by
  obtain ⟨z, e⟩ := OpField.regular x
  obtain ⟨w, f⟩ : y ∣ A.sum A (x * (z * P)) := by
    rw [sum_apply]; exact dvd_sum fun l _ => by rw [← mul_assoc]; exact ((d l).mul_right _).mul_right _
  rw [← rank_mul_quasi (x := x) (y := z * P) (by rw [← mul_assoc, mul_assoc _ P, h, e]), ← A.rank_sum A (by rw [← mul_assoc, h]) (by simp [mul_assoc, i]), f]
  exact rank_mul_le_left ..

end Copies
end FormsAsCovers.Near.Cells

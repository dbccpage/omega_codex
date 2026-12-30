import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Automorphic Matrix ComplexConjugate Finset
open scoped Kronecker

variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ} {f φ : G → ℂ}

inductive Virtual : (G → ℂ) → Prop
  | char {d : ℕ} {f : G → ℂ} : IsChar d f → Virtual f
  | add {f φ : G → ℂ} : Virtual f → Virtual φ → Virtual fun g => f g + φ g
  | smul {f : G → ℂ} (r : ℝ) : Virtual f → Virtual fun g => r * f g

namespace Virtual

theorem of_eq (h : Virtual f) (e : ∀ g, f g = φ g) : Virtual φ := funext e ▸ h

theorem const (r : ℝ) : Virtual fun _ : G => (r : ℂ) := ((char isChar_one).smul r).of_eq (by simp)

theorem sub (h : Virtual f) (k : Virtual φ) : Virtual fun g => f g - φ g := (h.add (k.smul (-1))).of_eq fun g => by push_cast; ring

theorem star (h : Virtual f) : Virtual fun g => conj (f g) := by
  induction h with
  | char h => exact char h.star
  | add _ _ a b => exact (a.add b).of_eq (by simp)
  | smul r _ a => exact (a.smul r).of_eq (by simp)

theorem mul (h : Virtual f) (k : Virtual φ) : Virtual fun g => f g * φ g := by
  induction h with
  | char h => induction k with
    | char k => exact char (h.mul k)
    | add _ _ a b => exact (a.add b).of_eq fun g => by ring
    | smul r _ a => exact (a.smul r).of_eq fun g => by ring
  | add _ _ a b => exact (a.add b).of_eq fun g => by ring
  | smul r _ a => exact (a.smul r).of_eq fun g => by ring

theorem bounded (h : Virtual f) : ∃ C, ∀ g, ‖f g‖ ≤ C := by
  induction h with
  | char h => exact ⟨_, h.norm_le⟩
  | add _ _ a b => exact ⟨_, fun g => norm_add_le_of_le (a.choose_spec g) (b.choose_spec g)⟩
  | smul r _ a => exact ⟨_, fun g => norm_mul_le_of_le le_rfl (a.choose_spec g)⟩

end Virtual

section

variable (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = (ρ g)ᴴ)
include c u

theorem isChar_of_inv : IsChar (Fintype.card ι) fun g => (ρ g).trace :=
  isChar_trace ρ c fun g => by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← u, ← map_mul, mul_inv_cancel, map_one]

theorem virtual_diagonal (r : ι → ℝ) (h : ∀ g i j, r i ≠ r j → ρ g i j = 0) : Virtual fun g => ∑ i, r i * ρ g i i := by
  classical
  have block (x : ℝ) : Virtual fun g => ∑ i with r i = x, r i * ρ g i i := by
    let σ : G →* Matrix {i // r i = x} {i // r i = x} ℂ := ⟨⟨fun g => (ρ g).submatrix Subtype.val Subtype.val,
      by simp [submatrix_one _ Subtype.val_injective]⟩, fun g k => by
        ext i j
        simp only [map_mul, submatrix_apply, mul_apply]
        exact (Fintype.sum_of_injective _ Subtype.val_injective _ _
          (fun l n => by rw [h g i l fun e => n ⟨⟨l, e.symm.trans i.2⟩, rfl⟩, zero_mul]) fun _ => rfl).symm⟩
    refine ((Virtual.char (isChar_of_inv σ (c.matrix_submatrix _ _) fun g => by simp [σ, u])).smul x).of_eq fun g => ?_
    rw [trace, mul_sum, sum_subtype (p := (r · = x)) {i | r i = x} (by simp)]
    exact sum_congr rfl fun i _ => by rw [i.2]; rfl
  have sum (s : Finset ℝ) : Virtual fun g => ∑ x ∈ s, ∑ i with r i = x, r i * ρ g i i := by
    induction s using cons_induction with
    | empty => simpa using Virtual.const 0
    | cons x s _ k => simpa only [sum_cons] using (block x).add k
  exact (sum (univ.image r)).of_eq fun g => sum_fiberwise_of_maps_to (by simp) _

theorem virtual_trace {M : Matrix ι ι ℂ} (h : M.IsHermitian) (k : ∀ g, Commute M (ρ g)) : Virtual fun g => (M * ρ g).trace := by
  let e := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary)
  have m : e M = _ := h.conjStarAlgAut_star_eigenvectorUnitary
  refine (virtual_diagonal ((e : Matrix ι ι ℂ →* Matrix ι ι ℂ).comp ρ) ((continuous_const.mul c).mul continuous_const)
    (fun g => (congrArg e (u g)).trans (map_star e _)) h.eigenvalues fun g i j n => ?_).of_eq fun g => ?_
  · have := congr($(((k g).map e).eq) i j)
    rw [m, diagonal_mul, mul_diagonal, mul_comm, mul_eq_mul_left_iff] at this
    exact this.resolve_left (by simpa)
  · trans (e M * e (ρ g)).trace
    · simp only [m, trace, Matrix.diag, diagonal_mul]; rfl
    · rw [← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle]; simp

theorem virtual_perm (e : Equiv.Perm ι) (h : ∀ g i j, ρ g (e i) (e j) = ρ g i j) : Virtual fun g => ∑ i, (ρ g (e i) i + ρ g (e.symm i) i) := by
  have k (g) : Commute (e.permMatrix ℂ) (ρ g) := by
    ext i j
    simpa [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] using h g i (e.symm j)
  refine (virtual_trace ρ c u (isHermitian_add_transpose_self (e.permMatrix ℂ)) fun g => (k g).add_left ?_).of_eq fun g => ?_
  · simpa only [u, star_eq_conjTranspose, conjTranspose_conjTranspose] using (k g⁻¹).star_star
  · simp [add_mul, trace, PEquiv.toMatrix_toPEquiv_mul]

end

theorem exists_rep (h : IsChar d f) : ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, Continuous ρ ∧ (∀ g, ρ g⁻¹ = (ρ g)ᴴ) ∧ ∀ g, (ρ g).trace = f g :=
  h.imp fun ρ h => ⟨h.1, fun g => (left_inv_eq_right_inv (h.2.1 g).1 (by simp [← map_mul])).symm, h.2.2⟩

@[simps] def kron {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ) : G →* Matrix (ι × κ) (ι × κ) ℂ :=
  ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩

theorem virtual_square (h : IsChar d f) : Virtual fun g => f (g ^ 2) := by
  obtain ⟨ρ, c, u, t⟩ := exists_rep h
  refine ((virtual_perm (kron ρ ρ) (continuous_matrix fun i j => (c.matrix_elem _ _).mul (c.matrix_elem _ _))
    (by simp [u, conjTranspose_kronecker]) (.prodComm _ _) (by simp [mul_comm])).smul 2⁻¹).of_eq fun g => ?_
  simp only [← t, sq, map_mul, trace, Matrix.diag, mul_apply, Fintype.sum_prod_type, mul_sum]
  congr! 2; simp; ring

theorem virtual_cube (h : IsChar d f) : Virtual fun g => f (g ^ 3) := by
  obtain ⟨ρ, c, u, t⟩ := exists_rep h
  refine ((virtual_perm (kron ρ (kron ρ ρ)) (continuous_matrix fun i j => (c.matrix_elem _ _).mul ((c.matrix_elem _ _).mul (c.matrix_elem _ _)))
    (by simp [u, conjTranspose_kronecker]) ((Equiv.prodComm _ _).trans (.prodAssoc _ _ _)) fun g i j => by simp; ring).smul 2⁻¹).of_eq fun g => ?_
  have e : f (g ^ 3) = ∑ i, ∑ j, ∑ k, ρ g i j * (ρ g j k * ρ g k i) := by simp only [← t, pow_three, map_mul, trace, Matrix.diag, mul_apply, mul_sum]
  rw [sum_add_distrib, show f (g ^ 3) = (2⁻¹ : ℝ) * (f (g ^ 3) + f (g ^ 3)) by push_cast; ring, e]
  simp only [Fintype.sum_prod_type]
  congr 2
  · rw [sum_comm]; congr! 3; simp [mul_comm]
  · congr! 3; simp; ring

end SteinbergRankThree.Full.Cases

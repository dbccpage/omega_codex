import Gln.GaussianModel.SteinbergForms.Definite.Cells.ProductCells
import Gln.GaussianModel.SteinbergForms.Definite.Cells.StableLattices

namespace SteinbergForms.Definite

open scoped MatrixGroups

variable [Datum] {γ : Γ}

theorem Cells.exists_charpoly (γ : Γ) (i) : ∃ y : SL(n, ℚ_[ℓ]), (matL i γ.1.1).charpoly = y.1.charpoly ∧ (Γ.toSL γ i = y ∨ Γ.toSL γ i = y⁻¹) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine ⟨((atL 0).toSL γ).transpose, (Matrix.charpoly_transpose _).symm, .inr (eq_inv_of_mul_eq_one_left (Subtype.ext ?_))⟩
    change ((atL 0).toSL γ).1⁻¹.transpose * ((atL 0).toSL γ).1.transpose = 1
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (((atL 0).toSL γ).2.symm ▸ isUnit_one), Matrix.transpose_one]
  · exact ⟨Γ.toSL γ 1, rfl, .inl rfl⟩

theorem Cells.of_irreducible {i} (h : Irreducible (matL i γ.1.1).charpoly) : ∃ h : (fixed (Γ.toSL γ i)).Finite, ∑ σ ∈ h.toFinset, sign σ = -1 := by
  obtain ⟨y, e, c⟩ := exists_charpoly γ i
  rw [e] at h
  obtain ⟨A, p, q⟩ := exists_stable h
  rw [show fixed (Γ.toSL γ i) = fixed y by obtain c | c := c <;> simp only [c, fixed_inv]]
  exact ⟨finite_fixed h, sum_sign p q _⟩

theorem exists_pairing {i} (sep : (matL i γ.1.1).charpoly.Separable) (red : ¬Irreducible (matL i γ.1.1).charpoly) :
    ∃ f, Set.BijOn f (fixedCells 0 (Γ.toSL γ)) (fixedCells 1 (Γ.toSL γ)) ∧
      ∀ δ, Commute δ (Γ.toSL γ) → ∀ c ∈ fixedCells 0 (Γ.toSL γ), f (δ • c) = δ • f c := by
  obtain ⟨y, e, c⟩ := Cells.exists_charpoly γ i
  rw [e] at sep red
  obtain ⟨W, w, h⟩ := Cells.exists_proper sep red
  exact Cells.pairing (i := i) w (by obtain c | c := c <;> simpa only [c, Commute.inv_right_iff] using h)

theorem finite_fixedCells (h : ∀ i, Irreducible (matL i γ.1.1).charpoly) (k) : (fixedCells k (Γ.toSL γ)).Finite :=
  Cells.finite (fun i => (Cells.of_irreducible (h i)).fst) k

theorem ncard_fixedCells (h : ∀ i, Irreducible (matL i γ.1.1).charpoly) :
    (fixedCells 0 (Γ.toSL γ)).ncard = (fixedCells 1 (Γ.toSL γ)).ncard + 1 := Cells.ncard_eq _ fun i => (Cells.of_irreducible (h i)).snd

end SteinbergForms.Definite

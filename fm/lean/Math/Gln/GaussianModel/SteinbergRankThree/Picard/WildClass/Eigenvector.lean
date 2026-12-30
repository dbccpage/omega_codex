import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.Eigencochain
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.InvariantPart

namespace SteinbergRankThree.Picard.Wild

open MeasureTheory Hodge Descent Representation
open scoped RealInnerProductSpace

variable [Datum] {f : SteinbergForm} {v : 𝔾 → Lp ℝ 2 Γ.prob} {A : Base 𝔾} {κ d : ℝ}

variable (f v) in
structure IsType : Prop where
  occurs : Occurs f v
  eigen : ∃ s : Smoothing, s.IsEigen v
  moves : ∃ g, v g ≠ v 1

theorem Eigencochain.isType {w} (c : Eigencochain f w) (h : IsEven w) : IsType f c.v := by
  obtain ⟨ψ, cont, compact, symm, e⟩ := h.exists_square (v := fun u => c.v (G.toGt u)) (C := ‖c.v 1‖) (μ := c.μ)
    (c.v.continuous.comp G.isOpenEmbedding_toGt.continuous) (fun u => le_of_eq (by simpa using c.occurs.inner_mul 1 1 (G.toGt u))) fun g => c.eigen (G.toGt g)
  exact ⟨c.occurs, ⟨⟨ψ, cont, compact, symm, _, pow_ne_zero 2 c.μ_ne_zero⟩, c.v.continuous, e⟩, c.moves⟩

namespace IsType

variable (t : IsType f v)
include t

theorem inner_eq (a b) : ⟪v (a * b⁻¹), v 1⟫ = ⟪v a, v b⟫ := by simpa using t.occurs.inner_mul a b b⁻¹

theorem inner_inv (a) : ⟪v a⁻¹, v 1⟫ = ⟪v a, v 1⟫ := by simpa [real_inner_comm (v a)] using t.inner_eq 1 a

theorem exists_of_gram {y} (h : A.IsTrue y) (n : κ ≠ 0) (gram : ∀ a b, A.act a y ⬝ A.act b y = -(κ * ⟪v (a * b⁻¹), v 1⟫ + d ^ 2)) :
    ∃ y ≠ 0, A.IsTrue y ∧ A.OfType v y := exists_ofType h (by simpa only [t.inner_eq] using gram) (sq_nonneg d) n t.moves

end IsType

end SteinbergRankThree.Picard.Wild

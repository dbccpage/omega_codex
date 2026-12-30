import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.AffineReduction.ClosedSubschemes

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits AffineSpace EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

theorem embed : St_Embed := by
  intro κ _ M _ f _ V
  obtain ⟨k, _, a, e, l, he, hl, ef, lf, hV, hW⟩ := AffGeom.embed f V
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin k
  refine ⟨_, 𝔸(k; Sp κ) ↘ Sp κ, N, fun i => coord _ (ε.symm i),
    ⟨(Set.range e ∪ Set.range l)ᶜ, (e.isClosedEmbedding.isClosed_range.union l.isClosedEmbedding.isClosed_range).isOpen_compl⟩,
    fun _ g s => AffGeom.univ ε.symm g s, hW, _, e, l, a, coord _, he, hl, ef, ?_, hV, rfl⟩
  rw [lf]
  exact fun _ g s => AffGeom.univ (Equiv.refl _) g s

end MainClauses.ArithmeticGeometry.Mixed

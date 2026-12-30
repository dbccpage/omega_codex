import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.FlathDecomposition
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mem_maximalCompact_iff_mem_unitary {k : GL (Fin n) 𝕜} : k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜 ↔ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n) :=
  (Matrix.mem_unitaryGroup_iff').trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm

theorem isMod_iff_isGK {Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} : IsMod Q ↔ AutomorphicRepresentationsGL.IsGK Q :=
  ⟨fun h f hf => ⟨ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.smooth_iff.1 (h.2 f hf).1, ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.fin_iff.1 (h.2 f hf).2,
      fun k hk => (h.1 f hf).1 k (mem_maximalCompact_iff_mem_unitary.2 hk), fun X => (h.1 f hf).2 X⟩,
    fun h => ⟨fun f hf => ⟨fun k hk => (h f hf).2.2.1 k (mem_maximalCompact_iff_mem_unitary.1 hk), fun X => (h f hf).2.2.2 X⟩,
      fun f hf => ⟨ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.smooth_iff.2 (h f hf).1, ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.fin_iff.2 (h f hf).2.1⟩⟩⟩

theorem IrreducibleGKModule.isMod (c : IrreducibleGKModule 𝕜 n) : IsMod c.Q := ⟨c.irr.2.1, c.smooth⟩

theorem IsMod.sub {N Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (h : IsMod Q) (s : LanglandsQuotient.IsGKSubmodule N) (le : N ≤ Q) : IsMod N :=
  ⟨s, fun f hf => h.2 f (le hf)⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition

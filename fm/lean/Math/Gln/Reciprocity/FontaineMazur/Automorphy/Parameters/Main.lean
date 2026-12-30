import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Tempered
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Conductor
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Artin
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.EllipticCurves

open FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters

variable [Correspondence]

theorem pairs : ∀ P ∈ cuspidal, ∀ Q ∈ cuspidal, ∃ N, (P.tensor Q).HasEquation N := fun P mem Q mem' => by
  obtain ⟨R, sum, same, -⟩ := exists_product mem mem'
  simpa only [Parameter.HasEquation, same] using exists_hasEquation sum

theorem isLocalLanglands [Modularity] : IsLocalLanglands cuspidal :=
  ⟨⟨fun _ => isBounded_of_mem, pairs, standard, artin, curves⟩, exists_isOf⟩

theorem exists_isLocalLanglands [Modularity] :
    ∃ (𝔔 : ∀ p, PrimeAbove (AlgebraicClosure ℚ) p) (𝒮 : Set (Parameter 𝔔)), IsLocalLanglands 𝒮 :=
  ⟨chosen, cuspidal, isLocalLanglands⟩

end FontaineMazurTheory.Automorphy.Parameters

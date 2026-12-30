import Gln.PCurvature.GrothendieckKatz.Cover.Generic
import Gln.PCurvature.GrothendieckKatz.Cover.Normalization
import Gln.PCurvature.GrothendieckKatz.Cover.Converse
import Gln.PCurvature.GrothendieckKatz.Galois.Group
import Gln.PCurvature.GrothendieckKatz.Galois.Minimal

noncomputable section

open AlgebraicGeometry
open scoped Matrix

namespace GrothendieckKatz

theorem CoordinateForm.grothendieck (hG : CoordinateForm) : GrothendieckConjecture := by
  intro k _ _ X _ _ _ E _ _ C
  refine ⟨fun h => ?_, fun ⟨Y, π, _, _, _, h⟩ => h.zeroPCurvatures⟩
  obtain ⟨M, _, _, n, _, ⟨s⟩⟩ := h.exists_genericSolutions hG
  exact s.exists_cover

theorem CoordinateForm.katz (hG : CoordinateForm) : KatzConjecture := by
  intro k L V _ _ _ _ _ _ _ n e C
  obtain ⟨G, hgal, hlie⟩ := C.exists_genericGaloisGroup e
  have hA := C.isConnection_matrix e
  refine ⟨G, hgal, ?_, fun H hH => ?_⟩
  · obtain ⟨u, hu, h⟩ := pCurvatureMem_galoisLie hA
    obtain ⟨𝓜, h𝓜⟩ := exists_model_of_field k hu
    obtain ⟨hdef, hmem⟩ := h 𝓜.B.toSubring h𝓜
    rw [hlie, C.pCurvaturesIn_iff]
    exact ⟨𝓜, hdef, 0, fun p _ => hmem p⟩
  · obtain ⟨d, x, D, hx, hD, h⟩ := ((C.pCurvaturesIn_iff e _).1 hH).exists_coordinates hA
    exact hlie ▸ galoisLie_subset hG hx hD hA H h

end GrothendieckKatz

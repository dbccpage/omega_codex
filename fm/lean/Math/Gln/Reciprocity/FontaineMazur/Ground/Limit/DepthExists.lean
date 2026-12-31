import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth
import Gln.Reciprocity.FontaineMazur.Ground.Limit.UltraproductDepth

namespace FontaineMazurTheory.Scales

theorem exists_depthLimit {ι : Type} (c : Scales ι) (Λ : ι → DepthSpace) :
    ∃ Λ', Nonempty (c.DepthLimit Λ Λ') := ⟨_, ⟨UltraDepth.limit c Λ⟩⟩

end FontaineMazurTheory.Scales

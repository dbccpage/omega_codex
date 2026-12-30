import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth
import Gln.Reciprocity.FontaineMazur.Ground.Limit.UltraproductLatticeBundle

namespace FontaineMazurTheory.Scales

theorem exists_bundleLimit {ι : Type} (c : Scales ι) {Λ : ι → DepthSpace} {Λ' : DepthSpace}
    (D : c.DepthLimit Λ Λ') (E : ∀ i, Bundle (Λ i)) [c.IsTame E] :
    ∃ E', Nonempty (c.BundleLimit D E E') := ⟨_, ⟨UltraLat.limit E D⟩⟩

end FontaineMazurTheory.Scales

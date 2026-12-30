import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs

namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂

theorem canonicalLifts_of (h : CanonicalLiftExistence 2) (t : CanonicalLiftHeight.HFinal) (W : VersalFamily.Witness 2 3) (B : ∀ g, 0 < g → Basic' (W.family g)) : CanonicalLifts W :=
  t W B fun p v P e hv o => (h W p v P e hv o).imp fun _ k => ⟨k.1.1, fun g hg => k.2 g hg (B g hg)⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂

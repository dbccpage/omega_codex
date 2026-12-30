import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.ApproximateFrame
import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.Generation

namespace Maass.Descent

instance : NearFrames := ⟨fun _ _ s _ => Compare.near s, fun _ _ _ _ _ _ r l c s => Compare.generate r l c s⟩

end Maass.Descent

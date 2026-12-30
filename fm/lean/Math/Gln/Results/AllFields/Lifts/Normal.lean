import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.NormalMatrices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SectionsAndComplements.Close.FunctorialLifts

theorem st_normal : St_normal := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h p => Normal.normal h fun g => (p g).imp fun _ ⟨_, e⟩ => ⟨_, e⟩

end SectionsAndComplements.Close.FunctorialLifts

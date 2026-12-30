import Gln.GaussianModel.QuaternionForms.GlobalCurve.TranslationsAndPeriods

namespace QuaternionForms
open GaussianFoundations (Flow)

open Classical in
noncomputable def covolume {Z : Flow} (D : Subgroup Z) [Cocompact D] : ℝ := if h : ∃ ℓ, Scaled.Cyclic D ℓ then h.choose else 1

end QuaternionForms

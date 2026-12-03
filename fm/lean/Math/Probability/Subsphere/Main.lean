import Mathlib
import probability.subsphere.estimates.Weighted
import probability.subsphere.estimates.HalfPrecision
import probability.subsphere.estimates.AffinePrecision
import probability.subsphere.estimates.FixedPrecision
import probability.subsphere.mixture.Domination

namespace OAI

section
noncomputable section
universe u v w
namespace SubsphereCurrent

theorem full_current_main_scope : CurrentMainScope.{u,v,w} := by
  exact ⟨explicit_precision, Weighted.radius_weighted_full_estimate,
    half_precision, Affine.all_affine_full_estimate, Fixed.dimension_estimate,
    Mixture.mixture_estimate⟩

end SubsphereCurrent
end
end

end OAI

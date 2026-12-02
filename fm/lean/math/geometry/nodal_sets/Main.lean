import geometry.nodal_sets.smooth_limit.SphereIterationPositiveLimit
import geometry.nodal_sets.smooth_limit.SpherePersistentLimitMain

namespace OAI

namespace Yau.Target

theorem yau_nodal_set_upper_bound_counterexample : MainTarget := by
  obtain ⟨r,delta,s,hfreq,b,hb,hnear⟩ := sphere_iteration_positive_limit
  exact sphere_persistent_limit_implies_main s hfreq b hb hnear

end Yau.Target

end OAI

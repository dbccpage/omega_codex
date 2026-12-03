import mathematical_physics.transonic.profile.GlobalRadialProfile
import mathematical_physics.transonic.exterior.CoverAll
import mathematical_physics.transonic.shooting.MatchedExistence

namespace OAI

section
noncomputable section
namespace SepticProfile.SonicShooting

/-- Existence of a global smooth relativistic transonic profile at `ell = 5/3`. -/
theorem exists_global_source_profile : RelativisticProfileExists := by
  obtain ⟨M⟩ := exists_matched_pair
  obtain ⟨B⟩ := M.exists_exteriorBranch
    (ExteriorCertificates.actual_germ_window M.sonic.germ M.parameter)
  obtain ⟨T⟩ := B.exists_tail
  exact T.relativistic_profile

end SepticProfile.SonicShooting

end
end

end OAI

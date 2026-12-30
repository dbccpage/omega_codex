import Gln.Reciprocity.FontaineMazur.Local.Parameters.Conductor
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.GaloisAwayFromEll

namespace FontaineMazurTheory.Local.Parameters

theorem matchAwayFromEll [Inputs.EllipticCurves] : MatchAwayFromEll := by
  intro Ω _ _ _ 𝔔 𝒮 ℓ _ σ system all r w ρ h P mem almost
  have := IsAlgClosure.isAlgClosed ℚ (K := Ω)
  have complete := system.isComplete all
  obtain ⟨bad, ar⟩ := h.isArithmetic
  exact ⟨fun _ => complete.matchesAt h.continuous ar ⟨AddSubmonoid.subset_closure mem, almost⟩,
    complete.isAlgebraic (fun _ _ members => complete.logConductor members) h mem almost⟩

end FontaineMazurTheory.Local.Parameters

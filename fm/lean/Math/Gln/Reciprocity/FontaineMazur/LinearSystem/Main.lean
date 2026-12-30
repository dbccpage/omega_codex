import Gln.Reciprocity.FontaineMazur.LinearSystem.Maps
import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.Main
import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.Main
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Main
import Gln.Reciprocity.FontaineMazur.LinearSystem.LowenheimSkolem
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Main

open Filter Topology MetricLattice

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M N : System Λ}

theorem exists_ground (small : M.IsSmall) (neutral : M.IsNeutral) (dims : M.DimsMultiply)
    (vols : M.VolumesMultiplicative) (meet : M.TwistsMeet) : ∃ (G : Ground Λ) (_ : G.Perms), Nonempty (M.FiniteDegreeReading G) := by
  obtain ⟨M₁, dims₁, mul₁, ⟨φ₁⟩⟩ := exists_isMultiplicative neutral dims vols
  obtain ⟨M₂, dims₂, mul₂, const, ⟨φ₂⟩⟩ := exists_hasConstants dims₁ mul₁
  obtain ⟨M₃, perfect₃, ⟨φ₃⟩⟩ := exists_isPerfect dims₂ mul₂
  obtain ⟨N, small, perfect, const, ⟨φ⟩⟩ := exists_isSmall small ((φ₁.trans φ₂).trans φ₃) perfect₃ (φ₃.hasConstants const)
  obtain ⟨G, perms, ⟨R⟩⟩ := perfect.exists_ground small const (φ.twistsMeet meet)
  exact ⟨G, perms, ⟨φ.reading R⟩⟩

end FontaineMazurTheory.System

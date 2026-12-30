import Gln.Reciprocity.FontaineMazur.CurvesAndFibres
import Gln.Reciprocity.FontaineMazur.Registers.Main
import Gln.Reciprocity.FontaineMazur.Traces.Main

namespace FontaineMazurTheory

theorem uPlus : Traces.UPlus := by
  obtain ⟨C, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨Λ, G, V, ⟨registers⟩, receives⟩ := exists_firstGround
  refine Registers.uPlus_of_hasFibres C fun F _ _ _ γ two bad le => ?_
  obtain ⟨Λ', G', φ, later, -, curves⟩ := receives.exists_backports_hasCurve (fun _ : Unit => F)
    fun _ => (IsAlgClosed.lift (R := ℚ) (S := F) (M := AlgebraicClosure ℚ)).toRingHom
  obtain ⟨Q, curve⟩ := curves ()
  exact ⟨Λ', G', _, _, later.nonempty_registers, fibres curve two bad le⟩

theorem weightZeroImpliesFiniteImage : WeightZeroImpliesFiniteImage := uPlus.weightZeroImpliesFiniteImage

end FontaineMazurTheory

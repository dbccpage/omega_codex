import Gln.Reciprocity.FontaineMazur.Traces.Galois.Main
import Gln.Reciprocity.FontaineMazur.Traces.Poles.Main
import Gln.Reciprocity.FontaineMazur.Traces.Integrality.Main
import Gln.Reciprocity.FontaineMazur.Traces.Growth.Main
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Main

namespace FontaineMazurTheory.Traces

theorem Rep.BoundedConductor.finite_traces {R : Rep} (h : R.BoundedConductor)
    (det : ∀ g, (R.ρ g).det = 1) : ((R.trace · 1) '' {p | R.Good p}).Finite := by
  obtain ⟨E, _, _, ι, integral⟩ := Rep.exists_integralTraces h h.smallTraces
  obtain ⟨G⟩ := integral.nonempty_growth
  exact G.finite_traces det

theorem UPlus.weightZeroImpliesFiniteImage (h : UPlus) : WeightZeroImpliesFiniteImage :=
  Galois.weightZeroImpliesFiniteImage h fun _ => Rep.BoundedConductor.finite_traces

end FontaineMazurTheory.Traces

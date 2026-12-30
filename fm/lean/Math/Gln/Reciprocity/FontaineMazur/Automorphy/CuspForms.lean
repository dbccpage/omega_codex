import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.RankinSelbergBounds
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.MeanSquare
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.SmallSeries
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Main

open NumberField

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} {τ : Place K → Fin n → ℂ}

theorem IsCuspidal.smallPairing (h : IsCuspidal τ) (hτ : IsUnitary τ) (hk : 0 < k) (lt : k < n) {θ : ℝ} (hθ : 0 < θ) :
    SmallPairing τ k θ := by
  simpa using (h.smallNearSeries lt (2 * θ)).smallPairing hτ hk (by positivity)

end FontaineMazurTheory.Automorphy

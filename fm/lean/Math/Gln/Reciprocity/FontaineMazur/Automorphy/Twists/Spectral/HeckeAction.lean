import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.ShintaniProduct
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.LoweringOperator

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n r M : ℕ} {ψ : UnramifiedTraceCharacter E}

def padded (r : ℕ) (b : Place E → Fin n → ℂ) (w : Place E) (i : Fin r) : ℂ := if h : i < n then b w ⟨i, h⟩ else 0

theorem lower_cells (std : ψ.χ = psi E) (odd : ∀ v, ¬IsOver M v → UnitaryLift.Odd (ψ.at v))
    (disc : (discr E).natAbs ∣ M) (hr : n < r) {b : Place E → Fin n → ℂ} (zero : ∀ w, Divides w M → b w = 0) :
    lower b (cells ψ M 0) = cells ψ M (padded r b) := by
  have cs (w : Place E) (hw : ¬Divides w M) (β : Fin r → ℂ) :
      IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) β (Classical.epsilon (IsCasselmanShalika (ψ.loc w) β)) := by
    rw [← Lift.loc_eq_psi std]
    exact isCasselmanShalika_epsilon (odd (orb w) (mt (isOver_iff (atO w)).1 hw)) (atO w) β
  rw [cells_eq odd, cells_eq odd]
  exact Hecke.lower_of_isCasselmanShalika disc hr zero (fun w hw => cs w hw 0) fun w hw => cs w hw (padded r b w)

end FontaineMazurTheory.Automorphy.Twists.Outer

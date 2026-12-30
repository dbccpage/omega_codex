import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.NewtonIdentities

noncomputable section

open MeasureTheory

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K]

def conv (D E : Pt K → ℝ) (y : Pt K) : ℝ := ∫ x, D x * E (x⁻¹ * y)

def Form.trace (Q : Form K) (D : Pt K → ℝ) : ℝ := deg D + wt D - Q D 1

def Form.powerSum (Q : Form K) (D : Pt K → ℝ) (l : ℕ) : ℝ :=
  Q.trace ((conv (conv D (reflect D)))^[l - 1] (conv D (reflect D))) / 2

end FontaineMazurTheory.Cover

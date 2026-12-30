import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.LineAxioms

noncomputable section

open NumberField

namespace FontaineMazurTheory.Formats

variable {F : Type} [Field F] [NumberField F] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F}
  (Φ : Formats G V) {n : ℝ}

theorem exists_line (pos : 0 < n) : ∃ L : Line G.toBundle V n, L.sub = Φ.lineSub n := Format.Orders.exists_line Φ pos

def line (pos : 0 < n) : Line G.toBundle V n := (Φ.exists_line pos).choose

@[simp] theorem line_sub (pos : 0 < n) : (Φ.line pos).sub = Φ.lineSub n := (Φ.exists_line pos).choose_spec

end FontaineMazurTheory.Formats

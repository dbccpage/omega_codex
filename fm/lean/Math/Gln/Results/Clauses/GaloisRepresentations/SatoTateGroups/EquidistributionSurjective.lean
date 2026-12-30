import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ClassFunctionMeans

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace MainClauses.ArithmeticGeometry.Name

theorem s_fill : St_fill := fun F _ _ C K f x h h' => by
  let _ := borel C
  have : BorelSpace C := ⟨rfl⟩
  let _ := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨ν, haar, prob, h⟩ := h
  obtain ⟨μ, haar', prob', h'⟩ := h'
  exact Fill.onto' ν μ f fun q c c' cl => tendsto_nhds_unique (h (fun a => q (f a)) c' fun a b => by rw [map_mul, map_mul, map_inv, cl]) (h' q c cl)

end MainClauses.ArithmeticGeometry.Name

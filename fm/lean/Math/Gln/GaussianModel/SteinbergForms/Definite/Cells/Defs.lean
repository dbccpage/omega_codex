import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.Defs

namespace SteinbergForms.Definite

variable [Datum]

abbrev Facet := Σ S : Fin 2 → Finset (Fin n), LocalSL ⧸ parahoric S

noncomputable instance : SMul LocalSL Facet := inferInstance

def fixedCells (k : ℕ) (x : LocalSL) : Set Facet := {c | c.1 ∈ faces k ∧ x • c = c}

end SteinbergForms.Definite

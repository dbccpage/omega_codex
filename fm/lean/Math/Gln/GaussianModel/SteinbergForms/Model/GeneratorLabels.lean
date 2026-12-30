import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology CM

variable [Datum]

namespace Model

def Plain (h : (Full D)ˣ) : Prop := h ∈ CM.units ∧ ∀ w, ∃ c : ℂ, realMat h.1 w = algebraMap _ _ c

def label (h : (Full D)ˣ) (s : Width) : CM.Label := (dilate (Real.log (s 1) - Real.log (s 0)) * h, Real.log (s 0))

end Model

end SteinbergForms

import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs

noncomputable section

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

def Maass.Sys.rad (X : Sys Ω) (k : SubField Ω) (κ r : ℝ) : ℝ :=
  X.hull k (κ * r ^ 2) / (2 * κ * r) + ∫ x in 0..r, X.hull k (κ * x ^ 2) / (2 * κ * x ^ 2)

namespace SteinbergRankThree.Surface.Var
variable [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

abbrev rad (α : Profile G) (r : ℝ) (X : Sys Ω) : ℝ := X.rad v.const (1 / α.area) r

structure DegLe (X : Sys Ω) (d : ℝ) : Prop where
  «over» : X.Over v.const v.field
  rad_le {T r ε} : T ∈ v.frames → 0 < r → 0 < ε → ∀ᶠ α in thin G, v.rad α r (v.pad T α * X) ≤ T.width + d + ε

end SteinbergRankThree.Surface.Var

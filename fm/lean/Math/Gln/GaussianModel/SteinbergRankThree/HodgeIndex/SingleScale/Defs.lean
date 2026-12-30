import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Defs

namespace SteinbergRankThree.Hodge
open GaussianFoundations Maass

def Polarised.IsTame {Ω : Lin} [Tensor Ω] (V : Polarised Ω) : Prop := ∀ X : Sys Ω, X.Over V.const V.field → ∀ δ > 0, ∃ w, V.Narrow X w δ

end SteinbergRankThree.Hodge

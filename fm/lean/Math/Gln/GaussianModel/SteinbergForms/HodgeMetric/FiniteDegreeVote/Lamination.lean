import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.KernelProducts
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.KernelProductsGenerate

namespace SteinbergForms

open GaussianFoundations Maass

theorem Frames.Generates.generating {Ω : Lin} [Tensor Ω] [Complete Ω] [r : IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}
    (h : S.Generates) : S.Generating := ⟨_, _, _, r, _, _, S, .refl S, fun x _ _ _ _ _ _ _ _ c b _ a d l r => h _ _ _ _ _ _ c b a d l r x⟩

end SteinbergForms

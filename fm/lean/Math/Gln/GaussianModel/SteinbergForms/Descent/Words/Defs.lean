import Gln.GaussianModel.SteinbergForms.Variety.GroundFields

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}

def Variety.Ground.Tame (F : S.Ground) : Prop := ∀ ⦃T T' ψ⦄, T ∈ F.frames → T' ∈ F.frames → Disjoint T.sites T'.sites → S.Fits T ψ → S.Fits T' ψ →
  ∀ C : Class Ω, C.Closed → (∀ X : Ω.Sub Unit, F.const X → On T.sites X ∨ On T'.sites X → C X) → C (T.D T' ψ)

end SteinbergForms

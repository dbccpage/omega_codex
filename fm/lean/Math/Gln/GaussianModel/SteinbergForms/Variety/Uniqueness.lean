import Gln.GaussianModel.SteinbergForms.Variety.Dense
import Gln.GaussianModel.SteinbergForms.Variety.Similarity

namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']

class UniqueFrames (S : Variety Ω G P) : Prop where
  nearIso {N : Lin} [Tensor N] [Complete N] [IsRich N] {Q : Type} [MulAction G Q] {S' : Variety N G Q} : S'.Like S → ∀ (v : S'.Var) [v.Pointed],
    ∀ T ∈ v.frames, ∀ T' ∈ v.frames, T.width = T'.width → ∀ {I : Type} [Finite I] (ψ : I → Cell G), (∀ i, S'.Fits T (ψ i)) → ∀ ε > 0,
      NearIso v.const ε T.space (fun i => T.K v.pt (ψ i)) T'.space fun i => T'.K v.pt (ψ i)

theorem Like.uniqueFrames {S : Variety Ω G P} {S' : Variety Ω' G P'} (h : S'.Like S) [u : S.UniqueFrames] : S'.UniqueFrames :=
  ⟨fun l => u.nearIso (l.trans h)⟩

end SteinbergForms.Variety

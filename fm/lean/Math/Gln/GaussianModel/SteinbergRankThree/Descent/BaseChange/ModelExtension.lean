import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import Gln.GaussianModel.SteinbergRankThree.Frames.BaseChange

noncomputable section

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass Descent

variable [Datum] {Z Z' : Flow} {K K' : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Complete K'] [IsRich K'] {W : Weil Z} {W' : Weil Z'}
  {σ : Action Z K} {σ' : Action Z' K'} {ι : Type} [Finite ι]

namespace Extends

variable {𝓜 : Model W σ} {𝓜' : Model W' σ'} {j : SitedFieldEmbedding K K'} {f : Z' →ₜ* Z} (e : 𝓜.Extends 𝓜' j f)

abbrev toOver : 𝓜.base.Over := ⟨𝓜'.base, j, e.ground, e.emb_const, e.ground_frames, e.bound_eq, e.nhd_eq⟩

theorem fn_incl (X : 𝓜.Fn.Sub ι) : e.toOver.incl.fn.emb X = e.emb X :=
  PartialFieldEmb.ext_adjoin e.toOver.incl.fn.emb (e.emb.toPartialFieldEmb _)
    (fun _ c => by obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact (e.toOver.incl.fn_const X).trans (e.emb_const X).symm)
    (fun ⟨⟨_, m⟩, ψ⟩ => (e.toOver.incl.fn_K m ψ).trans (e.emb_K (𝓜.v.subset m) ψ).symm) (𝓜.field_eq.ge trivial)

end Extends

theorem exists_over (𝓜 : Model W σ) (j : SitedFieldEmbedding K K') (f : Z' →ₜ* Z) (onto pos) (σ' : Action Z' K')
    (h : ∀ {ι : Type} [Finite ι] (z) (X : K.Sub ι), σ' z (j X) = j (σ (f z) X)) :
    ∃ (𝓜' : Model (W.comap f onto pos) σ') (e : 𝓜.Extends 𝓜' j f), e.toOver.toBase = 𝓜'.base ∧ e.toOver.base = j :=
  have ⟨𝓜', ⟨e⟩⟩ := 𝓜.exists_extends j f onto pos σ' h
  ⟨𝓜', e, rfl, rfl⟩

end SteinbergRankThree.Model

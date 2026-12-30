import Gln.GaussianModel.SteinbergRankThree.Frames.Model
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
noncomputable section
namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z Z' : Flow} {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {W : Weil Z} {W' : Weil Z'} {σ : Action Z K}
  {σ' : Action Z' K'} {ι : Type} [Finite ι]

structure Extends (𝓜 : Model W σ) (𝓜' : Model W' σ') (j : SitedFieldEmbedding K K') (f : Z' →ₜ* Z) extends 𝓜.S.Ext 𝓜'.S where
  frames_eq : 𝓜'.S.frames = frame '' 𝓜.S.frames
  bijective : Function.Bijective pt
  pt_generic : pt 𝓜.v.pt = 𝓜'.v.pt
  pt_cm (y) : pt (𝓜.cm y) = 𝓜'.cm y
  emb_const {ι : Type} [Finite ι] (X : K.Sub ι) : emb (𝓜.const X) = 𝓜'.const (j X)
  emb_act {φ : W.pairs} {φ' : W'.pairs} : φ.1 = (f φ'.1.1, φ'.1.2) → ∀ {ι : Type} [Finite ι] (X : 𝓜.Fn.Sub ι), emb (𝓜.act φ X) = 𝓜'.act φ' (emb X)

namespace Extends
variable {𝓜 : Model W σ} {𝓜' : Model W' σ'} {j : SitedFieldEmbedding K K'} {f : Z' →ₜ* Z} (e : 𝓜.Extends 𝓜' j f) {T : Frame 𝓜.Fn 𝔾 𝓜.P}

def ground : 𝓜.v.toGround.Hom 𝓜'.v.toGround :=
  { e.toHom 𝓜.v.toGround with
    const c := by obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact 𝓜'.const_eq.ge ⟨_, trivial, (e.emb_const X).symm⟩
    mem m := 𝓜'.frames_eq.ge (e.mem (𝓜.v.subset m)) }

@[simp] theorem ground_emb (X : 𝓜.Fn.Sub ι) : e.ground.emb X = e.emb X := rfl
@[simp] theorem ground_frame : e.ground.frame = e.frame := rfl

theorem ground_frames : 𝓜'.v.frames = e.ground.frame '' 𝓜.v.frames := by rw [𝓜'.frames_eq, 𝓜.frames_eq, e.frames_eq]; rfl

theorem emb_K (m : T ∈ 𝓜.S.frames) (ψ) : e.emb (T.K 𝓜.v.pt ψ) = (e.frame T).K 𝓜'.v.pt ψ := by rw [← e.pt_generic, e.K_eq m]

theorem emb_cm (m : T ∈ 𝓜.S.frames) (y ψ) : e.emb (T.K (𝓜.cm y) ψ) = (e.frame T).K (𝓜'.cm y) ψ := by rw [← e.pt_cm, e.K_eq m]

end Extends
end SteinbergRankThree.Model

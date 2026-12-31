import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Shimura.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K]

@[simps scale aut] def scaling (φ : Z × Addrˣ) : Scaling 𝔾 := ⟨Z.exp φ.1, Gt.conj φ.2⁻¹, Real.exp_pos _, Gt.measurePreserving_conj _⟩

structure Functions (W : Weil Z) (σ : Action Z K) where
  Fn : Lin
  [tensor : Tensor Fn]
  [complete : Complete Fn]
  [rich : IsRich Fn]
  const : SitedFieldEmbedding K Fn
  swaps : const.range.Swaps ⊤
  act : Action W.pairs Fn
  act_const {ι : Type} [Finite ι] (φ) (X : K.Sub ι) : act φ (const X) = const (σ φ.1.1 X)

attribute [instance] Functions.tensor Functions.complete Functions.rich

structure Model (W : Weil Z) (σ : Action Z K) extends Functions W σ where
  P : Type
  [action : MulAction 𝔾 P]
  S : Surface Fn 𝔾 P
  v : S.Var
  const_eq : v.const = const.range
  frames_eq : v.frames = S.frames
  field_eq : v.field = ⊤
  act_translate {g : 𝔾} {φ : W.pairs} : φ.1 = (1, g.1) → ∀ {ι : Type} [Finite ι] (X : Fn.Sub ι), act φ X = v.act g X
  sym (φ : W.pairs) : v.toGround.Hom v.toGround (scaling φ.1)
  sym_emb {ι : Type} [Finite ι] (φ) {X : Fn.Sub ι} : v.const X → (sym φ).emb X = act φ X
  act_K {T} (φ) : T ∈ S.frames → ∀ ψ, act φ (T.K v.pt ψ) = ((sym φ).frame T).K v.pt ((scaling φ.1).app ψ)
  cm : CMPoint →[𝔾] P
  rational (y) : v.Rational (cm y)
  dense_G (y : CMPoint) : ∃ᶠ x in S.generic, ∃ g : G, x = (G.toGt g : 𝔾) • cm y
  act_cm {T y y'} (φ : W.pairs) : T ∈ S.frames → W.Moves φ y y' → ∀ ψ,
    act φ (T.K (cm y) ψ) = ((sym φ).frame T).K (cm y') ((scaling φ.1).app ψ)

attribute [instance] Model.action

theorem Model.dense {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) (y : CMPoint) : ∃ᶠ x in 𝓜.S.generic, ∃ g : 𝔾, x = g • 𝓜.cm y :=
  (𝓜.dense_G y).mono fun _ ⟨_, e⟩ => ⟨_, e⟩

end SteinbergRankThree

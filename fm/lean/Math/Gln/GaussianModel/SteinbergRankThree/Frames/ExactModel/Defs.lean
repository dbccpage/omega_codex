import Gln.GaussianModel.SteinbergRankThree.Frames.Model
import Gln.GaussianModel.SteinbergRankThree.Surface.NearlyRational
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Grids
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable [Datum] {Z : Flow} {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {W : Weil Z} {σ : Action Z K}
  {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P}

structure NearModel (W : Weil Z) (σ : Action Z K) (v : S.Var) extends v.RationalField W.pairs where
  emb : SitedFieldEmbedding K Ω
  const_eq : const = emb.range
  act_emb {ι : Type} [Finite ι] (φ) (X : K.Sub ι) : act φ (emb X) = emb (σ φ.1.1 X)
  scaling_eq (φ) : scaling φ = SteinbergRankThree.scaling φ.1
  act_translate {g : 𝔾} {φ : W.pairs} : φ.1 = (1, g.1) → ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, field X → act φ X = v.act g X
  near : toRationalField.NearFrames
  cm : CMPoint →[𝔾] P
  separates {y : CMPoint} {g : 𝔾} : g • y ≠ y → ∀ T ∈ S.frames, ∀ᶠ α in thin 𝔾, T.K (cm y) α ⊔ T.K (cm (g • y)) α = T.space
  grids : S.HasGrids cm
  dense_G (y : CMPoint) : ∃ᶠ x in S.generic, ∃ g : G, x = (G.toGt g : 𝔾) • cm y
  moves {y y'} (φ : W.pairs) : W.Moves φ y y' → toRationalField.Moves φ (cm y) (cm y')

structure Model.ComesFrom {v : S.Var} (𝓜 : Model W σ) (N : NearModel W σ v) where
  emb : SitedFieldEmbedding 𝓜.Fn Ω
  range_eq : emb.range = N.field
  emb_const {ι : Type} [Finite ι] (X : K.Sub ι) : emb (𝓜.const X) = N.emb X
  emb_act {ι : Type} [Finite ι] (φ) (X : 𝓜.Fn.Sub ι) : emb (𝓜.act φ X) = N.act φ (emb X)
  bound_eq : 𝓜.S.bound = S.bound
  nhd_eq : 𝓜.S.nhd = S.nhd
  hom : 𝓜.v.toGround.Hom S.full.ground
  hom_emb {ι : Type} [Finite ι] {X : 𝓜.Fn.Sub ι} : 𝓜.v.const X → hom.emb X = emb X
  pt : 𝓜.P →[𝔾] P
  pt_generic : pt 𝓜.v.pt = v.pt
  pt_cm (y) : pt (𝓜.cm y) = N.cm y
  emb_K {T} : T ∈ 𝓜.S.frames → ∀ x ψ, emb (T.K x ψ) = (hom.frame T).K (pt x) ψ
  values {T} : T ∈ 𝓜.S.frames → ∀ ψ, v.Values ((hom.frame T).K v.pt ψ) ((hom.frame T).K · ψ)

end SteinbergRankThree

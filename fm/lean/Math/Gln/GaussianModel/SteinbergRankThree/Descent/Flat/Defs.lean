import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Defs

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

namespace Hodge.Family

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (𝓕 : Family V)

def line (Y : Sys Ω) (n : ℕ) : Sys Ω := Y ^ ⌈𝓕.unit n⌉₊

def proj (X : ℕ → Sys Ω) : V.Cl := Classical.epsilon fun ξ => ∀ Y, V.Finite Y → V.cls Y ⬝ ξ = 𝓕.inter (𝓕.line Y) X

end Hodge.Family

namespace Descent.Base

variable {G : HaarGroup} {A : Base G}

def Shorter (B C : Base G) (y : B.SurfaceClass) (D : C.SurfaceClass) : Prop := ∀ (s : Finset G) (c : G → ℝ),
  (∑ g ∈ s, c g • C.act g D) ⬝ (∑ g ∈ s, c g • C.act g D) ≤ (∑ g ∈ s, c g • B.act g y) ⬝ (∑ g ∈ s, c g • B.act g y)

namespace Over

variable (F : A.Over)

abbrev consts : SubField F.Ω := (F.const.comp F.base).range

abbrev fns : SubField F.Ω := F.incl.fn.emb.range

abbrev twisted (𝒰 : Ultrafilter ℕ) (e : ℕ → SitedFieldEmbedding A.k F.k) : A.Over := (A.self.upow 𝒰).map (SitedFieldEmbedding.uprod 𝒰 e)

end Over

structure Twist (F : A.Over) (𝓕 : Family F.V) where
  emb : ℕ → SitedFieldEmbedding A.k F.k
  range_emb (n) : (emb n).range = F.base.range
  frame : ℕ → Frame A.Ω G A.P → Frame A.Ω G A.P
  mem {T} (n) : T ∈ A.v.frames → frame n T ∈ A.v.frames
  width_eq {T} (n) : T ∈ A.v.frames → (frame n T).width = 𝓕.unit n * T.width
  sites_eq {T} (n) : T ∈ A.v.frames → (frame n T).sites = T.sites
  rk_eq {T} (n) : T ∈ A.v.frames → rk (frame n T).space = rk T.space
  terms : PartialFieldEmb (F.twisted 𝓕.𝒰 emb).v.field (FieldUltrapower 𝓕.𝒰 F.Ω)
  terms_const {ι : Type} [Finite ι] (X : ℕ → F.k.Sub ι) : terms ((F.twisted 𝓕.𝒰 emb).const (ulim 𝓕.𝒰 X)) = ulim 𝓕.𝒰 fun n => F.const (X n)
  terms_K {T} (ψ) : T ∈ A.v.frames → terms (((F.twisted 𝓕.𝒰 emb).ground.frame T).K (F.twisted 𝓕.𝒰 emb).v.pt ψ) =
    ulim 𝓕.𝒰 fun n => (F.ground.frame (frame n T)).K F.v.pt (𝓕.unit n • ψ)

abbrev Twist.lim {F : A.Over} {𝓕 : Family F.V} (t : Twist F 𝓕) : A.Over := F.twisted 𝓕.𝒰 t.emb

end Descent.Base

end SteinbergRankThree

import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties
import Gln.GaussianModel.SteinbergForms.Cycles.SheafLimits
import Gln.GaussianModel.SteinbergForms.Variety.Extension
import Gln.GaussianModel.SteinbergForms.Variety.Similarity
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω K K' K'' : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} [Tensor K] [Tensor K']
  [Tensor K''] {α β : Type}

variable (F K) in
@[ext] structure Cyc where
  frame : Frame Ω G P
  cell : Cell G
  rel : K.Sub Unit
  mem : frame ∈ F.frames

@[simps] def Cyc.map (y : Cyc K F) (σ : SitedFieldEmbedding K K') : Cyc K' F := { y with rel := σ y.rel }

@[simps] def Cyc.sym (y : Cyc K F) {τ} (f : F.Hom F τ) (σ : SitedFieldEmbedding K K') : Cyc K' F := ⟨f.frame y.frame, τ.app y.cell, σ y.rel, f.mem y.mem⟩

variable [Complete K] (j : PartialFieldEmb F.const K)

structure Variety.Ground.Over where
  N : Lin
  [tensor : Tensor N]
  [complete : Complete N]
  [rich : IsRich N]
  Q : Type
  [action : MulAction G Q]
  X : Variety N G Q
  ground : X.Ground
  emb : SitedFieldEmbedding K N
  hom : F.Hom ground
  like : X.Like S
  const_eq : ground.const = emb.range
  comm {ι : Type} [Finite ι] {A : Ω.Sub ι} : F.const A → hom.emb A = emb (j A)

namespace Variety.Ground.Over
attribute [instance] tensor complete rich action

instance [IsRich Ω] [IsRich K] : Nonempty (F.Over j) :=
  let ⟨N, _, _, _, Q, _, X, i, v, f, b, n, c, _, s, h⟩ := F.exists_baseChange j
  ⟨⟨N, Q, X, v.toGround, i, f, f.target_like b n s.le, c, h⟩⟩

variable {j} in
@[simps] def sheaf (R : F.Over j) (y : Cyc K F) : Sheaf R.N G R.Q Unit :=
  ⟨⟨fun _ => R.hom.frame y.frame, fun _ _ n => (n rfl).elim⟩, fun _ => y.cell, R.emb y.rel⟩

end Variety.Ground.Over

namespace Cyc

def IsBundle (y : Cyc K F) (v : ℝ) : Prop := ∃ R : F.Over j, (R.sheaf y).IsBundle R.ground v

variable [IsRich Ω] [IsRich K] (e : G → ℝ)

def pair (y z : Cyc K F) : ℝ := let R := Classical.arbitrary (F.Over j); ((R.sheaf y).box (R.sheaf z)).pair R.X (.refl _) fun _ => e

def gram (y : α → Cyc K F) (z : β → Cyc K F) : Matrix α β ℝ := .of fun a b => pair j e (y a) (z b)

def RankLe (r : ℕ) : Prop := ∀ (y z : Fin (r + 1) → Cyc K F) v, (∀ a, (y a).IsBundle j v) → (∀ a, (z a).IsBundle j v) → (gram j e y z).det = 0

def FlatRankLe (r : ℕ) : Prop := ∀ ⦃N : Lin⦄ [Tensor N] [Complete N] [IsRich N] ⦃i : SitedFieldEmbedding K N⦄, Nullstellensatz.FlatExt i → RankLe (i.compPartialFieldEmb j) e r

end Cyc
end SteinbergForms

import Gln.GaussianModel.RankTwo.TameSystems.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] (V : Variety Ω (Fin 2)) (V' : Variety Ω' (Fin 2))

def _root_.Maass.Variety.Subsheaf : Class Ω where
  Mem Y := V.field Y ∧ ∀ i, Bdl ((V.height i).emb Y)
  top := ⟨V.field.top, fun i => by simp⟩
  inf x y := ⟨V.field.inf x.1 y.1, fun i => by rw [PHom.map_inf _ x.1 y.1]; exact Class.inf _ (x.2 i) (y.2 i)⟩
  map x := ⟨V.field.map x.1, fun i => by rw [PHom.map_map _ _ x.1]; exact Class.map _ (x.2 i)⟩
  comap x := ⟨V.field.comap x.1, fun i => by rw [PHom.map_comap _ _ x.1]; exact Class.comap _ (x.2 i)⟩

structure Change extends PartialFieldEmb V.field Ω' where
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : V.const X → V'.const (toPartialFieldEmb X)
  field {ι : Type} [Finite ι] {X : Ω.Sub ι} : V.field X → V'.field (toPartialFieldEmb X)
  generate {F : SubField Ω'} : V'.const ≤ F → (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), V.field X → F (toPartialFieldEmb X)) → V'.field ≤ F
  rawHull {ι : Type} [Finite ι] {N A : Ω.Sub ι} {Λ : ℝ} : V.const N → V.field A → 0 ≤ Λ →
    rawHull V'.const Λ (toPartialFieldEmb N) (toPartialFieldEmb A) = rawHull V.const Λ N A
  bdl {ι : Type} [Finite ι] {X : Ω.Sub ι} (i) : V.field X → (Bdl ((V'.height i).emb (toPartialFieldEmb X)) ↔ Bdl ((V.height i).emb X))
  ht {ι : Type} [Finite ι] {X : Ω.Sub ι} (i) : V.field X → Bdl ((V.height i).emb X) → ht ((V'.height i).emb (toPartialFieldEmb X)) = ht ((V.height i).emb X)
  skew {X : Ω.Sub Unit} {u v : ℝ} (i) : V.field X → 0 < u → 0 < v → skewHt u v ((V'.height i).emb (toPartialFieldEmb X)) = skewHt u v ((V.height i).emb X)

variable {V V'}

instance : CoeFun (Change V V') fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω'.Sub ι := ⟨fun e => @PHom.toFun _ _ _ e.toPHom⟩

abbrev Change.sys (e : Change V V') (X : Sys Ω) : Sys Ω' := X.map e.toPPoint

end

variable (k : Lin) {k' : Lin} [Tensor k] [Tensor k']

abbrev Fun : Lin := FieldUltrapower (hyperfilter ℕ) k

abbrev Fun.const : SitedFieldEmbedding k (Fun k) := udiag _ k

variable {k} in
abbrev Fun.map (σ : SitedFieldEmbedding k k') : SitedFieldEmbedding (Fun k) (Fun k') := σ.upow _

variable {k} in
abbrev Fun.point (x : Point k k') : Point (Fun k) (Fun k') := x.upow _

variable {k} in
abbrev Fun.sys (x : Point k k') (X : Sys (Fun k)) : Sys (Fun k') := X.map ((Fun.point x).toPPoint ⊤)

variable [Complete k] [Complete k']

structure Surf where
  V : Variety (Fun k) (Fin 2)
  const_eq : V.const = (Fun.const k).range
  dense {ι : Type} [Finite ι] {Y : (Fun k).Sub ι} : V.field Y → Y ∈ closure {X | V.Subsheaf X}

namespace Surf
variable {k} (S : Surf k)

def Fixed (X : Sys (Fun k)) : Prop := S.V.family.Rational fun _ => X

def IsChange (S' : Surf k') (σ : SitedFieldEmbedding k k') : Prop := ∃ e : Change S.V S'.V, e.toPartialFieldEmb = (Fun.map σ).toPartialFieldEmb _

end Surf
end RankTwoForms

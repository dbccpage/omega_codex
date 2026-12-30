import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.GenericSurface.Basic
import Gln.GaussianModel.RankTwo.BaseChange.Values.IndependentPoints

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass

structure Multi where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  S : ℕ → Surf k

attribute [instance] Multi.tensor Multi.complete Multi.rich

abbrev MultiSurfaceFunctions (n : ℕ) (k : Lin) [Tensor k] : Lin := FieldUltrapower (Fun.tuples n) k

abbrev MultiSurfaceFunctions.const (n : ℕ) (k : Lin) [Tensor k] : SitedFieldEmbedding k (MultiSurfaceFunctions n k) := udiag _ k

abbrev MultiSurfaceFunctions.map (n : ℕ) {k k' : Lin} [Tensor k] [Tensor k'] (σ : SitedFieldEmbedding k k') : SitedFieldEmbedding (MultiSurfaceFunctions n k) (MultiSurfaceFunctions n k') := σ.upow _

namespace Multi
variable (A B : Multi) {C : Multi} {k : Lin} [Tensor k] [Complete k] [IsRich k] {I : Type}

abbrev ground (j : ℕ) : Ground := ⟨A.k, A.S j⟩

@[ext] structure Hom where
  emb : SitedFieldEmbedding A.k B.k
  change (j) : (A.S j).IsChange (B.S j) emb

abbrev map (f : SitedFieldEmbedding A.k k) : Multi := ⟨k, fun j => (A.S j).map f⟩

@[simps] def toMap (f : SitedFieldEmbedding A.k k) : A.Hom (A.map f) := ⟨f, fun j => (A.S j).isChange f⟩

abbrev upow (𝒰 : Ultrafilter I) : Multi := A.map (udiag 𝒰 A.k)

abbrev diag (𝒰 : Ultrafilter I) : A.Hom (A.upow 𝒰) := A.toMap _

@[simps] def id : A.Hom A := ⟨.id _, fun _ => .refl _⟩

namespace Hom
variable {A B}

@[simps] def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C := ⟨g.emb.comp f.emb, fun j => (f.change j).trans (g.change j)⟩

@[simps] def ground (f : A.Hom B) (j) : (A.ground j).Hom (B.ground j) := ⟨f.emb, f.change j⟩

abbrev cl (f : A.Hom B) (j) : (A.S j).SystemClass₂ →L[ℝ] (B.S j).SystemClass₂ := (f.change j).cl

abbrev sys (f : A.Hom B) {n} (X : Sys (MultiSurfaceFunctions n A.k)) : Sys (MultiSurfaceFunctions n B.k) := (MultiSurfaceFunctions.map n f.emb).sysMap X

@[simps] def upow (f : A.Hom B) (𝒰 : Ultrafilter I) : (A.upow 𝒰).Hom (B.upow 𝒰) := ⟨f.emb.upow 𝒰, fun j => ((f.ground j).upow 𝒰).change⟩

end Hom

def field (n : ℕ) : SubField (MultiSurfaceFunctions n A.k) := (MultiSurfaceFunctions.const n A.k).range ⊔ ⨆ j : Fin n, (A.S j).V.field.image (Fun.value A.k j)

end Multi
end RankTwoForms.Hybrid

import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.GenericSurface.OverGroundField

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

structure Coeff where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  f : SitedFieldEmbedding S.const.lin k

attribute [instance] Coeff.tensor Coeff.complete Coeff.rich

namespace Coeff
variable {S} (A B : Coeff S) {C D : Coeff S} {ι : Type} [Finite ι]

abbrev surf : Surf A.k := S.surf.map A.f
abbrev ground : Ground := ⟨A.k, A.surf⟩

@[ext] structure Spec where
  point : Galois.Point A.k B.k
  comm : point.comp A.f.toPoint = B.f.toPoint

@[ext] structure Hom where
  emb : SitedFieldEmbedding A.k B.k
  comm : emb.comp A.f = B.f

@[simps] def id : A.Hom A := ⟨.id _, rfl⟩

variable {A B}

@[simps] def Spec.comp (y : B.Spec C) (x : A.Spec B) : A.Spec C := ⟨y.point.comp x.point, by rw [← y.comm, ← x.comm]; rfl⟩

theorem Spec.comp_assoc (z : C.Spec D) (y : B.Spec C) (x : A.Spec B) : (z.comp y).comp x = z.comp (y.comp x) := rfl

namespace Hom

@[simps] def comp (τ : B.Hom C) (σ : A.Hom B) : A.Hom C := ⟨τ.emb.comp σ.emb, by rw [← τ.comm, ← σ.comm]; rfl⟩
@[simps] def spec (σ : A.Hom B) : A.Spec B := ⟨σ.emb.toPoint, by rw [← σ.comm]; rfl⟩
@[simps] def ground (σ : A.Hom B) : A.ground.Hom B.ground := ⟨σ.emb, S.surf.along σ.emb σ.comm⟩
abbrev prim (σ : A.Hom B) : A.surf.Prim →ₗᵢ[ℝ] B.surf.Prim := σ.ground.prim
abbrev cl (σ : A.Hom B) : A.surf.SystemClass₂ →L[ℝ] B.surf.SystemClass₂ := σ.ground.cl

theorem spec_comp (τ : B.Hom C) (σ : A.Hom B) : (τ.comp σ).spec = τ.spec.comp σ.spec := rfl
theorem prim_comp (τ : B.Hom C) (σ : A.Hom B) (X) : (τ.comp σ).prim X = τ.prim (σ.prim X) := Ground.Hom.prim_comp τ.ground σ.ground X
theorem cl_comp (τ : B.Hom C) (σ : A.Hom B) (X) : (τ.comp σ).cl X = τ.cl (σ.cl X) := Ground.Hom.cl_comp τ.ground σ.ground X

end Hom
end Coeff
end RankTwoForms.Descent

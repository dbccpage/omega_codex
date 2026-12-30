import Gln.GaussianModel.RankTwo.BaseChange.Functoriality

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass

structure Ground where
  k : Lin
  [tensor : Tensor k]
  [complete : Complete k]
  [rich : IsRich k]
  S : Surf k

attribute [instance] Ground.tensor Ground.complete Ground.rich

namespace Ground
variable (A B : Ground) {C : Ground} {k : Lin} [Tensor k] [Complete k] [IsRich k] {I : Type}

@[ext] structure Hom where
  emb : SitedFieldEmbedding A.k B.k
  change : A.S.IsChange B.S emb

abbrev map (f : SitedFieldEmbedding A.k k) : Ground := ⟨k, A.S.map f⟩

@[simps] def toMap (f : SitedFieldEmbedding A.k k) : A.Hom (A.map f) := ⟨f, A.S.isChange f⟩

abbrev upow (𝒰 : Ultrafilter I) : Ground := A.map (udiag 𝒰 A.k)

abbrev diag (𝒰 : Ultrafilter I) : A.Hom (A.upow 𝒰) := A.toMap _

@[simps] def id : A.Hom A := ⟨.id _, .refl _⟩

namespace Hom
variable {A B}

@[simps] def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C := ⟨g.emb.comp f.emb, f.change.trans g.change⟩

abbrev prim (f : A.Hom B) : A.S.Prim →ₗᵢ[ℝ] B.S.Prim := f.change.prim

abbrev cl (f : A.Hom B) : A.S.SystemClass₂ →L[ℝ] B.S.SystemClass₂ := f.change.cl

@[simp] theorem prim_comp (g : B.Hom C) (f : A.Hom B) (D) : (g.comp f).prim D = g.prim (f.prim D) := (f.change.prim_prim _ _ rfl D).symm

@[simp] theorem cl_comp (g : B.Hom C) (f : A.Hom B) (α) : (g.comp f).cl α = g.cl (f.cl α) := Prod.ext rfl (prim_comp ..)

@[simps] def upow (f : A.Hom B) (𝒰 : Ultrafilter I) : (A.upow 𝒰).Hom (B.upow 𝒰) :=
  ⟨f.emb.upow 𝒰, (A.diag 𝒰).change.cancel ((B.diag 𝒰).comp f).change (by simp)⟩

end Hom
end Ground
end RankTwoForms

import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.GaloisClasses
import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Defs

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Arithmetic ArithmeticSynthesis Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I : Type} (𝒰 : Ultrafilter I) {A B M : I → Coeff S}

abbrev uprod (A : I → Coeff S) : Coeff S := ⟨FieldUltraproduct 𝒰 fun i => (A i).k, .ulim 𝒰 fun i => (A i).f⟩

@[simps] def umap (f : ∀ i, (A i).Hom (B i)) : (uprod 𝒰 A).Hom (uprod 𝒰 B) := ⟨.uprod 𝒰 fun i => (f i).emb, SitedFieldEmbedding.ext fun _ _ _ => by simp⟩

theorem ultraproductMap_comp (g : ∀ i, (B i).Hom (M i)) (f : ∀ i, (A i).Hom (B i)) : (umap 𝒰 g).comp (umap 𝒰 f) = umap 𝒰 fun i => (g i).comp (f i) :=
  Coeff.Hom.ext (by simp [SitedFieldEmbedding.uprod_comp])

class Terms : Prop where
  out {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] :
    ∃ t : ∀ A : I → Coeff S, (uprod 𝒰 A).surf.Prim → ∀ i, (A i).surf.Prim, (∀ A V i, ‖t A V i‖ ≤ ‖V‖) ∧
      ∀ {A B M : I → Coeff S} (f : ∀ i, (A i).Hom (M i)) (g : ∀ i, (B i).Hom (M i)) (V W),
        Tendsto (fun i => ⟪(f i).prim (t A V i), (g i).prim (t B W i)⟫) 𝒰 (𝓝 ⟪(umap 𝒰 f).prim V, (umap 𝒰 g).prim W⟫)

variable (S) in
structure Fields where
  (K F C M : Coeff S)
  e : K.Hom F
  i : K.Hom C
  j : F.Hom M
  τ : C.Hom M
  comm : τ.comp i = j.comp e
  gal : IsGal j
  closed : IsClosure (⊤ : SubField C.k) ⊤

structure Fields.Place (T : Fields S) where
  (N A : Coeff S)
  ν : T.K.Hom N
  near : N.Hom A
  far : T.M.Hom A
  comm : near.comp ν = (far.comp T.j).comp T.e
  averaged : Dense {X | Algebraicity₂.Averaged T.e.emb (far.comp T.j).emb (near.emb X)}

class Algebraic : Prop where
  out {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] {T : I → Fields S}
    (P : ∀ i, (T i).Place) {η} : S.HasMass → Strong (uprod 𝒰 fun i => (T i).K).k →
    (∀ n, Nonempty (IndependentCopies (umap 𝒰 fun i => (T i).j.comp (T i).e).emb n)) → IsTrue η →
      ∃ v, ∀ W, ⟪(umap 𝒰 fun i => (P i).far).prim W, (umap 𝒰 fun i => (P i).near).prim η⟫ = ⟪W, (umap 𝒰 fun i => (T i).τ).prim v⟫

class Independence : Prop where
  out {L K F : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor K] [Complete K] [Tensor F] [Complete F] {Θ : Integers.Theta L} (C : Closure Θ)
    {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (e : SitedFieldEmbedding K F) (u : SitedFieldEmbedding F (FieldUltrapower 𝒰 L)) (n) :
    (Integers.constants L).upow 𝒰 ≤ (u.comp e).range → u.range ≤ C.field.upow 𝒰 → Nonempty (IndependentCopies e n)

end RankTwoForms.Hybrid.EigenvalueCorrelation

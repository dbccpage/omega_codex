import Gln.GaussianModel.RankTwo.Algebraicity.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Matrices

noncomputable section
namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois Maass Surf
open GaussianFoundations.Nullstellensatz (MatrixExtension)
open scoped RealInnerProductSpace

variable {K F : Ground} {e : K.Hom F} {I : Type}

def Residue.BlindNearClassesOrthogonal (Q : Residue e) (Δ : F.S.Prim) : Prop := ∀ V, ⟪Q.near.prim V, Q.far.prim Δ⟫ = 0

theorem Residue.comm_apply (Q : Residue e) {ι : Type} [Finite ι] (X : K.k.Sub ι) : Q.near.emb (Q.base.emb X) = Q.far.emb (e.emb X) :=
  congrArg (·.emb X) Q.comm

abbrev Residue.uprod (𝒰 : Ultrafilter I) (Q : I → Residue e) : Residue e :=
  haveI comm : (SitedFieldEmbedding.uprod 𝒰 fun i => (Q i).near.emb).comp (.ulim 𝒰 fun i => (Q i).base.emb) = (SitedFieldEmbedding.ulim 𝒰 fun i => (Q i).far.emb).comp e.emb :=
    SitedFieldEmbedding.ext fun _ _ X => by simp [Residue.comm_apply]
  ⟨K.map (.ulim 𝒰 fun i => (Q i).base.emb), F.map (.ulim 𝒰 fun i => (Q i).far.emb), K.toMap _,
    ⟨.uprod 𝒰 fun i => (Q i).near.emb, (K.toMap _).change.cancel ((F.toMap _).comp e).change comm⟩, F.toMap _, Ground.Hom.ext comm⟩

class BlindUltrapowerModulePoints : Prop where
  out {C M N : Ground} (τ : C.Hom M) (b : C.Hom N) {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (A : SitedFieldEmbedding N.k (MatrixExtension (FieldUltrapower 𝒰 C.k)))
    {D E} (X : N.k.Sub Unit) (Z : M.k.Sub Unit) {θ : ℝ} : IsClosure (⊤ : SubField C.k) ⊤ → IsTrue D → (∀ V, ⟪τ.prim V, D - τ.prim E⟫ = 0) →
    A.comp b.emb = (MatrixExtension.scalar _).comp (udiag 𝒰 C.k) → θ < rk (MatrixExtension.map (τ.emb.upow 𝒰) (A X) ⊓ MatrixExtension.scalar _ (udiag 𝒰 M.k Z)) →
      ∃ Ω near far comm, Residue.BlindNearClassesOrthogonal (e := τ) ⟨N, Ω, b, near, far, comm⟩ (D - τ.prim E) ∧ θ ≤ rk (near.emb X ⊓ far.emb Z)

end RankTwoForms.Algebraicity₂

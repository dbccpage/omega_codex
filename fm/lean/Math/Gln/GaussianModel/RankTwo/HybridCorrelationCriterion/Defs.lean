import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.DirectSums
import Gln.GaussianModel.RankTwo.Multipliers.CentresAndBalls
import Gln.GaussianModel.MaassForms.HardSubspace.Defs

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂
open scoped RealInnerProductSpace

def Strong (k : Lin) [Tensor k] : Prop := ∀ n, ∃ 𝓗 : HardSubspace₂.HardSubspace k 2, n ≤ 𝓗.b ∧ 𝓗.L ≤ 𝓗.b ^ 4

structure IndependentCopies {K F : Lin} [Tensor K] [Tensor F] (e : SitedFieldEmbedding K F) (n : ℕ) where
  (A₀ A : Lin)
  [tensor₀ : Tensor A₀]
  [complete₀ : Complete A₀]
  [isRich_base₂ : IsRich A₀]
  [tensor : Tensor A]
  [complete : Complete A]
  [rich : IsRich A]
  base : SitedFieldEmbedding A₀ A
  low : ℕ → SitedFieldEmbedding K A₀
  high : ℕ → SitedFieldEmbedding F A
  comm (j) : base.comp (low j) = (high j).comp e
  view : ∀ j < n, ∃ (I : Type) (𝒰 : Ultrafilter I) (σ₀ : SitedFieldEmbedding A₀ (FieldUltrapower 𝒰 K)) (σ : SitedFieldEmbedding A (FieldUltrapower 𝒰 F)),
    σ.comp base = (e.upow 𝒰).comp σ₀ ∧ σ.comp (high j) = udiag 𝒰 F ∧ ∀ i < n, i ≠ j → ∃ τ, σ.comp (high i) = (e.upow 𝒰).comp τ

variable {K F : Ground}

def BlindDegeneratedByFlags {e : K.Hom F} (Q : Residue e) (Δ : F.S.Prim) : Prop :=
  ∃ Q' : Residue e, Q'.BlindNearClassesOrthogonal Δ ∧ ∀ Y, Q.near.emb.range Y → ∃ x, DeFinettiTheory.Single Q.far.emb Q'.far.emb Q'.near.emb.range Y x

class Orthogonal : Prop where
  out {K F : Ground} (_ : Origin K) {e : K.Hom F} {Δ} (Q : Residue e) : Strong K.k → (∀ n, Nonempty (IndependentCopies e.emb n)) →
    IsTrue Δ → BlindDegeneratedByFlags Q Δ → ∀ V, ⟪Q.near.prim V, Q.far.prim Δ⟫ = 0

class Projections : Prop where
  out {K F : Ground} (e : K.Hom F) {a D E} : (∀ V, ⟪e.prim V, D - e.prim E⟫ = 0) → Nef (a, D) → Nef (a, E)

end RankTwoForms.Hybrid

import Gln.GaussianModel.RankTwo.BaseChange.Main
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid

def _root_.RankTwoForms.Surf.SlopeBound {k : Lin} [Tensor k] [Complete k] (S : Surf k) (α : S.SystemClass₂) (A B : (Fun k).Sub Unit) (μ : ℝ) : Prop :=
  ∀ ⦃Y⦄, S.V.Subsheaf Y → A ≤ Y → Y ≤ B → dot α (S.chern A) - dot α (S.chern Y) ≤ μ * (rk Y - rk A)

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

def Safe (α : F.S.SystemClass₂) : Prop := ∀ ⦃A B : (Fun K.k).Sub Unit⦄ ⦃μ⦄, K.S.V.Subsheaf A → K.S.V.Subsheaf B → A ≤ B → K.S.SlopeBound (1, 0) A B μ →
  F.S.SlopeBound α (Fun.map e.emb A) (Fun.map e.emb B) μ

structure IsShadowStep (Y : (Fun F.k).Sub Unit) (s : ℝ) (A : (Fun K.k).Sub Unit) : Prop where
  field : K.S.V.field A
  le ⦃Z⦄ : K.S.V.field Z → rk (Y ⊓ Fun.map e.emb Z) - s * rk Z ≤ rk (Y ⊓ Fun.map e.emb A) - s * rk A

def Lowering (α : F.S.SystemClass₂) : Prop := ∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg e.emb (.id K.k) R, δ.Rises (.id F.k) e.emb e.emb e.emb ∧
  ∀ Y : (Fun F.k).Sub Unit, F.S.V.Subsheaf Y → On Rᶜ Y →
    K.S.V.Subsheaf (δ.upow _ Y) ∧ dot (1, 0) (K.S.chern (δ.upow _ Y)) ≤ dot α (F.S.chern Y)

end SteinbergRankThree.Descent

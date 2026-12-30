import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.EnsembleInvariants
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.NearlyFlatFamily
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ}
  {R : Type} (H : Type) [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H]
  {ν α : ℕ → Type} [∀ n, Fintype (ν n)] [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)] {V : ∀ n, α n → Sheaf.Twist τ (ν n)}

theorem hasNearlyFlatSheaves_of_ensemble {E : ∀ n, Ensemble (Sheaf.chains K (V n)) ι} {β : ℝ} (F : Forget E β) (β0 : 0 < β) (e : Bool ↪ ι)
    {Free : ∀ (V : Type) [AddCommGroup V] [Module R V], Prop} (free : ∀ (α : Type) [Fintype α], Free (α → H))
    (stage : ∀ n (C : Sheaf.Chain K (V n)) (A : Matrix (ν n) ι ℤ) (P Q : Submodule ℚ ℂ), A.mulVec.Injective → (Q : Set ℂ).Countable → Room τ P Q →
      ∃ S : Stage R H τ (numbers C A) Q, ∀ i, Nonempty (S.Piece P i)) : HasNearlyFlatSheaves R τ Free e :=
  have : Nonempty ι := ⟨e true⟩
  (fades F).hasNearlyFlatSheaves_of_counts β0 e free fun n o P Q => stage n _ _ P Q ((E n).injective o)

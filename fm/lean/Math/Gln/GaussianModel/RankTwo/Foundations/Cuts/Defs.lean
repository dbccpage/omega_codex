import Gln.GaussianModel.RankTwo.Foundations.Cuts.Chains
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

namespace RankTwoForms.Samp
open GaussianFoundations
variable {K : Lin} [Tensor K] {P : Type} (X : Samp K P) (w : Weight P) (V V' : Samp K P)

def IsPart (Y X : Samp K P) (s : ℝ) : Prop := 0 < s ∧ ∃ Q : Samp K P, Q.IsSpectator ∧ Q.size = s ∧ Y.IsSub (X * Q)

def CutsTo (t η : ℝ) (Y : Samp K P) (s : ℝ) : Prop := 0 < V.size ∧ 0 ≤ η ∧ ∃ (Q : Samp K P) (n : ℕ) (e : P → ℝ), Q.IsSpectator ∧ 0 < Q.size ∧
  Cuts V n e (X * Q) Y ∧ Q.size * V.size ^ n = s ∧ t * V.size ≤ n ∧ V.size * w e ≤ n * s * η

structure Generates (x ε : ℝ) : Prop where
  pos : 0 < x
  nonneg : 0 ≤ ε
  rankLE : X.RankLE w x
  shortfall_le : X.shortfall w x ≤ ε * x * w.mass

def HasCut (t x ε : ℝ) : Prop := X.RankLE w x ∧ ∃ Y s, X.CutsTo w V t (ε * x * w V.rank) Y s ∧ Y.Generates w (s * x) ε

def HasDoubleCut (t t' x ε : ℝ) : Prop := X.RankLE w x ∧ ∃ Y s, X.CutsTo w V t (ε * x * w V.rank) Y s ∧ Y.HasCut w V' t' (s * x) ε

def SurvivingShareLE (t η δ : ℝ) : Prop := ∀ Y s, X.CutsTo w V t η Y s → w Y.rank ≤ s * δ

end RankTwoForms.Samp

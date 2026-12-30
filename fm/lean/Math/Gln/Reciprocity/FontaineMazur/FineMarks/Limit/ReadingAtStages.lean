import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingSeparatesNumbers
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.Defs

noncomputable section

open Filter NumberField CatZeroCone FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.Member

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

def deep : Filter W.Stage := ⨅ X : ℝ, 𝓟 {S | T.Sees S X}

theorem eventually_sees (X : ℝ) : ∀ᶠ S in T.deep, T.Sees S X := mem_iInf_of_mem X (mem_principal_self _)

def markGraph (S : W.Stage) (t n : ℕ) (X : ℝ) : S.Point (T.Reg n × B.Digits t) :=
  fineMark T.reader ι T.w T.trace S t n X 1 ∔ S.neg _

structure ReadsAtStages (e : ℝ) (t n : ℕ) : Prop where
  vector : ∀ᶠ X in atTop, ∀ᶠ S in T.deep, IsVectorUpTo e (B.shift t n) (T.markGraph ι S t n X)
  form : ∀ᶠ X in atTop, ∀ᶠ S in T.deep, IsFormUpTo e (T.valueForm S t X)
  vectorPole_le : ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ θ > (0 : ℝ), θ ≤ 1 → ∀ᶠ X in atTop, ∀ᶠ S in T.deep,
    𝔼 v : S.Place q, vectorPole (S.atDepth v (θ * X)) (B.shift t n) (T.markGraph ι S t n X) ≤ e
  formPole_le : ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ θ > (0 : ℝ), θ ≤ 1 → ∀ᶠ X in atTop, ∀ᶠ S in T.deep,
    𝔼 v : S.Place q, formPole (S.atDepth v (θ * X)) (T.valueForm S t X) ≤ e
  agrees : ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ i : ℕ, ∀ᶠ X in atTop, ∀ᶠ S in T.deep,
    𝔼 v : S.Place q, miss (S.atDepth v X) ((B.shift t n).comp (T.rep t (S.frob v ^ i)).toAddMonoidHom)
      (T.markGraph ι S t n (q ^ i * X)) (T.valueForm S t X)
      (seedMul B ι t (B.emb (T.trace (S.frob v ^ i)) ι / (√q : ℝ) ^ (i * T.w))) ≤ e

end FontaineMazurTheory.Fine.Member

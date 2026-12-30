import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands

def ReciprocityAllWeights.CorrespondenceIsUnique : Prop :=
  ∀ (x : WeilDeligneTheory.Pt) (r r' : AutomorphicRepresentationsGL.RecFun x), AutomorphicRepresentationsGL.IsRec x r → AutomorphicRepresentationsGL.IsRec x r' →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)), ρ.Good → r ι ρ = r' ι ρ

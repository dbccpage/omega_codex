import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Lattices

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms ValuedField Filling Cover.Lengths HodgeMetricFramesVote

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : Y.Pt → K.Sub κ} {X : K.Sub κ} {θ ε : ℝ}

theorem len_jets (a : Reads Y A X) {f : Matrix κ ι (Y.Pt → SteinbergRankThree.Bop K)} (m : ∀ k i, f k i ∈ all Y Y.sites)
    (i : ∀ᶠ y in Y.gauss.mean.ae, (ev f y).act (ball 0) ≤ ball 0) (E) (p : 0 < θ) : (gaussValueMap Y f).act (ball 0) ≤ ball 0 ∧
    len (((gaussValueMap Y f).left _).act ((lat (Y.gauss.jets E)).right ι)) (ball θ ⊔ sub (X.left _)) =
      rk (Y.frame E) * Y.gauss.mean fun y => len ((ev f y).act (ball 0) ⊓ ball 0) (ball θ ⊔ sub (A y)) := by
  simp only [gaussValueMap, ← toMap_eq] at i ⊢
  obtain ⟨l, e⟩ := a.len_eq (f := .of fun k j => ⟨_, m k j⟩) i p
  exact ⟨l, (a.len_columns l p E).trans (congrArg _ e)⟩

end SteinbergForms.Canonical

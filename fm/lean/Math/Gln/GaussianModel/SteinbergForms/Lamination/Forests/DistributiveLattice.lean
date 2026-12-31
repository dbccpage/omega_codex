import Gln.GaussianModel.SteinbergForms.Lamination.Forests.DiagonalsAndKernels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι κ κ' : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]
  [Fintype κ'] {T : DisjointFramings K V} {e : ι → Edge V} {α : ι → Cell 𝔾} {c : κ → ι → Cell 𝔾} {c' : κ' → ι → Cell 𝔾}

theorem DisjointFramings.Fits.iSup_inf_iSup_le (h : T.Fits e α) (a : ∀ x, c x ≤ α) (b : ∀ x, c' x ≤ α) :
    (⨆ x, T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c x k)) ⊓ (⨆ x, T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c' x k)) ≤
      ⨆ x : κ × κ', T.source.space ⊓ ⨅ k, T.ofEdge (e k) (c x.1 k ⊔ c' x.2 k) := by
  rw [← h.sub_localSum a, ← h.sub_localSum b, ← T.source.sub_inf]
  exact (T.source.sub_mono localSum_inf).trans_eq (h.sub_localSum fun x : κ × κ' => sup_le (a x.1) (b x.2))

end SteinbergForms.Lam

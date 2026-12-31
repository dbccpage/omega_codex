import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Rank
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open GaussianFoundations Lin.Sub Maass RankTwoForms Half Filter Finset

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_starKer_le : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : DisjointFramings K ι) (o : ι) (ψ : ι → Gt → ℝ) (p : ι → ℝ),
    (∀ b ≠ o, IsEdge (ψ b) ∧ (∀ u, ψ b u ≤ p b) ∧ C * p b < (T b).w) → C * ∑ b ∈ univ.erase o, p b < (T o).w →
      ∀ ε > 0, ∀ φ : ι → Profile 𝔾, (∀ b u, 0 < φ b u → φ b u ≤ ψ b u - ε) →
        exc T.source.space (⨆ b ≠ o, (T o).frame.D (T b).frame (φ b)) ≤ realModuleDim₂ ((T.label.sections T.cocycle).map (starKer T.label (fun b => (T b).w) o ψ).mkQ) := by
  refine ⟨graphCostWidth, fun ι _ _ T o ψ p h w ε e φ l => ?_⟩
  obtain ⟨F, n, f⟩ := exists_leaves o
  have k := T.dim_le_star f (fun b m => h b ((f b).1 m)) w e (inf_le_left (b := starKer T.label (fun b => (T b).w) o ψ))
    fun s m δ t Z z l => along_eq_zero m.2 n f z fun g m b i => l b i g m
  simp only [f] at k
  set M := ⨆ b ≠ o, T.label.sections T.cocycle ⊓ T.label.graphKer o b (ψ b · - ε) with m
  have s : M ≤ T.label.sections T.cocycle := iSup₂_le fun _ _ => inf_le_left
  refine (excess_mono₃ T.source.sub_top.ge (?_ : T.source.sub M ≤ _)).trans ?_
  · rw [m, iSup_subtype', iSup_subtype', T.source.sub_iSup fun _ => inf_le_left]
    refine iSup_mono fun b => (T.source.sub_mono fun s h => Cuts.mem_graphKer.2 fun δ t Z m k => ?_).trans
      ((T.sub_graphKer_le_D b.2.symm _).trans inf_le_right)
    obtain p | p := le_or_gt t 0
    · have : T.label.along b.1 (unitMat δ • · o) t = 0 := (congrArg T.label.app (by ext; simp [taylorAlong, exponent_eq_zero_of_nonpos p])).trans Jets.app_zero
      simp [Cuts.graphJets, this]
    · exact Cuts.mem_graphKer.1 h.2 δ t Z m fun g z => (k g z).trans (l _ _ (p.trans_le (k g z)))
  have t : dim (T.label.sections T.cocycle) ≠ ⊤ := by rw [← inf_top_eq (T.label.sections _), ← T.source.ofReal_rk_sub]; exact ENNReal.ofReal_ne_top
  have a := rdim_map_mkQ_add_rdim_inf t M
  replace k : realModuleDim₂ _ ≤ realModuleDim₂ M := ENNReal.toReal_mono (dim_ne_top_of_le t s) k
  rw [inf_of_le_right s] at a
  rw [T.source.excess_sub_eq_realModuleDim, inf_top_eq]; linarith [rdim_map_mkQ_add_rdim_inf t (starKer T.label (fun b => (T b).w) o ψ)]

end SteinbergRankThree.Lam.Upper

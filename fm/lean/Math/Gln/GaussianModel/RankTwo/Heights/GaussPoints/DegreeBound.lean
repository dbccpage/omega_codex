import Gln.GaussianModel.RankTwo.Points.Cuts.Chains
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

namespace RankTwoForms.Heights.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Samp Finset

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} [w.IsMean] {T S V : Samp K P} {x y v d η Λ : ℝ}

theorem wears (t : T.HasRank w x) (s : S.HasRank w y) (k : V.HasRank w v) (size : V.size = 1) (lo : (1 - η) * Λ * (y * v) ≤ (S * V).hull w Λ)
    (hi : (S * T).hull w Λ ≤ d * Λ * (y * x)) (y0 : 0 < y := by positivity) (l : 0 < Λ := by positivity) : T.SampledCutSharesBounded w V d η := by
  obtain ⟨⟨U, cU, -, a⟩, R, cR, -, b⟩ := And.intro (exists_common_sites ⊤ T.kernel) (exists_common_sites ⊤ V.kernel)
  refine ⟨size, U, R, cU, cR, fun n Y g chain => ?_⟩
  have x0 : 0 ≤ x := by simpa [t.mean_eq] using T.mean_rank_nonneg w
  have sub (i) : (sampledSystem₂ (Y i) T.kernel).IsSub T := by simpa using isSub_sampled_of_le (A := T.kernel) ((chain.anti i.zero_le).trans chain.le)
  have step (i) (lt : i ∈ range n) : Λ * y * (w fun z => exc (Y i) (Y (i + 1) ⊔ (T.kernel z ⊔ perm (g i) (V.kernel z)))) ≤
      (sampledSystem₂ (Y i) T.kernel * S).hull w Λ - (sampledSystem₂ (Y (i + 1)) T.kernel * S).hull w Λ + Λ * y * (η * (x * v)) := by
    obtain ⟨d, o⟩ := chain.sites i (mem_range.1 lt)
    have e : sampledSystem₂ ⊤ (fun z => perm (g i) (V.kernel z)) = V := by simpa [samp_top_kernel size] using sampled_perm (g i) ⊤ V.kernel
    replace b (z) := On.image (b z) (g i)
    obtain ⟨W, cW, o₁, o₂⟩ := Sys.exists_sites (Y i) (Y (i + 1))
    obtain ⟨M, C, Z, cZ, d', m, c, -, rfl⟩ := S.exists_off ((cU.union cW).union (cR.image (g i)))
    have := HasLim.of_on cZ c
    have flat := (t.le.sub (sub i)).deficit_mul_le (sampledSystem₂ M C * V) l.le
    grw [show (sampledSystem₂ M C * V).deficit w Λ = _ from congrArg (Λ * · - _) (s.mul k).mean_eq, ← lo] at flat
    rw [← e, sampledSystem_mul m c (by simp) (by sites), inf_top_eq, sampledSystem_mul (S := (Z ∪ g i '' R)ᶜ) (by sites) (by sites) (by sites) (by sites),
      deficit_sampled _ _ _ l.le] at flat
    let A z := Y (i + 1) ⊔ (T.kernel z ⊔ perm (g i) (V.kernel z))
    replace flat := (w.deficit_mono (A' := fun z => A z ⊔ C z) le_rfl (fun z => by unfold A; order) l.le).trans flat
    have gain : w.share (fun z => A z ⊔ C z) (Y i ⊓ M) = w.share A (Y i) * y := by
      rw [← mean_rank_sampled, ← mean_rank_sampled, ← s.mean_mul, sampledSystem_mul (S := Zᶜ) (by sites) (by unfold A; sites) (by sites) (by sites)]
    rw [Weight.deficit, gain, Weight.IsMean.mass_eq, Weight.share] at flat
    iterate 2 rw [sampledSystem_mul (S := Zᶜ) (by sites) (by sites) (by sites) (by sites), hull_sampled _ _ _ l.le]
    linear_combination flat + w.hull_add_quot (inf_le_inf_right M (chain.anti i.le_succ)) (fun z => T.kernel z ⊔ C z) l.le +
      w.hull_mono (A := fun z => A z ⊔ C z) (A' := fun z => T.kernel z ⊔ C z ⊔ Y (i + 1) ⊓ M) (le_refl Λ) (le_refl (Y i ⊓ M)) (fun z => by unfold A; order) l.le
  replace step := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, sum_range_sub' fun i => (sampledSystem₂ (Y i) T.kernel * S).hull w Λ, sum_const, card_range, nsmul_eq_mul] at step
  rw [(t.mul k).mean_eq, t.mean_eq, Weight.IsMean.mass_eq]
  rw [mul_comm S] at hi
  exact le_of_mul_le_mul_left (by linear_combination step + hi + ((sub 0).mul_right S).hull_le w l.le + (sampledSystem₂ (Y n) T.kernel * S).hull_nonneg w l.le) (mul_pos l y0)

end RankTwoForms.Heights.Gauss

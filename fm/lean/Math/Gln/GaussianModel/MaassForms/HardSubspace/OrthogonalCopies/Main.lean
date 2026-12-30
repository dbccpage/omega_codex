import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.GradedStar
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Main
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Subquotient

namespace Maass.HardSubspace₂.Copies
open GaussianFoundations Filter Topology

instance : HasOrthogonal where
  out K ι _ _ _ _ _ T D sp pos first := by
    obtain ⟨l, pl, h⟩ := exists_star sp pos
    refine exists_copies (B := l + 2) fun n ε p => ?_
    have small (f : ℝ → ℝ) (c : Continuous f) {ε} (p : f 0 < ε) : ∀ᶠ k : ℕ in atTop, f (k : ℝ)⁻¹ < ε :=
      ((c.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).eventually_lt_const p
    obtain ⟨k, pk, k₁, k₂, k₃⟩ := ((eventually_gt_atTop 0).and <| (small (· ^ 2) (ε := D / 100) (by fun_prop) (by simpa)).and <|
      (small (fun x => (Nat.card (Fin n) * (l ^ 2 + 3) * x / 2 + x) * Nat.card ι) (ε := ε) (by fun_prop) (by simpa)).and <|
      small (fun x => 2 * (x * Nat.card ι) ^ 2) (ε := ε) (by fun_prop) (by simpa)).exists
    obtain ⟨N, pN, h⟩ := h n _ ⟨by positivity, k₁⟩
    obtain ⟨L, _, _, _, H, y, c, far⟩ := first N pN
    obtain ⟨M, a, star⟩ := h H.closed_consts c far
    obtain ⟨m, cm, near⟩ := star.nearly pl.le pk k₂.le k₃.le
    obtain ⟨_, H', keep⟩ := H.exists_subquot m.sub (H.consts.pi fun _ => cm _) (H.consts.pi fun _ => cm _)
    exact ⟨_, _, inferInstance, _, H', _, fun s t => keep (H.consts.reindex (H.consts.pi fun _ => star.mem s _)), near⟩

end Maass.HardSubspace₂.Copies

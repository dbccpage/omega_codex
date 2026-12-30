import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.Roots
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution

namespace SteinbergRankThree.Full.Cases

open Filter Topology Finset Analysis

theorem Density.mean_le {g : ℕ → ℝ} {m} (h : Density g 0) (pos : ∀ p, 0 ≤ g p) (k : HasMean (fun v : Place ℚ => g (pnorm v)) m) : m ≤ 0 := by
  by_contra! l
  have t : Tendsto (fun x => 1 + (Real.log x)⁻¹) atTop (𝓝[>] 1) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.const_add 1, (Real.tendsto_log_atTop.eventually_gt_atTop 0).mono (by simp)⟩
  obtain ⟨x, a, ⟨b, s, c⟩, one⟩ := ((k.loglog (half_pos l)).and <| (t.eventually <| ((h.3.const_mul (Real.exp 1)).eventually_lt_const (u := m / 2) (by simpa)).and <|
    eventually_mem_nhdsWithin.and (AutomorphicGLn.Converse.Rational.tendsto_log_pole.eventually_gt_atTop 0)).and (eventually_gt_atTop 1)).exists
  rw [add_sub_cancel_left, one_div, inv_inv] at b c
  rw [← mul_div_assoc, div_lt_iff₀ c, ← tsum_mul_left] at b
  have := ((h.1 _ s).mul_left (Real.exp 1)).sum_le_tsum ((primes ℚ x).map Rat.HeightOneSpectrum.primesEquiv.toEmbedding) fun p _ => by
    have := pos p; positivity
  rw [sum_map] at this
  refine absurd (this.trans' (sum_le_sum (f := fun v => g (pnorm v) / pnorm v) fun v m => ?_)) (by linarith [neg_le_of_abs_le a])
  have p := Automorphic.pnorm_pos v
  rw [Equiv.coe_toEmbedding, ← GaussianFoundations.Theta.pnorm_rat, neg_add, Real.rpow_add p, Real.rpow_neg_one, Real.rpow_neg p.le]
  have le : (pnorm v : ℝ) ^ (Real.log x)⁻¹ ≤ Real.exp 1 := by
    have := Real.log_pos one
    grw [Automorphic.mem_primes.1 m]; exact Real.rpow_inv_log_le_exp_one
  have := pos (pnorm v)
  grw [← le]; exact le_of_eq (by field_simp)

theorem isDense {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (W : Motivic G) : IsDense W.frob := by
  refine fun f v pos zero g => by_contra fun ne => ?_
  suffices f ∈ Submodule.span ℂ {f | ∃ d, IsChar d f} by
    obtain ⟨m, l, h⟩ := Image.exists_mean_pos W.toWeil this pos ne
    exact l.not_ge (zero.mean_le (fun _ => pos _) (by simpa only [W.Fr_eq] using h))
  clear * - v
  induction v with
  | char c => exact Submodule.subset_span ⟨_, c⟩
  | add _ _ a b => exact add_mem a b
  | smul r _ a => exact Submodule.smul_mem _ (r : ℂ) a

end SteinbergRankThree.Full.Cases
